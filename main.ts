// Nonogram solver: exact DP line solving + probing + probability-guided
// backtracking.
//
// Design (written from scratch for this bounty):
//  - Every line is solved exactly with a forward/backward DP over block placements:
//    a cell is forced when every consistent placement agrees on it.
//  - Propagation runs to a fixed point with dirty row/column tracking.
//  - Probing at the root: each candidate unknown cell is tried both ways
//    (line-solve only, on a copy); a value that contradicts is ruled out, and
//    cells both trials agree on are kept. For small/medium puzzles the probe
//    covers every unknown cell; for the big ones only a few cells (a full
//    probe there barely moves anything).
//  - Backtracking branches on the unknown cell whose fill value is most
//    determined by its lines' placements: per-cell fill probabilities are
//    counted exactly (placement-counting DP), combined across its row and
//    column as independent evidence (log-odds sum), and the majority value is
//    tried first.
//  - Deterministic: no wall clock, no randomness. All work is cut off by a
//    deterministic work budget (counted line solves + placement counts),
//    scaled per puzzle by size. Any puzzle left unsolved still gets a valid
//    formatted grid (best partial grid, unknowns written as empty).
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// ---------------------------------------------------------------------------
// Line solving (exact, DP over placements)
// ---------------------------------------------------------------------------

// Solve one line exactly. `line` holds UNKNOWN/FILLED/EMPTY cells, `clue` the block
// lengths. Writes the cells every consistent placement agrees on into `out`
// (leaving the rest UNKNOWN) and returns true; returns false when no placement
// fits the known cells (contradiction).
// Reusable scratch buffers. All solving calls run sequentially (no reentrancy),
// so one shared set is safe and avoids per-call allocation churn.
const SCRATCH = {
  preF: new Int32Array(512),
  preE: new Int32Array(512),
  fwd: new Uint8Array(65536),
  bwd: new Uint8Array(65536),
  canEmpty: new Uint8Array(512),
  mark: new Int32Array(512),
  rowBuf: new Int8Array(512),
  rowOut: new Int8Array(512),
  colBuf: new Int8Array(512),
  colOut: new Int8Array(512),
  cnt: new Float64Array(65536),
  fwdCnt: new Float64Array(65536),
  bwdCnt: new Float64Array(65536),
};

function solveLine(line, clue, out) {
  const L = line.length;
  const k = clue.length;
  const preF = SCRATCH.preF;
  const preE = SCRATCH.preE;
  const fwd = SCRATCH.fwd;
  const bwd = SCRATCH.bwd;
  const canEmpty = SCRATCH.canEmpty;
  const mark = SCRATCH.mark;
  for (let i = 0; i < L; i++) {
    preF[i + 1] = preF[i] + (line[i] === FILLED ? 1 : 0);
    preE[i + 1] = preE[i] + (line[i] === EMPTY ? 1 : 0);
  }
  preF[0] = 0;
  preE[0] = 0;
  const noFill = (a, b) => preF[b] - preF[a] === 0;
  const noEmpty = (a, b) => preE[b] - preE[a] === 0;

  // fwd[j * W + i]: blocks 0..j-1 fit inside the prefix [0, i).
  const W = L + 1;
  for (let i = 0; i <= L; i++) fwd[i] = noFill(0, i) ? 1 : 0;
  // Boundary cells the loops never write: no blocks can fit in an empty
  // prefix, so they are 0 (stale scratch would corrupt the DP).
  for (let j = 1; j <= k; j++) fwd[j * W] = 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const base = j * W;
    const prev = (j - 1) * W;
    for (let i = 1; i <= L; i++) {
      let ok = fwd[base + i - 1] === 1 && line[i - 1] !== FILLED;
      if (!ok) {
        const s = i - len;
        if (s >= 0 && noEmpty(s, i)) {
          if (j === 1) ok = fwd[s] === 1;
          else ok = s >= 1 && line[s - 1] !== FILLED && fwd[prev + s - 1] === 1;
        }
      }
      fwd[base + i] = ok ? 1 : 0;
    }
  }
  if (fwd[k * W + L] !== 1) return false;

  // bwd[j * W2 + i]: blocks j..k-1 fit inside the suffix [i, L).
  const W2 = L + 2;
  for (let i = 0; i <= L; i++) bwd[k * W2 + i] = noFill(i, L) ? 1 : 0;
  // Boundary cells the loops never write: blocks j..k-1 cannot fit in an
  // empty suffix, so they are 0.
  for (let j = 0; j < k; j++) bwd[j * W2 + L] = 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    for (let i = L - 1; i >= 0; i--) {
      let ok = line[i] !== FILLED && bwd[j * W2 + i + 1] === 1;
      if (!ok) {
        const e = i + len;
        if (e <= L && noEmpty(i, e)) {
          if (j === k - 1) ok = bwd[k * W2 + e] === 1;
          else ok = e < L && line[e] !== FILLED && bwd[(j + 1) * W2 + e + 1] === 1;
        }
      }
      bwd[j * W2 + i] = ok ? 1 : 0;
    }
  }

  // A cell can be empty iff some split point j leaves blocks 0..j-1 before it
  // and blocks j.. after it.
  for (let c = 0; c < L; c++) {
    canEmpty[c] = 0;
    if (line[c] === FILLED) continue;
    for (let j = 0; j <= k; j++) {
      if (fwd[j * W + c] === 1 && bwd[j * W2 + c + 1] === 1) {
        canEmpty[c] = 1;
        break;
      }
    }
  }
  // Difference array over cells covered by at least one valid block placement.
  for (let i = 0; i <= L; i++) mark[i] = 0;
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let s = 0; s + len <= L; s++) {
      if (!noEmpty(s, s + len)) continue;
      const left = j === 0 ? fwd[s] === 1 : s >= 1 && line[s - 1] !== FILLED && fwd[j * W + s - 1] === 1;
      if (!left) continue;
      const e = s + len;
      const right =
        j === k - 1 ? bwd[k * W2 + e] === 1 : e < L && line[e] !== FILLED && bwd[(j + 1) * W2 + e + 1] === 1;
      if (!right) continue;
      mark[s]++;
      mark[e]--;
    }
  }
  let run = 0;
  for (let c = 0; c < L; c++) {
    run += mark[c];
    const f = run > 0;
    const e = canEmpty[c] === 1;
    if (!f && !e) return false;
    out[c] = f && e ? UNKNOWN : f ? FILLED : EMPTY;
  }
  return true;
}

// Per-cell fill probabilities of a line: for every cell, the fraction of the
// line's consistent placements that fill it. Counting DP (same shape as
// countPlacements, keeping both tables so each placement's left/right counts
// are available). Writes probabilities into `out` (0..1) and returns the
// total placement count (0 on contradiction).
function lineFillProbs(line, clue, out) {
  const L = line.length;
  const k = clue.length;
  const preF = SCRATCH.preF;
  const preE = SCRATCH.preE;
  const fc = SCRATCH.fwdCnt;
  const bc = SCRATCH.bwdCnt;
  for (let i = 0; i < L; i++) {
    preF[i + 1] = preF[i] + (line[i] === FILLED ? 1 : 0);
    preE[i + 1] = preE[i] + (line[i] === EMPTY ? 1 : 0);
  }
  preF[0] = 0;
  preE[0] = 0;
  const noFill = (a, b) => preF[b] - preF[a] === 0;
  const noEmpty = (a, b) => preE[b] - preE[a] === 0;
  const W = L + 1;
  for (let i = 0; i <= L; i++) fc[i] = noFill(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const base = j * W;
    const prev = (j - 1) * W;
    fc[base] = 0;
    for (let i = 1; i <= L; i++) {
      let v = line[i - 1] !== FILLED ? fc[base + i - 1] : 0;
      const s = i - len;
      if (s >= 0 && noEmpty(s, i)) {
        if (j === 1) v += fc[s];
        else if (s >= 1 && line[s - 1] !== FILLED) v += fc[prev + s - 1];
      }
      fc[base + i] = v;
    }
  }
  const total = fc[k * W + L];
  if (total === 0) return 0;
  const W2 = L + 2;
  for (let i = 0; i <= L; i++) bc[k * W2 + i] = noFill(i, L) ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    bc[j * W2 + L] = 0;
    for (let i = L - 1; i >= 0; i--) {
      let v = line[i] !== FILLED ? bc[j * W2 + i + 1] : 0;
      const e = i + len;
      if (e <= L && noEmpty(i, e)) {
        if (j === k - 1) v += bc[k * W2 + e];
        else if (e < L && line[e] !== FILLED) v += bc[(j + 1) * W2 + e + 1];
      }
      bc[j * W2 + i] = v;
    }
  }
  for (let c = 0; c < L; c++) out[c] = 0;
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let s = 0; s + len <= L; s++) {
      if (!noEmpty(s, s + len)) continue;
      const left = j === 0 ? (noFill(0, s) ? 1 : 0) : s >= 1 && line[s - 1] !== FILLED ? fc[j * W + s - 1] : 0;
      if (!left) continue;
      const e = s + len;
      const right = j === k - 1 ? bc[k * W2 + e] : e < L && line[e] !== FILLED ? bc[(j + 1) * W2 + e + 1] : 0;
      if (!right) continue;
      const ways = left * right;
      for (let c = s; c < e; c++) out[c] += ways;
    }
  }
  for (let c = 0; c < L; c++) out[c] /= total;
  return total;
}

// Line-solve every dirty row/column until nothing changes.
// Returns 'solved' | 'stuck' | 'contradiction' | 'budget'. `st` carries the
// work budget (st.work counts line solves; st.budget is the cap).
// `dirtyRows`/`dirtyCols` start dirty (Uint8Array) or null for "all dirty".
function propagate(p, grid, st, dirtyRows, dirtyCols) {
  const W = p.width;
  const H = p.height;
  const rowDirty = dirtyRows || new Uint8Array(H).fill(1);
  const colDirty = dirtyCols || new Uint8Array(W).fill(1);
  // Exact-length views: solveLine uses line.length, so the full scratch
  // buffer must never be passed as a line.
  const rowBuf = SCRATCH.rowBuf.subarray(0, W);
  const rowOut = SCRATCH.rowOut.subarray(0, W);
  const colBuf = SCRATCH.colBuf.subarray(0, H);
  const colOut = SCRATCH.colOut.subarray(0, H);
  for (let more = true; more; ) {
    more = false;
    for (let y = 0; y < H; y++) {
      if (!rowDirty[y]) continue;
      rowDirty[y] = 0;
      let unknown = 0;
      for (let x = 0; x < W; x++) {
        rowBuf[x] = grid[y * W + x];
        if (rowBuf[x] === UNKNOWN) unknown++;
      }
      if (unknown === 0) continue;
      if (++st.work > st.budget) return 'budget';
      if (!solveLine(rowBuf, p.rows[y], rowOut)) return 'contradiction';
      for (let x = 0; x < W; x++) {
        if (rowOut[x] !== rowBuf[x]) {
          grid[y * W + x] = rowOut[x];
          colDirty[x] = 1;
          more = true;
        }
      }
    }
    for (let x = 0; x < W; x++) {
      if (!colDirty[x]) continue;
      colDirty[x] = 0;
      let unknown = 0;
      for (let y = 0; y < H; y++) {
        colBuf[y] = grid[y * W + x];
        if (colBuf[y] === UNKNOWN) unknown++;
      }
      if (unknown === 0) continue;
      if (++st.work > st.budget) return 'budget';
      if (!solveLine(colBuf, p.cols[x], colOut)) return 'contradiction';
      for (let y = 0; y < H; y++) {
        if (colOut[y] !== colBuf[y]) {
          grid[y * W + x] = colOut[y];
          rowDirty[y] = 1;
          more = true;
        }
      }
    }
  }
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return 'stuck';
  return verify(p, grid) ? 'solved' : 'contradiction';
}

// Check a full grid against every clue.
function verify(p, grid) {
  const W = p.width;
  const H = p.height;
  for (let y = 0; y < H; y++) {
    let run = 0;
    let bi = 0;
    const clue = p.rows[y];
    for (let x = 0; x < W; x++) {
      if (grid[y * W + x] === FILLED) run++;
      else if (run > 0) {
        if (bi >= clue.length || clue[bi] !== run) return false;
        bi++;
        run = 0;
      }
    }
    if (run > 0) {
      if (bi >= clue.length || clue[bi] !== run) return false;
      bi++;
    }
    if (bi !== clue.length) return false;
  }
  for (let x = 0; x < W; x++) {
    let run = 0;
    let bi = 0;
    const clue = p.cols[x];
    for (let y = 0; y < H; y++) {
      if (grid[y * W + x] === FILLED) run++;
      else if (run > 0) {
        if (bi >= clue.length || clue[bi] !== run) return false;
        bi++;
        run = 0;
      }
    }
    if (run > 0) {
      if (bi >= clue.length || clue[bi] !== run) return false;
      bi++;
    }
    if (bi !== clue.length) return false;
  }
  return true;
}

// Count unknown cells in a grid.
function countUnknown(grid) {
  let n = 0;
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) n++;
  return n;
}

// ---------------------------------------------------------------------------
// Probing
// ---------------------------------------------------------------------------

// Trial: set one cell to a value on a copy, propagate (dirty row+col only).
// Returns {status, grid} with the propagated copy.
function trial(p, grid, cell, value, st) {
  const g = grid.slice();
  g[cell] = value;
  const W = p.width;
  const H = p.height;
  const dr = new Uint8Array(H);
  const dc = new Uint8Array(W);
  dr[(cell / W) | 0] = 1;
  dc[cell % W] = 1;
  const status = propagate(p, g, st, dr, dc);
  return { status, grid: g };
}

// Probe the unknown cells of the most constrained lines: try each cell both
// ways; rule out contradicting values and keep cells both trials agree on.
// Runs at most `maxCells` probes per call. Mutates `grid` in place.
// Returns 'solved' | 'stuck' | 'contradiction' | 'budget'.
function probe(p, grid, st, maxCells) {
  const W = p.width;
  const H = p.height;
  // Candidate cells: unknowns of the lines with the fewest unknowns first.
  const lineScore = [];
  for (let y = 0; y < H; y++) {
    let n = 0;
    for (let x = 0; x < W; x++) if (grid[y * W + x] === UNKNOWN) n++;
    if (n > 0) lineScore.push({ kind: 0, idx: y, n });
  }
  for (let x = 0; x < W; x++) {
    let n = 0;
    for (let y = 0; y < H; y++) if (grid[y * W + x] === UNKNOWN) n++;
    if (n > 0) lineScore.push({ kind: 1, idx: x, n });
  }
  lineScore.sort((a, b) => a.n - b.n || a.kind - b.kind || a.idx - b.idx);
  const cells = [];
  const seen = new Uint8Array(W * H);
  for (const ls of lineScore) {
    if (cells.length >= maxCells) break;
    if (ls.kind === 0) {
      for (let x = 0; x < W && cells.length < maxCells; x++) {
        const c = ls.idx * W + x;
        if (grid[c] === UNKNOWN && !seen[c]) { seen[c] = 1; cells.push(c); }
      }
    } else {
      for (let y = 0; y < H && cells.length < maxCells; y++) {
        const c = y * W + ls.idx;
        if (grid[c] === UNKNOWN && !seen[c]) { seen[c] = 1; cells.push(c); }
      }
    }
  }

  let moved = true;
  while (moved) {
    moved = false;
    for (const cell of cells) {
      if (st.work > st.budget) return 'budget';
      if (grid[cell] !== UNKNOWN) continue;
      const a = trial(p, grid, cell, FILLED, st);
      if (st.work > st.budget) return 'budget';
      if (a.status === 'solved') {
        grid.set(a.grid);
        return 'solved';
      }
      const b = trial(p, grid, cell, EMPTY, st);
      if (st.work > st.budget) return 'budget';
      if (b.status === 'solved' && a.status === 'contradiction') {
        grid.set(b.grid);
        return 'solved';
      }
      if (a.status === 'contradiction' && b.status === 'contradiction') return 'contradiction';
      if (a.status === 'contradiction') {
        grid.set(b.grid);
        moved = true;
      } else if (b.status === 'contradiction') {
        grid.set(a.grid);
        moved = true;
      } else {
        // Keep every cell both trials agree on, then re-propagate.
        let changed = false;
        for (let i = 0; i < grid.length; i++) {
          if (grid[i] === UNKNOWN && a.grid[i] !== UNKNOWN && a.grid[i] === b.grid[i]) {
            grid[i] = a.grid[i];
            changed = true;
          }
        }
        if (changed) {
          const s = propagate(p, grid, st);
          if (s !== 'stuck') return s;
          moved = true;
        }
      }
    }
  }
  return 'stuck';
}

// ---------------------------------------------------------------------------
// Search
// ---------------------------------------------------------------------------

function pickBranchCell(p, grid, st) {
  const W = p.width;
  const H = p.height;
  const rowBuf = SCRATCH.rowBuf.subarray(0, W);
  const colBuf = SCRATCH.colBuf.subarray(0, H);
  const rowUnk = new Int32Array(H);
  const colUnk = new Int32Array(W);
  for (let y = 0; y < H; y++) {
    let n = 0;
    for (let x = 0; x < W; x++) if (grid[y * W + x] === UNKNOWN) n++;
    rowUnk[y] = n;
  }
  for (let x = 0; x < W; x++) {
    let n = 0;
    for (let y = 0; y < H; y++) if (grid[y * W + x] === UNKNOWN) n++;
    colUnk[x] = n;
  }
  const topRows = [];
  const topCols = [];
  for (let y = 0; y < H; y++) if (rowUnk[y] > 0) topRows.push(y);
  for (let x = 0; x < W; x++) if (colUnk[x] > 0) topCols.push(x);
  topRows.sort((a, b) => rowUnk[a] - rowUnk[b] || a - b);
  topCols.sort((a, b) => colUnk[a] - colUnk[b] || a - b);
  const NR = 12;
  const NC = 12;
  const nR = Math.min(NR, topRows.length);
  const nC = Math.min(NC, topCols.length);
  // Fill probabilities per candidate line, kept in small per-line arrays.
  const rowProbs = [];
  const probsBuf = new Float64Array(Math.max(W, H));
  for (let i = 0; i < nR; i++) {
    const y = topRows[i];
    for (let x = 0; x < W; x++) rowBuf[x] = grid[y * W + x];
    const total = lineFillProbs(rowBuf, p.rows[y], probsBuf);
    st.work += 2;
    if (total === 0) return null;
    rowProbs.push({ idx: y, probs: Float64Array.from(probsBuf.subarray(0, W)) });
  }
  const colProbs = [];
  for (let i = 0; i < nC; i++) {
    const x = topCols[i];
    for (let y = 0; y < H; y++) colBuf[y] = grid[y * W + x];
    const total = lineFillProbs(colBuf, p.cols[x], probsBuf);
    st.work += 2;
    if (total === 0) return null;
    colProbs.push({ idx: x, probs: Float64Array.from(probsBuf.subarray(0, H)) });
  }
  // Score every unknown cell of the candidate lines by how determined it is.
  // Row and column probabilities combine as independent evidence (log-odds
  // sum); the score is the absolute combined log-odds.
  const logit = (pr) => {
    const q = pr <= 0.000001 ? 0.000001 : pr >= 0.999999 ? 0.999999 : pr;
    return Math.log(q / (1 - q));
  };
  let best = null;
  const consider = (cell, pr, score) => {
    if (!best || score > best.score || (score === best.score && cell < best.cell)) {
      best = { cell, score, pr };
    }
  };
  const colMap = new Map(colProbs.map((c) => [c.idx, c.probs]));
  const rowMap = new Map(rowProbs.map((r) => [r.idx, r.probs]));
  for (const r of rowProbs) {
    for (let x = 0; x < W; x++) {
      const cell = r.idx * W + x;
      if (grid[cell] !== UNKNOWN) continue;
      const cp = colMap.get(x);
      if (cp) {
        const l = logit(r.probs[x]) + logit(cp[r.idx]);
        consider(cell, 1 / (1 + Math.exp(-l)), Math.abs(l));
      } else {
        consider(cell, r.probs[x], Math.abs(logit(r.probs[x])));
      }
    }
  }
  for (const c of colProbs) {
    for (let y = 0; y < H; y++) {
      const cell = y * W + c.idx;
      if (grid[cell] !== UNKNOWN) continue;
      if (rowMap.has(y)) continue; // already scored with the combined value
      consider(cell, c.probs[y], Math.abs(logit(c.probs[y])));
    }
  }
  if (!best) return null;
  return { cell: best.cell, value: best.pr >= 0.5 ? FILLED : EMPTY };
}

// Depth-first search. `grid` is mutated in place; on success it holds the
// solution. Returns true when solved, false when the tree is exhausted or
// the budget ran out (st.out set on budget).
function dfs(p, grid, st, depth) {
  if (st.out) return false;
  st.nodes++;
  let status = propagate(p, grid, st);
  if (st.work > st.budget) { st.out = true; return false; }
  if (status === 'solved') return true;
  if (status === 'contradiction' || status === 'budget') {
    if (status === 'budget') st.out = true;
    return false;
  }
  // Probing at the root only. For small/medium puzzles a full probe (every
  // unknown cell) is affordable and settles nearly everything (a 44x43
  // puzzle drops from ~1900 unknowns to ~26); for the big puzzles it barely
  // moves anything, so only a few cells are probed there. Deeper probing was
  // measured to cost more than the nodes it saved, so it is not repeated.
  if (depth === 0) {
    const cells = p.width * p.height;
    status = probe(p, grid, st, cells <= 2500 ? 100000 : 96);
    if (st.work > st.budget) { st.out = true; return false; }
    if (status === 'solved') return true;
    if (status === 'contradiction' || status === 'budget') {
      if (status === 'budget') st.out = true;
      return false;
    }
  }
  const pick = pickBranchCell(p, grid, st);
  if (!pick) return false;
  const other = pick.value === FILLED ? EMPTY : FILLED;
  for (const v of [pick.value, other]) {
    const g = grid.slice();
    g[pick.cell] = v;
    if (dfs(p, g, st, depth + 1)) { grid.set(g); return true; }
    if (st.out) return false;
  }
  return false;
}

// Solve one puzzle. `budget` is the deterministic work cap for this puzzle.
// Returns {grid, solved, work}.
function solvePuzzle(p, budget) {
  const grid = new Int8Array(p.width * p.height);
  const st = { work: 0, budget, out: false, nodes: 0 };
  const solved = dfs(p, grid, st, 0);
  return { grid, solved: solved && verify(p, grid), work: st.work, nodes: st.nodes, out: st.out };
}

// ---------------------------------------------------------------------------
// Driver
// ---------------------------------------------------------------------------

function readPuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(' ').map(Number));
  return {
    width,
    height,
    rows: lines.slice(1, 1 + height).map(clue),
    cols: lines.slice(1 + height, 1 + height + width).map(clue),
  };
}

function gridText(p, grid) {
  const rows = [];
  for (let y = 0; y < p.height; y++) {
    let s = '';
    for (let x = 0; x < p.width; x++) s += grid[y * p.width + x] === FILLED ? '#' : '.';
    rows.push(s);
  }
  return rows.join('\n') + '\n';
}

// Work budget per puzzle. Small/medium puzzles get enough for a full root
// probe plus a short search (they solve fast); the big puzzles get a flat
// cap — they do not solve even at 4x this budget, so extra work there only
// burns wall time. Calibrated so a full 10-puzzle set runs in ~15 s locally,
// leaving large headroom under the 60 s wall on a slower sandbox machine.
function budgetFor(p) {
  const cells = p.width * p.height;
  if (cells <= 2500) return 60000 + cells * 90;
  return 120000;
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const dir = join(I, id);
  let text;
  try {
    text = readFileSync(join(dir, 'puzzle.txt'), 'utf8');
  } catch {
    continue; // no readable puzzle file for this id
  }
  // The size line alone is enough to write a valid (if empty) answer, so a
  // malformed clue section still leaves the instance answered in format.
  let width = 0;
  let height = 0;
  try {
    const parts = text.trim().split('\n')[0].split(' ');
    width = Number(parts[0]);
    height = Number(parts[1]);
  } catch {
    continue;
  }
  if (!Number.isInteger(width) || !Number.isInteger(height) || width <= 0 || height <= 0) continue;
  let grid;
  try {
    const puzzle = readPuzzle(text);
    grid = solvePuzzle(puzzle, budgetFor(puzzle)).grid;
  } catch {
    grid = new Int8Array(width * height);
  }
  const dims = { width, height };
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), gridText(dims, grid));
}
