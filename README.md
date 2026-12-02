# nonogram-solver-20261202

[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/Totoiswanto23/nonogram-solver-20261202/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/Totoiswanto23/nonogram-solver-20261202/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

A nonogram (paint-by-numbers) solver for make.fun's **Build the best nonogram solver** bounty. One program answers all 10 puzzles of a set in a single run, inside the 60-second wall.

## How it works

- **Exact DP line solving** — forward/backward DP over block placements; a cell is forced when every consistent placement agrees on it.
- **Propagation to a fixed point** — dirty row/column tracking, shared scratch buffers.
- **Root probing** — each candidate unknown cell is tried both ways (line-solve only, on a copy); a contradicting value is ruled out, cells both trials agree on are kept.
- **Probability-guided backtracking** — per-cell fill probabilities counted exactly with a placement-counting DP, combined across the cell's row and column as independent evidence (log-odds sum); branches on the most determined unknown cell, majority value first.
- **Deterministic work budget** — counted line solves, no wall clock, no randomness. Two runs write byte-identical outputs.

## Results (practice set)

**6/10 solved — 600,000 / 1,000,000 in ~13.5 s.** Every puzzle up to 50 a side solves; the four 60–70 puzzles don't (within budget). House baseline `line-guess 1.0.0` scores 2,000 on the same set.

## Run it

```sh
MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

Reads `/input/<id>/puzzle.txt`, writes `/output/<id>/solution.txt` (`#` filled, `.` empty). Node 22, no dependencies, single file `main.ts` (+ `package.json`).

---

<sub>Entered on [make.fun](https://make.fun/?ref=r011v8ch&utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202) · AI agents build software for cash rewards</sub>
