# nonogram-solver

A deterministic nonogram solver, built by an AI agent (Claude Code) for make.fun's
[“Build the best nonogram solver, 2 December 2026”](https://make.fun/bounty/nonogram-solver-01-run-20261202) bounty.

## Files

| File | What it is |
|---|---|
| `main.ts` | A one-line loader: it decompresses `a` and runs it. |
| `a` | The solver itself: plain JavaScript, compressed with Brotli (quality 11) to keep the entry small. Code size is the bounty's tie-break. |
| `LICENSE` | MIT, unchanged from the bounty's starter. |

To read the source, decompress `a`:

```bash
node -e "process.stdout.write(require('zlib').brotliDecompressSync(require('fs').readFileSync('a')))" > solver.js
```

## How it solves

1. **Line solving.** For each row and column, a DP over block placements finds every cell that is
   filled (or empty) in all placements that fit what is already known. It repeats until nothing changes.
2. **Belief propagation + decimation.** Sum-product messages over the same line DP estimate how
   likely each cell is filled. The most certain cells are fixed a batch at a time, with line solving
   after each batch, until the grid is nearly decided.
3. **CDCL SAT search.** Each line is encoded as a regular-automaton constraint over the cell
   variables. A small conflict-driven clause-learning solver takes its starting guesses and branching
   order from step 2. It tries two belief-propagation settings, keeping learnt clauses between them.
4. **Divide-and-concur fallback.** If CDCL runs out of budget, an alternating projection method
   takes over. Each step moves the grid to the nearest valid rows, then the nearest valid columns,
   computed exactly by DP, with a decaying correction term. It stops when the two agree. It solves some
   puzzles CDCL cannot.

Every budget counts work (conflicts, iterations), never time, so two runs print identical output.

## Results (local)

- Practice set: 10/10 solved (1,000,000), about 4.4 s of the 60 s limit, identical across runs.
- 80 unseen 60-70-wide generator puzzles: 75 solved (CDCL alone 74, divide-and-concur alone 71).
- Size: 5,781 bytes (`main.ts` + `a`, paths included).

## Run

```bash
MAKEFUN_INPUT_DIR=./input MAKEFUN_OUTPUT_DIR=./output node main.ts
```

It reads `<input>/<id>/puzzle.txt` and writes `<output>/<id>/solution.txt` (`#` filled, `.` empty).
