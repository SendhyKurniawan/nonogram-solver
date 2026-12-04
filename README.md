# nonogram solver — 2N divide-and-concur, golfed

Entry for make.fun's [best nonogram solver](https://make.fun/bounty/nonogram-solver-01-run-20261202) bounty.

`a` is one Brotli-11 blob of the whole program; `main.ts` decompresses it and runs it. Two files, ~860 B
of entry size, nothing installed.

## Method

Each line is solved exactly by a small max-sum DP over its clues (a prefix sum of the cell weights makes
each placement score O(1)), reconstruction walked back from the best score. Rows and columns are projected
alternately with a half-step hysteresis and a `0.995` momentum term, so a line's binary choice becomes a
weight for the next sweep; the sweep pair alternates direction and the run stops when a projection repeats
the previous one, or when the iteration budget `45e7 / cells` runs out.

One configuration only: no transposed retry, no per-config bookkeeping. On 200 fresh generator seeds, large
tier, it solves 181 exactly. Practice set: 1,000,000.

## Run

```
node main.ts    # reads $MAKEFUN_INPUT_DIR/<id>/puzzle.txt, writes $MAKEFUN_OUTPUT_DIR/<id>/solution.txt
```

Node 22, standard library only, deterministic: two runs are byte-identical.
