# Indexes and data

This folder contains the indexes and data cited by [the paper](../sylvanite.pdf) and the other pages. Here a claim means one of the theorems C1 to C22 of [SOUNDNESS.md](../SOUNDNESS.md).

| File | Contents | Written by |
|---|---|---|
| reading.md | The lines of definitions under each claim, and the modules that no earlier claim needs | tools/claims.py |
| statements.md | The claims as Lean reads them, with full names | tools/claims.py |
| proofs.md | The theorems from which each claim is proved | tools/claims.py |
| coverage.md | Every function of the code, as proved, not translated into Lean, or test code | tools/coverage |
| mutate/, mutate-spec.tsv | The outcome for each mutant of the Rust code and of the Lean definitions | tools/mutate, tools/mutate-spec |
| check-*.txt, mutants-*.txt, fuzz-parsers.txt, sanitize-tests.txt, miri-unsafe.txt | [Records](../../../tools/check/README.md#records) of runs, each with the hash of the files it was made from | [check.sh](../check.sh), tools/mutate, tools/mutate-spec |
| wasm.md, native.md | Compiler and hashes of the WebAssembly module and of the programs that memcheck runs (x86-64, x86-64-v3, aarch64) | check.sh |
| ct/ | Runs of the [tests for leaks](../bench/ct/README.md): a line for each timed case and processor (cells.csv), the flagged figures (flags.csv), the machines, the cost of disabling speculative store bypass (ssbd.csv, from tools/bench/final), and records of timing, taint tracking and scans, floating point and control-flow protection | bench/ct |
| headers.txt | The response headers by which a server can leave an identifier in Chrome; the first line gives the version | code/wasm/js/test/headers.mjs |
