# Benchmarks and timing tests

Here are the programs behind the measurements on [the front page](../README.md) and in [the chapters](../writeup), together with their output. No program measures anything beyond its own process.

| folder | subject | tables in [results](results) |
|---|---|---|
| [compare](compare/README.md) | times of whole operations, and comparison with other libraries | speed, warm, forced512, load, carried, builds |
| [ideas](ideas/README.md) | slowdown with one optimization removed, cycle counts for the Keccak routines, vector width, profiles, instruction rates | ideas, keccak, wide, shares, rates |
| [ct](ct/README.md) | statistical timing tests on classes of secrets, single inputs, stack positions and instruction forms | placed, forms, forms-mxcsr, reloads, modes; the main test in [ct/results](ct/results) |
| [taint](taint/README.md) | tracking of secrets through whole calls, and stack depth | taint, loads, marks, stack |
| [dmp](dmp/README.md) | Apple's data-dependent prefetcher and the ML-KEM message | dmp |

The tables are tab-separated files, each beginning with a header line. Three scripts in results operate on them and require only Python 3.

| script | function |
|---|---|
| [tables.py](results/tables.py) | prints the tables of times and speedups in the [README](../README.md#implementation-and-performance) and the [results chapter](../writeup/speed.md) |
| [figures.py](results/figures.py) | prints the medians, ranges and derived tables that the text quotes |
| [join.py](results/join.py) | joins the output of several cores into forms, forms-mxcsr and dmp |

One more table, [vectors.tsv](results/vectors.tsv), holds runs of `make check` on the complete published vectors on three further cores.

Counts of instructions, blocks, and calls do not vary from machine to machine. The scripts that print them are [counts_keccak.py](../code/tools/counts_keccak.py) and [counts_arith.py](../code/tools/counts_arith.py).

Tests, benchmarks and the searches inside proofs draw their noise from SplitMix64, Marsaglia's xorshift or Knuth's MMIX generator, with the published constants.
