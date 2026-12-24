# Scripts for the rewinding bounds on Kilian's protocol

These go with [Soundness of Kilian's protocol from a square-root number of rewinds](../../../notes/recursion/kilian-rewinds.md). Run each with `python3 NAME.py`; its output is in `NAME.out`. `benchmark_bits.py` and `lossless_finder.py` need numpy. In file names and output, a "floor" is a lower bound and a "law" is a distribution.

- `benchmark_bits.py` computes the hash lengths and lower bounds at the benchmark of Section 6, and the constants quoted in Sections 5 and 6. It takes its optima over finite grids.
- `birthday.py` computes the probability of a clash exactly, for small random distributions of views, and compares it with Lemma 1, for several alphabets and for bits.
- `lossless_finder.py` evaluates the finder of Theorem 1(c) on a grid: its probability of a clash, and its mean number of reruns.
- `canceling_table.py` samples the canceling table. It checks property (i), the probability that the table misses a fresh view, and a simpler variant of the stopping rule of Theorem 2(b).
- `keyed_address_floor.py` and `nonadaptive_floor.py` play small versions of the PCPs of Theorems 3 and 4(a), each against one greedy reduction.
