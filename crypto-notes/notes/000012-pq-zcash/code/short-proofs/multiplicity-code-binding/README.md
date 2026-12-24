# Binding a long public string with short digests and multiplicity codes

These programs compute figures for [the page of the same name](../../../notes/short-proofs/multiplicity-code-binding.md). Run a script from this folder with `python3 NAME.py` (some need numpy); `NAME.out` is its output.

**List recovery (Section B)**

- `certificates.py` takes each threshold and finds a $j_0$ and $W$ that certify it, in exact arithmetic.
- `weights.py` gives the least loss without hidden derivatives, for three choices of weights.
- `interpolation_toy.py` runs the interpolation of Theorem 1 on seven instances over small prime fields. It checks the support and number of the conditions, solves them, and checks that the covered words are roots and that 50 random words are not. It finds the covered words by enumeration in two instances, and takes the planted ones in the rest. The instances are too small for the theorem's inequality, and were chosen to have a nonzero solution.

**Hash calls (the opening table and Section H)**

- `exact_rows.py` verifies the certificates over exact rationals using divided differences. It then evaluates Theorem 5 in double precision on the thirteen short-digest rows, together with their margins. For the three rows whose margin exceeds 1 it also attempts an extra bit of soundness, it prints Section G's example, and it repeats the rows with each digit reduced from 8, 16, 24 or 32 random bits.
- `rows.py` gives the short-digest rows at $\lambda'=84$, the Reed–Solomon, Johnson-radius and capacity trees, and the lower bounds of Section C. `python3 rows.py search` also searches for short-digest rows at $\lambda'=104$. That is a long run, and its output is `rows_search.out`.
- `multiplicity_trees.py` gives the two multiplicity trees.
- `folded_trees.py` gives the two folded Reed–Solomon trees.
- `prime_costs.py` expresses a BLAKE3 compression as constraints over the 65,521-element field, tests those constraints, and tallies what working in that field costs: calls, the bridge to a binary prover, range checks and the aggregator's commitments. It takes `exact_rows.out` and `multiplicity_trees.out` as input.

Call counts are computed in double precision. The searches cover strata of two heights and do not try every case, so there may be counts smaller than the ones found.

**Prototype (Sections D to G)**

`sh run.sh` compiles `bind.c` and produces `bind.out`. `sh run.sh time` additionally redoes the timings recorded in `times.out`. The prototype requires AVX-512 along with VPCLMULQDQ and GFNI.

- `model.h` contains the cells, the ternary trees, the chain and the aggregator's challenge. Each cell is a single BLAKE3 compression, and its 64-byte output represents an answer of $H_2$.
- `rs_tree.h` implements the Reed–Solomon tree with $w=1$, and the pin over GF(2^128).
- `short_digests.h` has the short digests. Positions are cosets of the order-16,380 subgroup and leaves are cosets of the order-1,260 subgroup. With this choice, both encodings are discrete Fourier transforms.

As in Section D, the aggregator's commitment is ideal. The verifier accesses the batch directly (it contains one wallet) and recomputes every checked symbol and column from the definitions. The tests use 8 bits of grinding and words from a fixed seed. For each check of the two verifiers, `bind.out` has a forgery that this check refuses, and that passes when the check is switched off. The timings in `times.out` were taken on a single core of an Intel Xeon Platinum 8375C at 2.9 GHz, using GCC 13. Each figure is the median, over three runs, of the per-run median.
