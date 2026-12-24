# A signature with shifted keys whose only lattice assumption is Module-LWE

These programs compute the figures in [the page of the same name](../../../notes/keys/rerandomized-lattice-signature.md), for its parameter sets I to III. Run them from this folder. `moments.c` needs gcc and about 3 GB of memory, `bounds.py` needs python-flint, and `scheme.py` needs python-flint and numpy.

| Program | What it does | Output |
|-|-|-|
| `block_sizes.py` | Estimates the BKZ block size of each Module-LWE problem, with [the shared core-SVP formulas](../../shared/lattice_size.py), compares with two published figures for the same ring, and evaluates the table of query limits in Appendix A.4 | `block_sizes.out` |
| `moments.c` | Counts the tuples of 2, 4, 6 and 8 roots of unity that sum to zero modulo q | `moments.out` |
| `bounds.py 8` | Checks the conditions of Appendix A.1, evaluates the linking bound of Theorem B and the statistical terms of Lemmas 1 and 2 and Theorem A in interval arithmetic, and counts bytes. Its argument (2, 4 or 8) is the highest moment that it reads from `moments.out` | `bounds-2.out`, `bounds-4.out`, `bounds-8.out` |
| `scheme.py` | Runs 4,000 spends per set at full size: keys, shifts, signing, the host's test, encoding and verification. It also alters one bit in a quarter of the signatures | `scheme.out` |

In the output of `bounds.py`, bounds are base-2 logarithms, rounded up. The lines `e1`, `eU` and `eX` evaluate Theorem 5 of [the base page](../../../notes/keys/stock-verifier-key-shift.md) for the three distances of Appendix A.5, with the four parts low, cut, mid and top of that theorem.

`scheme.py` tests correctness and sizes, and is not constant time. It draws the matrix and all randomness from numpy's generator with fixed seeds.
