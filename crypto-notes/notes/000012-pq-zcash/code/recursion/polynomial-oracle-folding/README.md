# Folding polynomial oracles with Module-SIS: code

These programs go with [the page on folding polynomial oracles](../../../notes/recursion/polynomial-oracle-folding.md). A `.out` file holds the output of the program of the same name, and each C++ file gives its compile command at the top.

- `enumerate.cpp` checks the hypothesis of Lemma 2(b), that a prime ideal above $p$ in $\mathbb{Z}[X]/(X^{64}+1)$ has no nonzero element of norm at most 27. The lemma uses this to show that the difference of two folding challenges is almost always invertible. The search is exhaustive and exact: floating point only proposes a triangular matrix, which the program then certifies in integers. It visits $2^{30.4}$ nodes in a minute or two, and needs GMP. As a control, `./enumerate 40 1300` finds the 10 short vectors of a sublattice, up to sign.
- `ideal_basis.txt` is its input: a reduced basis of the ideal $`(p,\ X-5^{(p-1)/128})`$, one vector to a line.
- `constants.py` checks in exact arithmetic that those vectors are a basis of that ideal. It also computes the constants and Gaussian estimates of Sections A, C and D, and the block sizes for $A$.
- `sizes.py` computes the constants of Sections E to G, and the bounds, retries, block sizes and proof sizes of Section H.
- `kernels.cpp` times the passes of the open step at rank 4: commitments, the shortness test, the range and norm terms of the sumcheck, the values $V_j$ and the fold. It also times one pass over the digest matrix $B$ at ranks 4 and 5, on filler data. It links the kernels of [the lattice-node design](../../systems/lattice-node-design/) and requires AVX-512, OpenSSL and GMP. Three runs are in `kernels_times.out`.
