# Costs of hidden queries

`costs.py` computes the figures in Sections 6, 8 and 9 of [Hidden queries: extracting from lattice folds without rewinding](../../../notes/recursion/hidden-queries-lattice-folds.md). It searches a grid for the parameters with the shortest messages per merge, and prints their sizes, operation counts and block sizes, the counts for the leaf, the ratio of the two costs in Theorem 1's running time, and the loss of the reduction. One line gives the growth of the modulus per level if merges drew no fresh rows (end of Section 8). The last lines set the terms of Theorem 1 side by side, price digests and the key of a pseudorandom function against the reduction's time (Section 6), give the verifier's work on a chain, and find the block sizes at which the LWE term lasts until $2^{128}$ queries.

Run it with `python3 costs.py`. Its output is in `costs.out`.
