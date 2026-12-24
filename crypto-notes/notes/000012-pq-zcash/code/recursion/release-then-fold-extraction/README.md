# Bounds and sizes for the reference fold

`bounds.py` computes the figures in Section G of [Extracting every leaf from a tree of lattice folds](../../../notes/recursion/release-then-fold-extraction.md).

For each example tree, with and without work bits, it evaluates the constants of Section A and the bounds of Theorem 1 and Corollary 2. The work factors and the final proof's extraction error are inputs, with the values that Section G assumes. It also prints the sizes of the fold's messages, and the BKZ block size for its Module-SIS instance, using `../../shared/lattice_size.py`. It then repeats the bounds with a race limit of 1 on the leaves' digests, and the bounds and sizes for a leaf that holds a payment.

Run `python3 bounds.py`, which takes about ten seconds. The output is in `bounds.out`.
