# The constant in the length bound for adaptive verifiers

`constant.py` evaluates the constant $c$ in Theorem 21 of [the lower bound on signature length for adaptive verifiers](../../../notes/signing/plain-signature-floors-adaptive.md). It uses the form of Remark 24, in which $\ell_R$ and $\ell_G$ are free.

For each setting on a grid, it computes the parameters of the proof in floating point, checks their side conditions, and finds the least $c$ that covers the proof's bounds. The largest value on the grid is about 1,000. The last line gives the fewest signatures, and the least ratio of queries to success, that the forger of part (ii) needs over a few small settings.

Run `python3 constant.py`. The output is in `constant.out`.
