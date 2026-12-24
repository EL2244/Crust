# Short hash-based proofs, and what they cost

`python3 sums.py` reproduces two small calculations from [the page](../../../notes/short-proofs/short-hash-proofs.md). Its output is in `sums.out`.

- Appendix F.1: the number of classical hash calls at which the errors of two to five heuristic steps add up to 1. The terms come from different ideal models, so the sum only checks the parameters.
- Section 3, and Section 2 of [the page on terminals](../../../notes/short-proofs/recursive-backend-block-proof.md): the number of payments from which a block without memos is smaller than Tachyon's, whose sizes come from [`shared/tachyon-sizes`](../../shared/tachyon-sizes/).

`python3 lower_bounds.py` evaluates the lower bounds of Appendix E for both classes, and prints the shape at which each is least (`lower_bounds.out`). It needs NumPy and SciPy, and takes about an hour of processor time.

[`wrap/`](wrap) is the wrapping layer of Appendix C: Wrap, Compress, the unit option and the double forms, with tests, sizes and times.
