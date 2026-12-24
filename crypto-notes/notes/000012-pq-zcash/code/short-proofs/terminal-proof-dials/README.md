# Bounds for the terminal's options

[`bounds.py`](bounds.py) evaluates the bounds in [Trimming the terminal while keeping its analysis](../../../notes/short-proofs/terminal-proof-dials.md): the bits of one heuristic step (Section 0), an honest prover's failures in a sorted tree (Section 2), the grinding at the roots of two-level layers (Section 4), the sums over a suffix and its layers (Section 5), Theorems B and B′, with and without the honest load and with the time of their reruns (Section 7), and the bits at 128 bits per round (Section 8). For the two theorems it searches over the number of new columns per rerun and over the share of reruns that may deviate.

It reads the parameter sets of [the terminal](../recursive-backend-block-proof/shapes) and of [the terminal with matched tags](../../zero-knowledge/hidden-proof-layers/shapes). The arithmetic is in floating point, and Section 7's bounds leave out the terms that stay below $2^{-40}$ in this range.

Run it with `python3 bounds.py`. It needs only the standard library, and its output is saved in [`bounds.out`](bounds.out).
