# A parameter set for pad-column masks

`python3 fits.py` looks for the shortest masked proof of [the page on pad-column masks](../../../notes/zero-knowledge/pad-column-masks.md) that has room to check two proofs of its own type (Section 4). It counts the hash calls and bytes of one proof, and evaluates the six errors of Theorem RH-S, in bits and before grinding. For the set that the page quotes, it also counts the bytes of the multipliers and of the prover's randomness. Its output is in `fits.out`.
