# Constants for the lower bound with slow verifiers

`constants.py` does the arithmetic for [the lower bound on timed hash-based openings with slow verifiers](../../../notes/short-proofs/slow-verifier-opening-floors.md). It checks the one-variable inequalities of Lemma 4, evaluates the main constants in the proof of Theorem 1, and finds the size at which that theorem takes effect (Section 4). All arithmetic is in ordinary floating point.

Run `python3 constants.py`. Its output is in `constants.out`.
