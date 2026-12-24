# Scripts for the barriers to merging hiding proofs

These go with [Barriers to linear and black-box merging of hiding proofs](../../../notes/recursion/mergeable-hiding-accumulation.md). Run each with `python3 NAME.py`; `NAME.out` is its output.

- `barrier_values.py` evaluates the bounds for Section H, at illustrative query counts and entropies, and the few figures of Sections B and C. It also checks the inequality behind Lemma 1 on a grid.
- `label_encoding.py` implements the encoder and decoder from the proof of Lemma 5, and checks on 3,000 small adaptive runs that decoding returns the oracle's list of strings.
- `fourier_toys.py` needs numpy. It checks the identities in the proof of Theorem 1 on small random predictors. It then builds the page's two malformed keys. One has a block-diagonal matrix for which LWE is easy by design, and a target with no short preimage (after Corollary 1). The other is a dual-Regev key $y=Mz/3$, whose owner decrypts with the short vector $z$ that they chose (end of Section B).
