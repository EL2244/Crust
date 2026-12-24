# Scripts for extraction through recursion

These scripts go with [Extracting through recursive hash-based proofs](../../../notes/recursion/soundness-through-recursion.md). They need Python and NumPy. Run each as `python3 NAME.py`; its output is stored in `NAME.out`.

- `bounds.py` computes the figures of Section G at profiles P1 and P2: the extraction and view bounds, their sums over typed levels, and the limits set by the reductions' running time. It prints them as base-2 logarithms. It then simulates a compressed oracle with two cells, as a toy test of Lemma 1(b) in which light blocks have flip fraction zero.
- `shapes.py` computes the round errors of the proof system of Proposition 1 at both profiles, with the rounds, challenge lengths and calls per attempt of the wallet proofs.
- `line.py` tests the line step of Proposition 1 exhaustively over a field of eight elements.
- `blinding.py` checks two steps in the proof of Lemma 3 with explicit matrices, on small cases: the overlap of the two database measurements in World 2, and the Grover step.
- `sealed_leaves.py` evaluates the hiding bound of Lemma 7, and tests the chi-square count in its proof on toy hash functions.

`bounds.py` works with the call counts in `shapes.out`, and with the unit times of [the shared prover](../../shared/blake3-proof) as listed in Section 6.1 of [the hiding binary-field IOP](../../../notes/zero-knowledge/hiding-binary-iop.md). The length of the prover's chain from seed to key is that of [the page on the wallet proof](../../../notes/short-proofs/blake3-leaf-proof.md#seeded-randomness).
