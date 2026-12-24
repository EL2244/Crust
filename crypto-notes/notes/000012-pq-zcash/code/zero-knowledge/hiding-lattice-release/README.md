# A hiding release for lattice merge proofs: bounds

These scripts compute the figures of [A hiding release for lattice merge proofs](../../../notes/zero-knowledge/hiding-lattice-release.md). Run one as `python3 NAME.py`; its output is in `NAME.out`.

| Script | What it computes |
|-|-|
| `hiding_bounds.py` | The constants of Sections B and C: the bound on the inner fold, the tails in Lemmas 2 and 3, the terms of Theorem 6 and the loss from seeded randomness |
| `soundness_bounds.py` | Those of Sections D to H: the errors of Theorem 7 and Proposition 9, with the lattice term in strict time, the query counts, list sizes and round errors of the final proof, and the lattice block sizes |

[The prototype of the lattice-node design](../../systems/lattice-node-design/) runs a variant of this release, with its final proof.
