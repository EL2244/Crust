# The flat design's security bounds, in numbers

These modules evaluate the security bounds of [the flat design](../../../notes/systems/flat-design.md), our ledger without recursion, and above all those of [its quantum reductions](../../../notes/quantum-proofs/quantum-ledger-reductions.md). The bounds take ideal oracles, and have terms for attacks on the hash that the circuits compute. A *reading* is a choice of values for those terms. The quantum readings take them from an ideal hash, and the classical ones from TurboSHAKE's security claim ([Bertoni et al.](https://eprint.iacr.org/2023/342)). Sections S3 and S9 of [a supplement](../../../notes/quantum-proofs/quantum-ledger-reductions-segments.md) explain both, and our allowances for the honest parties' work.

| File | What it computes |
|-|-|
| `flat_bound.py` | The quantum bound, for wallet proofs with six or seven rounds of challenges |
| `six_round.py` | The bound under each of our ways of rewinding the attacker, for six rounds of challenges |
| `by_tag.py` | The bound of `flat_bound.py`, with calls counted separately for each use of the hash |
| `classical.py` | The classical bound, and the sizes of wallet and block proofs |
| `list_proof.py`, `proof_size.py` | A search for the shortest block proof at a given proving cost, and its error in each round |

The quantum modules name parameter sets as Section S3 does: `base` is the design's own, and the others have smaller errors or wider digests. `classical.py` follows Section S9, which names three sets by their classical bits, so the base set is `112` there.

Block-proof sizes come from a model with assumed unit costs, scaled to [the proofs of our block prover](../keccak-block-proof/means.out).

Scripts in other folders import the modules, which need only Python 3 and [the measured sizes](../flat-oracles/). In the environment, `JOBS` sets the number of processes and `RD` lists the readings.
