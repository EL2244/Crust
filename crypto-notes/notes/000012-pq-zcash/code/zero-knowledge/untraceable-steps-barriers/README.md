# Steps that leave no trace

Calculations and small simulations for [Steps that leave no trace](../../../notes/zero-knowledge/untraceable-steps-barriers.md). They need Python 3 with numpy, and each runs in about a minute or less. Run each program in this folder; `NAME.out` is the output of `NAME.py`.

| Program | What it computes |
|-|-|
| `merge_floors.py` | The members served by a canonical trie (Lemma 3), the bodies and bytes that a merge must hand on, with how they depend on $Q$ and on the lengths of strings (Theorem 12), the losses and budgets in Theorem 14, and the bytes of Section 6 |
| `clique_bound.py` | The inequality in the proof of Theorem 14, its bound against several rules for choosing partners, and the tokens that cuts need in binary trees and in forests |
| `opened_proofs.py` | What one fetch saves, in tokens on a binary trie and in bytes on a four-way trie; Theorem 21's count on random trees; and the shared-tree sizes of Section 8 |
| `self_verifying_size.py` | The least size of an ideal proof whose message is as long as itself (Section 6) |
| `tester_toys.py` | Illustrations of the tester in Corollary 4, the service in Corollary 5, the rejection rule in Theorem 18 and the swap in Theorem 19, each with a control |
| `ideal_world.py` | The world of Section 3 and the schemes of Propositions 25 and 26, with two controls: a merger that salts its nodes and so leaves a trace, and challenges derived from $H$, which are forged as in Lemma 8 |

All oracles are ideal tables, sampled lazily. The sizes of proofs are inputs, taken from the [logged design](../../../notes/systems/logged-design.md): 30 kB for an approval proof, 109 kB for a merge proof on one input, 232 kB for one on four, 186 kB for a wallet's upload, and 1.2 kB for what a merger hands on with each payment. The 60-byte digests are that design's too.
