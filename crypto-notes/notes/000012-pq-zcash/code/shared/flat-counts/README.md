# Sizes and bounds for the flat design's format

These Python modules compute the figures of [the flat design's format](../../../notes/systems/flat-parameter-set.md), with its sets A, U and C. [The flat design](../../../notes/systems/flat-design.md) is our ledger without recursion. Scripts in other folders import the modules. `block_bytes.py` and `joint_bound.py` need [`../ledger-readings`](../ledger-readings/).

| File | What it holds |
|-|-|
| `payment_proof.py` | A wallet proof's parameters, bytes and hash calls, and the classical bound for one type of proof |
| `pooled.py` | That bound over all types of proof, as in Theorem 1 of the page |
| `joint_set.py` | The format's settings and types of proof |
| `block_bytes.py` | The size of the block proof |
| `joint_bound.py` | The quantum bound of Theorem 2, which the page sketches. Its term Hit, for keyed trees, takes the value on a permutation, which is also only sketched |

All the bounds take ideal oracles. The classical ones value collisions by TurboSHAKE's security claim ([Bertoni et al.](https://eprint.iacr.org/2023/342)). The short digests of sets U and C need the *extended claim*, stated in the page's introduction, and keyed epoch trees need [Assumption KT](../../../notes/systems/flat-parameter-set.md#false-reads). The quantum bounds take an ideal hash and tune their free parameters by local search.

A query spent on a block proof is not spent on a wallet proof. With `sh=1` in a parameter set, the classical bound charges the larger of the two errors per query and not their sum, by [Lemma (budget)](../../../notes/systems/flat-parameter-set.md#two-counts). The quantum bound adds the two terms.
