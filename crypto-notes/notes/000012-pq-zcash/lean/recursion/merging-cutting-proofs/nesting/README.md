# The merge proof as a type that nests

This folder joins the parts of [the development above it](../README.md) into one system of types, for [merging and cutting proofs](../../../../notes/recursion/merging-cutting-proofs.md) and Parts 1 to 4 of [its Keccak instance](../../../../notes/recursion/merging-cutting-proofs-instance.md). The statements are collected in [`Nesting/Statements.lean`](Nesting/Statements.lean). The Keccak permutation, its gates and the placing of calls on a grid come from [the flat ledger](../../../systems/flat-ledger-theorems) and [the logged ledger](../../../systems/logged-ledger-theorems).

## The system

[`Nesting/System.lean`](Nesting/System.lean) defines two types, compiled as in Definition 2: the small leaf, and a node whose slots each hold a leaf or a node. The hash is a sponge on padded strings, one running sponge gives the six digests, and a slot proves Check of its child and the predicate on anchors. Headers declare sizes and heights. A `Kit` holds the two hypotheses of Theorem 3: the gates hold the permutation, and the shape fits the grid.

| Theorem | What it proves |
| --- | --- |
| `types_meet`, `weights_meet` | The leaf meets (L), the node meets (N), and sizes with heights meet (Wt). So Theorem 1 applies, given the experiment, κ and the work factors |
| `slot_sound`, `leaf_sound` | Every bit solution of a slot has a valid word, and every bit solution of the leaf gives a witness |
| `leaf_complete`, `merge_complete` | From a witness, or from passing children and local data, there is a prover that fixes its columns first, answers round by round and passes Check at all challenges |
| `any_depth` | Every tree of merges within the caps has records that pass V's tests and a passing body at its top, if some nonce passes the grinding in each round |
| `finders_collide` | The two finders for digests win only with two encoded transcripts that collide under the truncated hash |
| `anchors_sound` | The step of Lemma S1: under a true anchor, the child's port is that anchor or an earlier one, or the local data collide with the true chain |
| `anchors_keep`, `anchors_lift` | A merger can keep the child's anchor, or move it to any anchor whose tree has a path from it |

## The instance

[`Nesting/Instance.lean`](Nesting/Instance.lean) builds a `Kit` for the type "two nodes" of Appendix A: Keccak with twelve rounds, 196 gates on rows of 1,621 entries, a grid of 64 × 102 and 20,480 columns of 800 symbols. Its theorems hold for any bases of the three fields.

| Theorem | What it proves |
| --- | --- |
| `keccak_calls`, `keccak_types_meet` | A slot has 1,509 + 16 calls, and on this grid the two types meet the hypotheses |
| `keccak_perm`, `keccak_sponge`, `keccak_vector` | The permutation is Keccak-p[1600, 12] of FIPS 202, in [note 000014](../../../../../000014-standards/), on the bits of the state, the hash is its sponge with a rate of 136 bytes and 64 bytes of output, and one call gives a published value of TurboSHAKE256 |
| `keccak_errors` | The six round errors |
| `setting_one` | Setting 1 of Section 6. For T ≤ 1.15 · 2^116, which is above 2^116.2, links of 256 bits and the work factors 2^255 and 2^247.5, extraction fails with probability at most κ + 0.44 |
| `setting_one_numbers`, `setting_one_shapes` | The caps, grinding bits and sizes of that system are those of Section 6 and Appendix A. A chain of 64 merges and the full tree over 4,096 leaves are within the caps |
| `honest_experiment` | An honest prover that shows one leaf meets the hypotheses on the experiment, work factors included |
| `simplest_setting`, `no_integers_setting` | With other weights and lines, the same types are in the setting of the simplest case, and meet (L) and (N) in that of the variant with Δ = 2^13 |

[`Nesting/Closed.lean`](Nesting/Closed.lean) and [`Nesting/FixedFields.lean`](Nesting/FixedFields.lean) fix the three fields and links of 256 bits, and show that hypotheses hold together. The experiments on Keccak show a leaf and no node.

| Theorem | Hypotheses of | Instance |
| --- | --- | --- |
| `setting_one_hyps`, `simplest_hyps` | `setting_one`, Theorem 1, and the simplest case | An honest prover that grinds, with 2^40 queries, and shows its leaf except with probability 2^(−15) |
| `setting_one_premises` | `setting_one` | An honest prover with six queries, which shows its leaf on some run |
| `closure_hyps`; `six_node`, `six_leaf` | `check_closure`; `six_has_node`, `six_cov`, `six_has_leaf` | The two types on Keccak |
| `chain_built` | `any_depth` | A chain of 64 merges, under an oracle whose answers all pass the grinding |
| `anchors_premises` | `anchors_sound` | A tree of 2^14 anchors |
| `toy_closed`, `witness_hyps`, `no_integers_hyps` | Theorem 1, `using_witnesses`, `no_integers` | The node over a leaf of `toy`, a toy with injective hashes |

## Differences from the pages

- Equations are written symbol by symbol, where the pages pack eight into one, and the bits of the Y_i have two rows of their own.
- Each message fills its blocks from the start, in an order that is fixed but not specified. The counts of calls are those of Part 1.
- The leaf shares the node's layout. Its 35 calls stand where a node's slot has path steps.
- There are no void slots. The predicate on tops and the final proof enter only through κ.
- The leaf's decoder is defined by the axiom of choice, as some solution of its linear system, and time is counted in draws, as in the folder above.
