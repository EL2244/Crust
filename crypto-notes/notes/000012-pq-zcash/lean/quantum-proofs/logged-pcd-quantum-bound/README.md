# Lean for the quantum bound for logged proof-carrying data

These files prove the probability bounds of [the main page](../../../notes/quantum-proofs/logged-pcd-quantum-bound.md) and [its supplement](../../../notes/quantum-proofs/logged-pcd-quantum-lemmas.md). Start with `main_extraction_rounded` in `InstanceStatements.lean`, which is Theorem 1 in the form of Section 1, for any system that meets the concrete form of Definition 1, (L) and (N) described below. It bounds the probability of acceptance minus the probability that the extractor returns a witness, with a preimage of the leaf's first digest (`witness_means`). The statements are in the files of this folder, in the namespace `LoggedPcdResults`. Definitions, proofs and two files of toy instances are in `QuantumRewinding/`.

## The model

States are vectors in finite-dimensional complex spaces, and the initial state is pure. All oracle cells have the same finite type of values, and hashes are fixed functions. A program is a finite family of Kraus operators, one for each history.

The extractors, collision finders and collapsing games are explicit programs, and the content of the theorems is that these particular programs meet the bounds. Time and circuits are not modeled, so their efficiency, and the time that the clock saves, rest on the written proofs. Fill calls Dephase and Test on a chosen realization of each effect, and `realisation` shows that neither Dephase nor the acceptance of Test depends on the choice, among isometries of the whole space.

Definition 1, the hypotheses (L) and (N), and the conditions (A1) to (A5) are in Section 2 of the main page. `RoundNodeSpec` is their concrete form (paths only, padded finite sets, one field, one string). The proofs use abstract properties of the format, `Data.Hyp`, which `concrete_hypotheses` derives from the concrete form. The namespace `WideBottomModel` holds a wider abstract model, in which every round may commit to a string and the bottom of the path may be a node. `wide_model` embeds the first model in it. For later strings, and for the additions of Corollary 1 and Theorem 2, the abstract properties are hypotheses, matched to the page by hand.

## What is proved

| Result | Lean | Remarks |
|-|-|-|
| Lemma 1, the ridge identity | `ridgeIdentity` | |
| Lemma 2, Test, Search and Dephase | `test_bounds_form`, `search_bounds`, `dephase_bounds` | With the arithmetic of the call counts of Test and Search. Dephase's error is bounded on returning histories only |
| Lemma 3, forks | `fork_sites` | |
| Lemma 4, bad challenges | `bad_challenge_bound` | |
| Lemma 5, names | `name_bound`, `name_bound_read` | For items and for read labels |
| Lemma 6, Fill | `fill_bound_form` | After any program, given bounds on the advantages of its games |
| Lemma 7, the read | `read_bound` | For any nontrivial additive character of a binary field with at least four elements; `trace_character` supplies one |
| Lemma 8(a), the Ligero instance | `slotRoundBound`, `slotRoundBound_type`, `ligero_hypotheses` | See below |
| Lemma 9, classical queries | `classical_fork_bound`, `classical_main_extraction`, `forks_flags` | See below |
| Lemma 10, the clock | `clock_error_bound` | The error bound |
| Proposition 1, depth 0 | `depth_zero_bound_form`, `depth_zero_later` | With one string, and with later strings |
| Theorem 1 | `main_extraction_bound`, `main_extraction_rounded`, `main_extraction_later`, `main_extraction_keyed` | Only the one-string form has the mean over a finite set of keys |
| Corollary 1, one read | `node_bottom_read_bound_form` | |
| Theorem 2, a whole chain | `whole_chain_bound` | |
| The games are valid collapsing games | `programs`, `programs_wide`, `programs_chain`, `later_programs`, `clock_error_programs` | These also bound the weights of the finders and extractors |
| The extractor ends in an accepted state that keeps its item | `final_measurement` | |

`depth_zero_later`, `main_extraction_later`, `node_bottom_read_bound_form` and `whole_chain_bound` are in the wider model, so all four results have a form with later strings. They take the fork bound as a hypothesis with a number $B$ for $\Lambda^2$. `forks_plain` proves it for $\Lambda=2q+\sqrt{\bar{r}}$, and `forks_flags` for the $\Lambda$ of Lemma 9.

For Lemma 8(a), `curve_agreement` proves the correlated agreement theorem of [Ben-Sasson et al.](https://eprint.iacr.org/2020/654) (Theorem 6.1) by counting the zeros of an error locator. `slotRoundBound` gives the three round errors, shows that the decoded wires of a good pair meet the constraints and give the symbol, and shows that honest provers pass the tests. Lean chooses the decoded wires rather than computing them. `ligero_hypotheses` concludes Definition 1, (L) and (N) for a system of Ligero types and any hashes. It assumes the property of the circuits: wires that meet the constraints are a witness in a leaf, and hold slices that pass Check in a node. A body in Lean is indexed by position, and a slice is read from the word without the record, so the word must hold the position of each opening, as the page's bodies do. For a node, that property and parts (b) and (c) rest on the written proof. `ligero_leaf` meets it with a leaf whose relation is given by linear constraints and products, and `ligero_leaf_complete` shows that under every oracle a tree over the columns of a witness extends to a body that passes Check, with a record that fits. No node of this kind is built in Lean.

## An instance at every depth

The *forwarding chain* (`ForwardingChain.lean`) is a system in the concrete form, over a binary field $K$ with at least four elements. The leaf commits to a string by a Merkle tree and opens $t$ random columns, and its witness is a string with at least half of the columns right. A node has one child. It commits to a word that holds the leaf's body, logs the symbol, and tests the leaf's body, its child's digest and one random combination of all the symbols below it. So it merges nothing, but records and bodies have the same size at every level, and $\hat{\varepsilon}=\max(2^{-t},1/|K|)$. Acceptance is (A1) to (A5) on a path of the attacker's choice.

| Statement | Lean |
|-|-|
| Definition 1, (L) and (N) hold at every depth, for all hashes, trees and column tests | `chain_hypotheses` |
| An honest prover makes $d+1$ classical queries and is accepted with probability 1. For a string with every column right, it exists for binary Merkle trees and all hashes, once a word can hold a root and $t$ openings | `chain_complete`, `merkle_instance` |
| Let $`h_{\mathrm{dg}}`$ and $`h_{\mathrm{tr}}`$ be injective, and $`h_{\mathrm{nm}}`$ injective on the contents of accepted paths. Then all hypotheses of Proposition 1, Theorem 1, Lemmas 9 and 10, Theorem 2 and Corollary 1 hold with Hash equal to 0, for every attacker (with $d,q\ge 1$ for Lemma 10) | `chain_extraction`, `chain_classical`, `chain_clock`, `chain_whole`, `chain_one_read` |
| Such hashes exist at every depth. A digest is the string itself, so the leaf's record shows its string, and a name lists all the records below it | `flat_instance` |
| No binary Merkle tree has such hashes | `merkle_collides` |
| With those of `flat_instance`, at $d=64$, $q\le 2^{60}$, $\hat{\varepsilon}=2^{-127}$, $\delta=1/8$ and $\vert K\vert=2^{128}$ the error is at most 0.16 | `chain_numbers` |
| With any hashes and a tree of depth $h$, the error there is at most $0.16+65(75+32h)\varepsilon$, if each game and the finder have advantage at most $\varepsilon$ | `chain_numbers_hash` |
| With injective hashes, a statement without a witness is accepted with probability at most the error of Theorem 1 | `chain_sound` |
| If $d\ge 1$ and nodes skip the leaf's Check, such a statement is accepted with probability 1 | `chain_broken` |
| If only $g<\ell/2$ columns can be right, a prover is accepted with probability at least $(g/\ell)^t$, so the round error is needed | `flat_cheat` |

So the rows with Hash equal to 0 show that the hypotheses hold together, and say nothing about compressing hashes. For those the terms of Hash are parameters of the bounds, and Lean bounds them for no attacker.

## Toy instances

Four files fix all the data of the chain in toys over the field with $2^{128}$ elements, with $t=127$, depth at most 64 and the hashes of `flat_instance`. In each the honest prover is accepted with probability 1, and the hypotheses of the results in the third column hold together.

| File | A column $v$ is right if | Results met | The extractor succeeds with probability at least |
|-|-|-|-|
| `RootChainInstances.lean` | $v^2+v=x$ | Proposition 1, Theorems 1 and 2, Lemmas 9 and 10 | 0.87 (`extraction`, and `clock` and `whole` at depth 64) |
| `QuantumRewinding/SquareChainInstances.lean` | $v^2+v=x_p$ at column $p$ | The same, and Corollary 1 | 0.87 (`main_instance`, `whole_instance`, and `one_read_instance` and `clock_instance` at depth 64) |
| `WideModelInstances.lean` | $xv=1$ | The four results in the wider model, at depth 0 for Proposition 1 and 64 otherwise | 0.87 (`zero_instance`, `main_instance`, `read_instance`, `whole_instance`) |
| `ClosedInstances.lean` | $xv=1$, or it is among the first 63 of 128 | Proposition 1, Theorem 1, Lemmas 9 and 10 | $1-2^{-110}$ (`inv_extraction`, `inv_classical`, and `inv_clock` at depth 64) |

In the last, the statement 0 has no witness, and its prover at depth 64 is accepted with probability between $(63/128)^{127}$ and $2^{-110}$ (`inv_sound`). With a binary Merkle tree and any hashes, an honest prover meets the hypotheses of `chain_numbers_hash` other than the bound $\varepsilon$ (`tree_instance` in `SquareChainInstances.lean`).

Three toy Ligero leaves over the same field, with binary Merkle trees and any hashes, meet Definition 1, (L) and (N), and have an accepted path under every oracle:

- `ligero` in `RootChainInstances.lean`: eight columns, $v^2+v=x$, round errors at most $2^{-124}$.
- `leaf_instance` in `QuantumRewinding/SquareLigeroInstance.lean`: 64 columns, the same equation in eight places, round errors at most $2^{-121}$.
- `invLeaf_is` and `invLeaf_accepts` in `ClosedInstances.lean`: 2,048 columns, inverses. With a word of 256 entries it has a good pair for all challenges, whose symbol is the inner product with that word (`symLeaf_is`, `symLeaf_good`).

`later_string_instance` is a toy leaf with a string in round 2, and `later_instance` in `WideModelInstances.lean` meets the hypotheses of `depth_zero_later` and `main_extraction_later` on it, with no bad challenge. It is the only system with a later string, so none has both a node and a later string. `fill_instance` is a supply of two colliding values for Lemma 6.

Two attackers test the model. `game_collision` wins the collapsing game with advantage 1/2 from any collision, while `game_injective` shows that the advantage is 0 for an injective hash. `superposition_query` learns the parity of two cells with one query.
