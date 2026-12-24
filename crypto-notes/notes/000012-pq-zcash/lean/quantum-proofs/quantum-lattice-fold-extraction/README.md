# Quantum extraction for one lattice fold: Lean proofs

These files prove Theorems 1, 2 and 3 of [the page on one lattice fold](../../../notes/quantum-proofs/quantum-lattice-fold-extraction.md), with Lemmas 1 to 13, the steps of Corollary 4, and Corollary 5 for a given kept state. The statements are in the files named `…Statements.lean`, and `AxiomCheck.lean` prints their axioms. `ProjectionInequalities.lean` imports only Mathlib, states Lemma 8 and three steps of Lemma 12, and prints its own. The operator library and the oracle come from [logged-pcd-quantum-bound](../logged-pcd-quantum-bound/), the counting of runs from [quantum-kilian-rewinding](../quantum-kilian-rewinding/) and Poisson summation from [gaussian-sums](../../shared/gaussian-sums/).

## The model

**Provers.** Spaces are finite-dimensional and the initial state is pure. The prover is a circuit with q queries at fixed positions, and the oracle's table is a register whose cells start in the uniform state. Keys have any finite distribution, and every quantity is a mean over them.

**The protocol and the extractor** are in `LatticeFold/FoldModel.lean`. `Proto` is a protocol of Section B.1 under one key, and `Run` adds a prover, the predicate Φ and the parameters of the two amplifications. `Run.extract a W` is the extractor's Kraus operator for the copy a and the views W, and `Run.fail` is the probability that Π accepts and the extractor does not succeed.

**The games.** The collapsing game, LWE and the reduction of Theorem 3 are in `ShortGame.lean`. The view game, Module-LWE in normal form and the reductions of Theorem 2 are in `ViewGame.lean` and `Setting.lean`. Every reduction is a definition, and each theorem assumes bounds only on the advantages of these reductions. For Theorem 1 the bounds are collected in `Hard`, in `Extraction.lean`.

**Runs.** A count of n runs says that an operator, a test or a program, as a function of the prover, is one circuit that uses the prover's unitaries at most n times. Operators that do not depend on the prover are free, the checks of acceptance among them. Their cost is argued on the page.

## What is proved

| On the page | In Lean | Content |
| --- | --- | --- |
| Lemmas 1 to 3 | `mass_lemma`, `inverse_moment`, `rate_lemma` | As on the page, for any projector on a cell whose rows sum to 1 |
| Lemma 4 | `fixed_point` | The operator, its number of gates and the three bounds on its function |
| Lemma 5 | `freshness` | The test as a circuit, its operator, and parts (b) to (d) |
| Lemmas 6 and 7 | `pair_from_one_state`, `forking_projector` | As on the page |
| Lemma 8 | `union_bound_complex`, `palindrome_complex` | As on the page, for any complex inner product space |
| Theorem 1 | `extraction_general`, `extraction_four`, `any_rounds` | The general bound, the bound 0.88b for four rounds, and the constants for any number of rounds |
| Theorem 1, runs | `extractor_runs`, `game_runs`, `finder_runs` | The extractor makes at most 1 + 4kκ′ runs. Each game on digests or responses, and the collision finder, makes one run in its first stage and at most 4(2k − 1)κ′ + κ in its second. The runs of the two adversaries in the view game are counted on the page |
| Theorem 3 | `short_collapse`, `clash_gap`, `loss_four` | The bound for any distribution of matrices and secrets, the claim on collisions, and the loss of 4 |
| Theorem 3, rings | `module_collapse`, `normal_form` | Module-LWE samples for uniform ring matrices, and the step from A in normal form to [A \| I] |
| Lemma 9 | `digest_chain`, `chain_collisions` | For abstract validity predicates of the hash and the two levels |
| Lemmas 10 to 12 | `point_count`, `tail_bound`, `planted_key` | As on the page, up to the differences below |
| Lemma 12, steps | `plant`, `view`, `swap` | The identities that isolate a planted row of the key from two openings, over any commutative ring. For two independent shifts with the same finitely supported distribution, and a subadditive norm chosen after seeing only their sum, the sum has norm above 2r at most twice as often as the second shift has norm above r |
| Theorem 2 | `views_collapse` | The inequality, from a bound on the advantage of each reduction |
| Corollary 4 | `views_four`, `response_from_lwe`, `digests_from_chain`, `collisions_from_chain`, `instance_arithmetic` | Each part of `Hard` from Theorems 2 and 3 and Lemma 9, and the sums. The parts are not assembled into one theorem, and those for views and responses take keys whose weights sum to 1, so they do not feed Corollary 5 |
| Corollary 5 | `admissible_exists`, `rerunning` | With the kept state defined as √(w/e)·Πφ. The reruns are not a circuit here, and are not counted |
| Lemma 13 | `sumcheck_rounds` | The bad sets, their densities and the round-by-round property |

Lemma 14, the wallet proof as an instance of `Proto` and the cost model of Section H are on paper.

## Evidence that the statements are not empty

- `toy_extracts`: `fieldProto` has eight columns over a field of 2^133 elements, any injective linear commitment, messages that the prover chooses and one batching round. Each message is its own digest, so `Hard` holds at no cost (`binding_is_hard`). The extractor fails with probability at most 2^−20 on every quantum prover with 2^40 queries, and the honest prover is always accepted. A message has at most one witness, which linear algebra finds, so the instance tests soundness and the count of queries. If the commitment is not onto, a classical prover with n ≤ |F| queries is accepted on a message without a witness with probability at least n/(|F| + n) (`toy_grinding`). For the commitment z ↦ (z, 0) this exceeds 2^−20 at n = 2^114 (`toy_limit`).
- `rerun_instance`: the hypotheses of Corollary 5 are met by the honest prover of `toyProto`, a smaller protocol with empty messages, a single last point and a fixed witness.
- `lattice_extracts`: `latProto` has the commitment [A | I], short responses, any function for digests and one batching round. Take the ring, the shape and the bounds of the smaller set, with center 0 and 3^32 challenges. Under every key some commitment has two views, so `Hard` cannot come from binding. It holds at no cost for provers whose own outputs do not collide, that is, with one valid message for each digest and responses that differ in a submodule on which the commitment is injective (`own_outputs_hard`). On such provers with at most 8 queries the extractor fails with probability at most 2^−20. The protocol meets the hypotheses of `views_four` and `response_from_lwe` on the commitment (`lattice_protocol`, `lattice_responses`).
- `honest_extracted`: one such prover is the honest prover with no mask and columns whose coefficients are 0 and 1, if their commitments are linearly independent or they vanish on the first block (`lattice_honest`). The relation bounds no norm, so linear algebra finds some witness, and one is read off the message if the claims concern only the first block (`lattice_witness_free`). What `honest_extracted` shows is that for such a prover the extractor outputs its own columns, except with probability 2^−20. Independence holds under all keys but a share 2^−128 if the claims are that the first two coordinates vanish and the next eight coordinates of the columns form the identity matrix, whatever the digits after them (`independent_keys`).
- `honest_four` and `honest_lattice`: under a uniform key, the honest prover whose columns vanish on the first block, and so can be read off their commitments, meets all hypotheses of `extraction_four` (the first) and of `views_four` (the second). Its reductions to Module-LWE have the advantage 0.
- `statistical_needed` and `computational_needed`: the extractor always fails with one class of seeds, with dense bad sets, with the zero commitment, and with digests that accept every message. In the first two cases `Hard` holds, and in the last two the statistical conditions do.
- `reductions_fair`, `extractor_pinned`, `reduction_is_test` and `view_probabilities`: the reductions and the extractor are quantum processes. `counts_bind`: n runs tell two provers at distance e apart by at most 2ne, and `first_stage_binds` says so for the first stage of a game.
- `superposition_query`: for any two distinct points and any bit of a cell, some prover with one query ends, with certainty, with the exclusive or of that bit at the two points.
- `hypotheses_needed` and `reduction_detects`: Theorem 3 is false without the norm bound or without the equation, and its reduction wins where LWE is easy. `response_parameters`: the additive term is below 2^−128 for responses in both sets.
- `views_need_mlwe` and `views_reduction_wins`: at the smaller set, with k = 2, an unbounded attack has F = 0 and F′ = 1/2, and some reduction for it has advantage above 2^−12. `views_honest`: an honest opening gives every reduction the advantage 0.
- `parameter_sets` and `views_smaller`: both sets meet the conditions of Theorem 2, with β just above the verifier's 2^23.09 and 2^23.76 and δ at most 2^−180 and 2^−71. At the smaller set, advantages of 2^−40 give α ≤ 2^−31 and φ ≤ 2^−13.
- `game_pinned`, `challenger_pinned`, `mlwe_pinned`, `noise_pinned`, `no_query`, `gates_needed` and `chain_terms_needed` fix the meaning of single definitions.

## Differences from the page

- Rounds and columns are numbered from 0, and r is R − 1. All cells have one type, of which the last round reads the work bits and the seeds.
- The forks share their ancillas. The extractor measures the whole copy at the start, which leaves its output unchanged, and the way back begins with Π_k, which does nothing after the last fork.
- The angles of Lemma 4 are chosen from the threshold and the error, by the existence proof of the page.
- In Theorem 3 the register is finite and p is any positive integer.
- In Theorem 2 the noise has finite support, the register's basis states name integer pairs, and λ is any bound on a nonzero representative of each J_s. The split into slots is proved for p = 5 modulo 8 (`two_slots`), and is a hypothesis for more slots.
- The reductions of Theorems 2 and 3 run the adversary once by definition, and their arithmetic is not counted. In Corollary 4 they read short integer representatives through a given function. Lean shows that one exists, by choice. On the page the representatives are unique.
