# Quantum rewinding for Kilian's protocol and interactive BCS: Lean proofs

These files prove Theorem 1 of [the page on quantum rewinding](../../../notes/quantum-proofs/quantum-kilian-rewinding.md), which turns a quantum prover for a Merkle-tree argument into a prover for the underlying interactive oracle proof (IOP), together with its lemmas and its corollaries on soundness and straight-line knowledge. The statements are in `CompiledStatements.lean`, `MerkleStatements.lean` and `DifferingStatements.lean`, and `AxiomCheck.lean` prints their axioms. The operator library is imported from [logged-pcd-quantum-bound](../logged-pcd-quantum-bound/).

## The model

**Programs.** Spaces are finite-dimensional and the initial state is pure. A program is a finite family of histories, each with an outcome and a Kraus operator. Missing weight is a stop, after which the prover counts as rejected.

**The argument.** `IOP` is a public-coin IOP whose verifier is a decision tree chosen by the instance and the challenges. `IOP.Sound` and `IOP.Knows` are its soundness and straight-line knowledge errors against provers whose strings depend only on earlier challenges. `IOP.compile` is the argument with binary Merkle trees under a hash from pairs of digests to digests, and with a last message that lists t positions and openings for each string. A leaf is a pair of digests, which a fixed map reads as a symbol. Theorem 1 is proved for the more general `Arg`, in which openings are chains of any form and the verifier may also read the messages.

**Collapsing.** A `Game` assigns to each first-stage history a digest, a projective measurement and a second-stage effect. It is valid if the measurement yields a preimage of the digest with certainty. A game that stops idles as on the page, which takes one evaluation of the hash outside the counted runs.

**Runs.** `Runs`, `PRuns` and `GRuns` (in `CountedRuns.lean`) say that an operator, a program or a game, as a function of the hash and the prover, is one circuit with at most n runs in every execution. A run applies the prover's unitary for the first message, for one round, or for all remaining rounds together with one verification, possibly inverted or controlled (`Arg.Part`). The circuits reach the prover and the hash in no other way. Operators that depend on neither are free and may act on any register, and their cost in gates or memory accesses is argued on the page.

## What is proved

| On the page | In Lean | Content |
| --- | --- | --- |
| Lemma 1 | `ridgeIdentity` | Both bounds on the soft projector, which is called `ridge` |
| Lemma 2(a) | `test_bounds_form` | Test is an effect between the soft projector and 1.03 times it, on vectors with clean ancillas, and some parameters give at most 1 + 3/√τ calls |
| Lemma 2(b) | `dephase_bounds_form` | The returning histories of Dephase apply functions of the effect. On eigenvalues in [1/4, 3/4], their total weight lies between 1 − (3/4)^C and 1, and their weighted squared error is at most (π/2n)² |
| Lemma 3 | `fill_games_bound` | For a fixed hash: the games are valid, the bound holds for every set of outcomes, invariant subspaces are preserved, and the entries are opened values. `FillIn.fill_lemma_signed` gives the loss as ζ plus 0.461 times the sum of the games' signed differences |
| Lemma 3, calls | `fill_call_count`, `game_test_calls` | The arithmetic of the counts (160 + 132ν)J²N/ζ and 1 + 63(ν + 3/2)JN/ζ. For H = 0 they are tied to the programs in `main_form` |
| Theorem 1 | `main_form` | The inequality, for a key with any finite distribution and a state that does not depend on it, where a real number `Clp` ≥ 0 bounds each game's signed difference averaged over the key. P′, which is also the collision finder, makes at most 1 + 320J²rL/ζ runs, and each game at most 420J²rL/ζ |
| Theorem 1, the IOP prover | `prover_challenge_legal` | Each challenge is uniform, given all earlier outcomes and that round's table |
| Section 2, the argument | `merkle_instance` | Every IOP, hash and quantum prover meet the hypotheses of `main_form`, with k = ⌈log₂ N⌉ + 1 links for strings of length at most N |
| Corollary 1 | `merkle_soundness` | The argument accepts a false instance with probability at most ε + ζ + Jrk·Clp/2 + Col |
| Corollary 2(a) | `merkle_knowledge` | With at least the probability that the prover is accepted with the bit β, less ε + ζ + Jrk·Clp/2 + Col for knowledge error ε, P′ ends with an accepted transcript that has the bit β, and the IOP's extractor finds a witness in its strings. Here β is any bit of the transcript, which the verifier of `Arg.only β` also demands |
| Lemma 4 | `opening_weight_core`, `keyed_symbols_core` | For any circuit with the properties `Circ.Hyp` and at least one step, the search game is valid, and w is at most ζ plus 8 times its signed difference, also on average over a key |

Lemma 4 is proved for an abstract circuit. The relations among its steps, the projectors Π_p, Mk and Z_p, and the openings are the hypotheses `Circ.Hyp`, which the page derives for P′. The game's count of runs also rests on the page. Valid openings are an abstract family of projectors, `Sym`, so the game needs only a trivial digest, and the page identifies it with the game of collapse position binding. The search reflects about Z_p and Mk restricted to the measured root and box.

## Evidence that the statements are not empty

- `merkle_completeness`: the prover that commits to an IOP prover's strings and opens them is accepted at least as often as that prover, at any size and under any hash, if the map from leaves to symbols is onto.
- `merkle_honest`: for that prover and any hash, however many collisions it has, every game has difference 0, the collision finder fails, and P′ loses at most ζ.
- `main_form_instance` and `fill_instance` (in `SpotCheckInstance.lean`): a toy IOP with a string of four bits, compiled under xor with the honest prover, meets the hypotheses of `main_form` with ζ = 1/4 and `Clp` = 0, and its Fill meets those of `fill_games_bound`, also with `Clp` = 0.
- `merkle_broken`: under a constant hash, an IOP of soundness error 1/2 compiles to an argument that always accepts a false instance, so the two terms for the hash cannot both be dropped.
- `collapsing_pinned`: a known collision wins a valid game with advantage 1/2, and an injective hash gives every valid game advantage 0.
- `counted_programs`: the counted programs are those of the inequality, the prover's unitaries exist, and a program with no run depends neither on the prover nor on the hash.
- `runs_bind`: if the unitaries for two pairs of a hash and a prover differ by at most ε in norm, a program or a game with n runs tells them apart by at most 2nε.
- `opening_weight_instance` and `toy_advantage_positive`: a circuit of dimension 3 meets `Circ.Hyp` with w = 1, and its game has advantage at least 1/16.

## Differences from the page

- Rounds are numbered from 0, and positions are called places. One J serves all rounds.
- The number of turns in Dephase, n₀ on the page, is C. The bound of Lemma 3 holds for every C with (3/4)^C ≤ ζ/(9J). The page takes the least such C, and the counts here are stated for some such C, which their proofs take to be ⌊9J/(2ζ)⌋. In both, ζ is the error of one Fill, which is ζ/r in `main_form`.
- Each round of P′ counts as one run, where the page counts the pass through all rounds as one. The totals obey the same bounds.
- The second stage of a game outputs 1 when Test accepts, and on the page when it rejects. This changes only the sign of the difference.
