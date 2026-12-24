# Lean for quantum soundness against depth-bounded attackers

This folder proves Theorems 1 and 2 of [the bounds against depth-bounded attackers](../../../notes/quantum-proofs/depth-bounded-quantum-soundness.md), with their constants, from Lemmas 1 to 10. The statements are collected in `DepthStatements.lean`. The definitions under them are in `DepthBound/Game.lean` and `DepthBound/SaltedGame.lean`. The model is the quantum random oracle model, and only Mathlib is imported.

## The model

**The argument.** A `Format` is the tree of positions, with its classes, chain and challenge positions, and a way to read each input of the hash as a position, slots and a symbol. The values of the hash lie in one finite abelian group $Y$, in which each digest has density at most $p$. So all positions have one output length, except in `short_outputs` and `sound_short`, where each position returns a part of the value. The oracle proof has $R+1$ rounds. Rounds, stages and batches are numbered from 0. The verifier is a predicate on transcripts. A record is accepting if this predicate holds whatever symbols lie outside the opened positions.

**The attacker.** Its registers are finite: a memory, which holds the log, and $n$ pairs of query and answer registers. A stage is any contraction, which covers isometries and giving up. The memory holds the width of each batch, and later stages leave it alone. A batch adds $H(x_i)$ to the $i$-th answer register, for each $i$ below its width. `Queries` and `Depth` bound the sum of the widths and the number of nonempty batches on every log. Values of the memory that no run reaches can be left out, since a stage need only be a contraction. `Logged` says that the pairs in the final log are pairs of $H$ with certainty.

**The extractor.** `compressed` is the probability of an event when $H$ is held in uniform superposition, $S$ is applied to every register, and the attacker's registers and the database are measured. `Iop.extract` runs the oracle proof's extractor on what the walk reads. Running times are not modeled, so the theorems give knowledge only for an oracle proof whose extractor is efficient. The event of Theorem 1 covers every accepting record that can be made from logged pairs.

**Salts.** A `Ledger` reads salts and records from the memory, with the stage at which each was written. The game's draw is part of a stage. It enters as the condition that, whatever the state before the stage, no value has more than a fraction $2^{-\kappa}$ of the weight with which a salt is drawn. On states that no run reaches the stage may be 0. Theorem 2 needs $D\ge 1$ and no padding of the last stages.

## The theorems

| Name | Statement |
| --- | --- |
| `theorem_1a`, `theorem_1b` | Theorem 1 |
| `theorem_2` | Theorem 2 |
| `short_outputs` | Both theorems for output lengths $w_a$ that depend on the position. The extractor simulates values of the greatest length and cuts them |
| `checked` | Theorem 1 for any log of $q$ pairs that a verifier checks at the end, with $T+q$ queries and depth $D+1$ |
| `sound`, `sound_short` | For a uniform $H$, the same bounds hold for the probability that the attacker outputs an accepted proof of a false statement, with one output length or several |
| `sound_salted` | The bound of Theorem 2 holds for the probability that a false statement is accepted under a live salt |
| `view`, `few_entries` | The simulation does not change the distribution of the attacker's registers, and the database has at most $T$ entries |
| `row_depth`, `row_any`, `row_salted` | For $T=2^{128}$, the bounds in the second, first and fourth rows of the table in Section I are at most 0.991, 0.774 and 0.6. For smaller $T$ the first is at most $0.991\,T/2^{128}$ |
| `rows_reach` | At P1 the bound of Theorem 1(b) passes 1 between $75\cdot 10^{17}\ge 2^{62.7}$ and $76\cdot 10^{17}$ queries. The bounds of the first two rows lie between 1/2 and 1 at $2^{128}$ and are above 1 at $2^{129}$. The three bounds are at most $2^{-20}$ at $2^{52}$, $2^{118}$ and $2^{108}$ |
| `row_p1` | At P1, the bound of Theorem 1(a) is at most $25DT2^{-128}$ for $T\le 2^{102}$ |

## Instances

| Name | Statement |
| --- | --- |
| `merkle_trees` | Binary Merkle trees of bit strings, one for each round, form a format with $p=2^{-\sigma}$, also with the inputs of Section A.2 |
| `honest` | With the inputs of Section A.2, on any tree, the honest proof is accepted under any opening that holds what the verifier reads |
| `short_bits`, `short_errors` | Keeping the first $w_a\ge\sigma$ bits fits `short_outputs` and gives uniform outputs. With no challenge cut, its round errors are the usual ones |
| `many_rounds` | A proof with a lucky class of density $\varepsilon$ in every round has round errors $\varepsilon$ |
| `spot_check`, `spot_sound`, `spot_honest` | The first challenge names 193 leaves of a tree with 352-bit digests, and the witness is a word of which more than half passes. The round error is $2^{-193}$ (`pd_errors`). At depth $2^{62}$ and for $T\le 2^{128}$, extraction fails with probability at most $0.991\,T/2^{128}$. So does soundness when nodes off the chain return only the digest, with the verifier's queries counted. A word that passes everywhere is accepted |
| `complete_iff` | A complete walk is unambiguous and assigns every chain position below its start |
| `batch_superposed`, `logged_superposed`, `deutsch_wins` | A batch acts on any superposition of tuples of inputs, also beside a logged query, and Deutsch's algorithm succeeds with one query |
| `width_adaptive`, `batch_width` | The width of a batch may depend on earlier answers, and registers beyond it are left alone |
| `empty_free` | Empty batches cost nothing: one batch at any of $S$ times, in superposition, has depth 1 |
| `salt_used`, `salt_between` | A salt may be drawn between two batches of any run, and the later queries may depend on it |
| `no_query` | Without queries the state does not depend on $H$ |

The other statements use a toy proof of two symbols. The second is a witness for the first, or it lies in the class of the challenge.

| Name | Statement |
| --- | --- |
| `two_errors`, `two_budget`, `two_budget_tight` | The round error is the density of a class. The prover makes four queries at depth 2, and exceeds smaller budgets |
| `two_honest` | With a witness the proof is accepted |
| `two_lucky` | Without one, a single try is accepted with probability exactly $\varepsilon$ |
| `two_reads` | The extractor outputs the committed symbol, except with probability at most $\delta$, the bound of Theorem 1(b) for four queries and a round error of one over the number of hash values. If that symbol is no witness, the event of Theorem 1 has probability at least $\varepsilon-\delta$, for true and false statements |
| `partial_opening` | A record may leave a position closed |
| `digests_needed`, `flat_needed`, `oracle_needed` | Without the check of the digests, with one digest for all values, or without the check of the pairs against $H$, any statement is accepted |
| `tags_needed`, `tags_read` | Without the check of the tags, any statement is accepted if leaves return shorter values than the root. With one length, a prover can hide its witness from the extractor |
| `salted_budget`, `salted_reads`, `salted_late` | A run draws a uniform salt and appends a record two stages later. The statements of `two_reads` hold in a window of 2, and the record does not count in a window of 1 |
| `attach_any` | A record may attach at any salt position, and is under every field up to that one |
| `salt_guessed` | A salt may be drawn after the queries. A record made under a guess counts only if the guess is right |
| `incomplete_fails` | An incomplete walk is a failure |
| `salted_century` | Over $44.3\cdot 10^6$ salt positions, at the parameters of `row_salted`, extraction fails with probability at most 0.6 |

## The lemmas

| Lemma | Names | File in `DepthBound/` |
| --- | --- | --- |
| 1 | `of_soundness`, `of_knowledge`, `of_relaxed` | `Notions.lean` |
| 2 | `good_qmat` | `Cell.lean` |
| 3 | `slot_cells` (in the form that Lemma 4 uses), `slot_one`, `slot_none` | `Cell.lean` |
| 4 | `walk_omega_cl`, `walk_omega_complete`, `walk_omega_leave`, `walk_omega_inside`, `walk_across` | `Across.lean` |
| 5, 6 | `grow_cl`, `grow_g`, `grow_bad`, `grow_fail` | `Walk.lean` |
| 7 | `fail_bad`, `fail_bad_short` | `Reach.lean`, `Short.lean` |
| 8 | `logged_in` | `Amp.lean` |
| 9 | `accumulation`, and `faccumulate` for a run | `Accumulate.lean`, `Flow.lean` |
| 10 | `rounds_flow` | `Sums.lean` |

Lemma 2 is proved for a query that multiplies each value by any number of modulus at most 1 and is 0 on $\perp$. This agrees with the note's $U$ on the states of a run, and lets a verifier's check count as a batch. Its last claim takes the form that the amplitude between two disjoint sets of density $q$ is at most $3q$. `Fourier.lean` brings a batch to this form. Section F, Proposition 4 and Section H are argued on paper. The cheaters above are classical, so it is Proposition 4 that shows the factor $D$ to be needed.
