# Lean for the quantum privacy reductions

These files prove single lemmas of [Quantum reductions for the privacy of a shielded ledger](../../../notes/quantum-proofs/quantum-ledger-privacy.md). The games, their hops and their running times are on paper.

## Hidden points (`Reprogram.lean`)

`reprogram_bound_run` is Lemma P1, for a fixed function $H$ and a fixed starting vector of norm at most 1. Let $G$ equal $H$ outside a random set that contains each point with probability at most $p$. If a run makes $Q$ queries in $d$ layers, then its mean probability of an output under $G$ is within $4dQp$ of its probability under $H$. `reprogram_bound_oracle` is the same bound for abstract operators, and `reprogram_bound_std` is the case of $d$ sequential queries to the standard oracle, with bound $4d^2p$. By `reprogram_tight`, one query in superposition reaches $4p(1-p)$ when one of $1/p$ points is marked, so the constant is sharp.

## Programming the oracle (`Reprogram.lean`, `SwapCells.lean`)

`swap_cells` is the comparison of the two worlds in hop (3) of Proposition V. The oracle is purified, with one cell for each input and a stock of spare cells that start uniform. A step is a *release*, followed by any unitary on the work register and the cells of the inputs. Only the swaps below touch a spare cell. A release has $r$ rounds, each a permutation of the work register that may read cells. It comes with a set of cells that it may still program. The set shrinks from round to round, and a round reads no cell that stays in it. In world 1 each round first swaps its cell for a spare one that no other round uses. After $n$ steps, the squared difference in output probabilities is at most twice the sum, over the steps and both worlds, of the squared norm outside the states in which the release's set is uniform. The bound on those norms, by $\delta_1$, is on paper. In `swap_seen` the attacker has read the cell beforehand, and the probabilities are 1 and 1/2. In `swap_salted` a release has two rounds under a uniform salt from a set $S$, the second at a point that names the first answer. If the attacker has read one cell, the squared difference is at most $4/\lvert S\rvert$.

The linear algebra under it is `swap_step` and `swap_all`. By the first, an isometry and a contraction that agree on the image of a projector $P$ move $\langle\psi|\chi\rangle$ by at most $`2\lVert(1-P)\psi\rVert\,\lVert(1-P)\chi\rVert`$. The second adds up the steps for two runs of isometries from a unit state in the image of a projector $R$. The steps at time $t$ agree on the image of $P_tR$, for a projector $P_t$ that commutes with $R$. The first run keeps the image of $R$, and the second never returns to it what has left it.

## Stray chains with pins (`StrayForm.lean`)

`stray_form_outcomes` is the case analysis of Lemma P2. A *form* is a transaction. The chain is truncated after the block of a form `x`. The pins bind (`P.Bind`), no note commitment repeats in earlier blocks, and two lists of clear hash calls contain no collision. The form `x` has a fault, or repeats something with a form `y` that is `x` itself, is a release, or shows no unexcused nullifier. Then one of the following holds.

- The event Seed occurs.
- `x` is False, or `x` has no fault and `y` is False.
- Condition (r5) holds at `x`.
- `x` shows an unexcused nullifier, and every such nullifier has a `Hit`: (r5) or (r6) if the note has a planted value, and otherwise a charge with Ref or a forgery.

`r5_breaks` and `hit_breaks` say what any witness then gives. Under (r5), one of its hash calls outputs a planted value. Under a `Hit`, if the pins bind, either that happens, or two listed calls collide, or a signature verifies under the key of the note's account on a transaction id of none of its plans.

## Stray chains on unchanged notes (`StrayChain.lean`)

`twoSuffice` is the last step of Theorem B2(c). It has the same hypothesis on `x` and `y`, and the chain is again truncated after the block of `x`. It assumes that a note commitment of earlier blocks occurs in one era only, that there is no collision, and that no call outputs a planted value. It takes a witness for `x`, and one for `y` if `x` has no fault, except where these are releases. Then `x` shows an unexcused nullifier, and every such nullifier gives a forgery. The witness for `y` serves to exclude a repeat without a fault (`Halt.fresh`).

## Hypotheses and examples

The theorems on stray chains take the last game's state as data, with its planted values listed. They assume that this state is formed as the page describes, with no two of its notes sharing a commitment and no two of its plans sharing an $a$, and that a release has passed the wallet's tests. They also assume a valid chain whose transparent pool meets (Tr) of [the flat ledger](../../../notes/systems/flat-ledger-theorems.md), whose ports pass Tie and whose approvals pass their tests, and with pins that the named openings are in range (`View.Clean`). They involve no probabilities, and no halt at a meet or a collision.

The examples are chains of two or three transactions, with hash values as terms and short names as numbers. `bind_fail_share` in [the ledger's Lean](../quantum-ledger-reductions/ledger/QuantumLedger/LedgerStatements.lean) states that pins of real width bind, except on a fraction $2^{-63}$ of the matrices.

| Example | Chain |
| --- | --- |
| `toyStray` (`StrayFormExample.lean`) | A spend that is a fault in one game and the release of an open plan in another. |
| `out_r5`, `out_r6`, `out_dummy`, `out_seed` (`StrayOutcomes.lean`) | The same valid spend in five games, with the outcome (r5) on a note, (r6), (r5) on a dummy, and Seed by a plan or by a commitment. |
| `out_forge`, `out_ref` | That spend under no plan: a forgery, or with an invalid signature a form that is not False and that a charge refutes. |
| `out_departs` | A fee one above the cap, an anchor one past the last, other change and other nullifiers. Each departs from its plan and is False. |
| `out_repeat`, `out_other` | A form with no fault that repeats a commitment. In the second it is valid, and the earlier form is False. |
| `closed_release` | A mined release of a closed plan, which is a fault if it was not released. |
| `toyFlat`, `toyRelease` (`StrayChainExample.lean`) | The hypotheses of `twoSuffice` with a fault, and those on the chain and the game with a release. |

The theorems `clauses`, one in each of the last two files, exhibit further clauses of a fault or a repeat as predicates.
