# Lean for the clock test

These files prove the advantages in Theorem 1 of [the clock test](../../../notes/quantum-proofs/clock-test.md). The statements are in `ClockStatements.lean`, in the namespace `RealClock`.

## The model

`Attacker` (in `OracleModel.lean`) is the attacker of Section A. Each point has a cell that starts in the uniform state, every step is controlled on the cells, and a step at a query time keeps its input register and depends only on the cell that it names. Amplitudes lie in any real inner-product space. Complex amplitudes are the case of ℂ with the inner product Re⟨·|·⟩, in which unitaries are isometries. `Scheme` holds the hash, the valid answers and the predicate Win, each for a setup value with any finite distribution and with one attacker for each value, and `HypE` is hypothesis (E).

`clockTest` (in `SignedWalk.lean`) is the test of length L: the walk on the projectors A and B of Section C, written in the frame of time $T_0$, where the flag at time $T$ is the winning predicate and $T-T_0$ stands for the length of the tail. The advantage is the probability of accepting when the message is left alone, minus that when it is measured. The times of the reductions are counted on the page.

## What is proved

| On the page | In Lean | Content |
|-|-|-|
| Theorem 1(a), (b) | `clock_test`, `long_clock` | The advantage of the clock test, with the page's $Q$, $\kappa$ and $\Phi_0$, for $T\ge 4000$. Part (b) includes the bound $L\le 2.3\,\bar{T}\sqrt{Q/b}$. |
| Theorem 1(c) | `one_rewind` | The advantage of one rewind, from `message_measure_bound` in [the single-challenge folder](../../short-proofs/single-challenge-proofs). It measures $P$ after every step that it undoes. |
| The collapsing game | `submitted_preimages`, `tests_are_effects` | The submitted register is supported on preimages of the digest, and both tests accept a vector $u$ with a weight between 0 and $\Vert u\Vert^2$. |
| Lemma 1 | `ClockFunnel.pot_range`, `pot_top`, `pot_pullback` | The potential, written as the supremum of $2\mathrm{Re}\langle\psi\vert u\rangle-\langle\psi\vert Z\vert\psi\rangle$, on and off the range of the operator, and part (b). |
| Lemma 2 | `walk_spec`, `clock_walk` | The walk accepts with the weight $a_L(\lambda)$ on each eigenvector of the clock operator. |
| Lemma 3 | `Short.first`, `Short.tail_form`, `Short.second` | The three bounds for $\lambda\le 0.999$, with $1/\lambda+1000$ in place of $1/(\lambda(1-\lambda))$. |
| Lemma 4 | `ClockFunnel.query_step`, `spread_le` | The bound for one query, with the factor $\min(1,\sqrt{4I-3I^2})$, which is at most $2\sqrt{I}$. Theorem 1 uses the real form, `Block.step`. |
| Lemmas 5 and 6(c) | `Adv.clock_potential_bound`, `marked_form_bound` | The clock bound and the energy of a measured state, for abstract projectors with the relations `Adv`, any set of marks that covers the queries, and an output that names $r$ points. `Scheme.adv` shows that every attacker meets the relations with $r=1$. |

`constant_hash_loses` is an instance. Under a constant hash, an attacker that reads the challenge into its message always wins, though each message survives only one challenge in 2,000, and the clock test has advantage at least 1/2. In `rewind_after_grinding`, one answer in $2^{12}$ is valid and each message survives one valid answer in 20. The same attacker wins with probability $b=2^{-12}$ and one rewind has advantage at least $b^2/10$, while the bound without the factor $2^{-g}$ would be negative. The toy instances in `ClockInstances.lean` meet the hypotheses of `query_step` with a phase query at $I=1/10$ (`query_instance`) and those of `clock_walk` at $T=4000$ (`clock_instance`).

The counterpart is `one_message`. For every hash, if an attacker never wins at one point with two messages, then both tests have advantage 0 against it, so it wins with probability at most $4(q+1)^2\,2^{-g}\epsilon$. When the hash is the identity, the result applies to every attacker, and it bounds plain Fiat–Shamir with one challenge.
