# Shuffling lattice keys with one short broadcast: Lean proofs

These files prove the safety arguments of [the page of that name](../../../notes/delivery/broadcast-key-shift.md) along a single chain of hops. Its general histories, its reductions and its lower bound are proved on paper. All names are in the namespace `BroadcastKeyShift`.

## Rounding: `Reconciliation.lean`

The modulus is `D * P`. The page takes `D` $=\Delta$ and `P` $=2$.

- `far`, `near` and `top_xor` are the three parts of Lemma 4, and `follow` combines the first two.
- `noise` computes the gap between the mixer's value and the owner's, and `noise_bound` bounds it by Cauchy–Schwarz.
- `follow_row` is Theorem 2 for one header row: the owner recovers the mixer's top bit. It assumes the bound on the key's norm, what the hop relation checks (the equations, the bounds on the row and the noise, and a table that is right within $2B$ of a boundary), and the inequalities that define $B$.
- `narrow_fails` and `always_asking_fails` give wrong bits when the table is right only within $B$, and when the owner consults it far from a boundary.

## Binding: `KeyBinding.lean` and `FewBad.lean`

The modulus is `G * P`, with `G` $=2^{\gamma}$, and payloads are read modulo `P`. `NoShort` says that a matrix has no bad pair, in the sense of the proof of Theorem 1(b).

- `few_bad`: for $q=2^{\kappa}$, $\gamma\le\kappa$ and `2 * be < G`, at most a fraction $\delta_A$ (`deltaA`) of all matrices have a bad pair.
- `hop_opens`: a ternary shift keeps an opening, and the bound on its norm grows by one.
- `unique`: two openings of one entry, both of norm at most `be`, have the same `s` and the same payload. It assumes `NoShort` and `2 * be < G`. With `A = 0` one entry opens to two payloads (`bad_pair_fails`).
- `bind_chain` is Theorem 1 along one chain of at most `E` hops, starting from an issue of norm at most 2. The followed key opens the final entry, and any partial opening of norm at most `E + 2` has the followed `s` and the issued payload. It assumes `NoShort` on the opened rows and `2 * (E + 2) < G`.
- `hit` is the induction of Theorem 3 along one chain. It assumes that every entry after a hop has a birth name or comes by the hop from an entry before it, that no two inputs that occur in a hop, in its witness or in following, give the same name, that new names are never birth names, and that the birth name fixes the key. In `collision_fails` these hold for a name function that compresses, and one collision among the inputs gives a hit with another key.

## The six parameter sets: `Parameters.lean`

`sets` lists them as in [the output of the sizing script](../../../code/delivery/broadcast-key-shift/sizes.out), and `sets_ok` checks their inequalities by evaluation in the kernel. `sets_bind` gives $\delta_A\le 2^{-256}$ as a count of matrices, so the hypotheses of `bind_chain` on the matrix can be met (`sets_witness`). `sets_follow` is `follow_row` with the sets' bounds.

## Deleting by name: `NameLedger.lean`

`ledger` is the bookkeeping behind Proposition 9: each issue is spent at most once, an unspent issue has exactly one live entry, and a spent name is never live again. `step_inv` shows that each step keeps the invariant, and `spend_after_hop` is a run that spends an entry under its pool name. An issue is spent twice if a pause can end while its snapshot stays (`late_activation_fails`), or if names are forgotten an epoch early (`early_forgetting_fails`).

The model has ideal names, and no payloads, spend authority or chain reorganizations. A snapshot is any subset of the live list, which covers the page's rule for choosing it.
