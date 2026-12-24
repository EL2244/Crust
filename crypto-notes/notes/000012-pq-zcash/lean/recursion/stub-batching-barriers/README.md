# Lean for the lower bounds on stubs

These files check some steps of [the lower bounds on the stub that each prover leaves in a batch](../../../notes/recursion/stub-batching-barriers.md): the guessing argument of Theorem 4, and the algebra of the ticket in Section G.

## Leaving digests unhashed

`DigestGuessing.lean` (namespace `UnhashedDigestGuess`) proves the reduction of Theorem 4 for the soundness game. The oracle is a uniform function between finite sets, and an attacker is a deterministic classical decision tree. Running time is not modeled, so the theorems speak of one attacker at a time and name the attacker that the reduction builds from it.

- `guess_ineq` is the averaging inequality, for any distribution of outputs that depends on the oracle.
- `digest_guess_query` applies it to an attacker whose queries are rewritten with a uniform guess, and shows that the number of queries does not grow.
- `digest_guess_chained` takes a chained proof system and leaves some digests, of total length $\sigma$ bits, out of its points. An attacker on the new system, with a uniform guess at those digests inserted into its queries, wins against the old one at least $2^{-\sigma}$ times as often.
- `factor_nearly_attained` is a one-round system with digests and challenges in one set $D$. Any $Q$ queries win with probability at most $(Q+1)/|D|$, and one query wins when the digest is left out.
- `short_digest_loses` and `search_wins` treat a digest that is the hash of a longer first move. In the first, an attacker that hashes once always wins when the digest is left out, so the theorem gives it a chance of at least $2^{-\sigma}$ when the digest is hashed. In the second, some digest has a preimage for every challenge, as one expects of a hash that compresses enough. Then a tree with one query that searches for the preimage always wins, so no bound below 1 holds for all trees.

## The ticket's gate test

`GateTest.lean` (namespace `TicketGateCheck`) shows that one integer sum checks all the AND gates of a row. It covers Lemma 9(a) and the last step of Theorem 6, with all cells doubled so that they are integers.

- `table_iff` is the identity for one masked truth table. `rowSum_eq` shows that the sum over a row counts the gates that fail, and `ct_diag` is the same for the constant term in the ring, which is Lemma 9(a). `ring_exists` shows that $\mathbb{Z}[X]/(X^D+1)$ meets the hypotheses on the ring.
- `one_sum_iff` shows that the tested sum vanishes exactly when every gate of the row holds, and `ring_row_iff` shows it in the ring. Both assume that the mask's constant term has the value and sign that registration certifies. `opposite_sign_iff` shows why: with the other sign, the test passes exactly when every gate fails.
- `check_gate_iff` takes the chain of tests on unmasked values, and shows that the check gate holds exactly when the flag is set or all tests vanish.

## The rejection step, and a determinant

In `RejectionAndDeterminant.lean` (namespace `TicketKeepRank`), `keep_law`, `keep_le_one` and `keep_even` are the three facts about the rejection step in Theorem 7(a), which is the bimodal step of [Ducas, Durmus, Lepoint and Lyubashevsky](https://eprint.iacr.org/2013/383). They are identities and a bound for the weights at each point. The lemmas on Gaussians over lattices are not formalized.

The file also holds `minor_det_bound`, the determinant step of the rank lemma in [the lattice building blocks](../../../notes/delivery/lattice-building-blocks.md).
