# Ledger-registered claims: Lean proofs

This folder proves the two halves of Theorems 1(a), 1(b) and 3 in [Ledger-registered claims](../../../notes/recursion/ledger-registered-claims.md): the extraction of a witness for every accepted proof from the oracle's database, and the deterministic steps from those witnesses to a derivation and to safety against a second spend. Handing the witnesses from the first half to the second is argued on paper, and no running time is modeled.

## The compressed oracle

These results are in the namespace `HashProofs.CompressedOracleModel`. The oracle is [Zhandry](https://eprint.iacr.org/2018/276)'s, and the bound follows Lemma 5.7 of [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834). Scalars are real, and a complex Hilbert space is a real one with the same norm.

[CompressedOracleInstability.lean](RegisteredClaims/CompressedOracleInstability.lean) has Lemma 4, `instability_bound`. Take a property of databases that the empty database lacks. Suppose that adding one uniform record to a database of fewer than $Q$ records changes the property with probability at most $I$. Then after $Q$ quantum queries, the measured database has the property with probability at most $8Q^2I$. The bounds for a single query are `step_in` and `step_out`. The theorem also lets some of the $Q$ steps sample a record privately, without a query. Lemma 1(a) of [the page on soundness through recursion](../../../notes/recursion/soundness-through-recursion.md) uses that form.

[CompressedRunEquivalence.lean](RegisteredClaims/CompressedRunEquivalence.lean) shows that the compressed oracle is faithful. For a program that makes only queries, every measurement on the adversary's registers has the same probability as it has against a uniformly random function (`view_eq`). `instability_bound_prog` states Lemma 4 for the same programs, and `instability_bound_complex` for complex spaces.

[RecordedQueries.lean](RegisteredClaims/RecordedQueries.lean) adds a final measurement. An `Alg` is a program with outcomes, `real` is the law of the outcome against a random function, and `joint` is the law of the outcome and the database, whose marginal is `real`.

- `Alg.recorded` is Lemma 5, for outcomes that name at most $k$ queries with their answers and occur only against functions that give those answers. `Alg.joint_bound` joins it with Lemma 4.
- `ask_reads` shows that one classical query is such an algorithm, and that each answer has probability $1/N$.
- `Tree.bound` is the sum over classical queries. The algorithm is a tree of queries, so a randomized one is covered by averaging over its coins.

## Reading witnesses

[OneNewRecord.lean](RegisteredClaims/OneNewRecord.lean) has Lemma 3, `Format.flip`. A `Format` gives each point a type and at most three pointers, none of its own type. The bad challenges at a point may depend on the point and on the set of records that a walk along pointers meets.

[Extraction.lean](RegisteredClaims/Extraction.lean) has Sections A and D. An `IOP` is a family of oracle proofs that meets Definition 1, with a verifier that reads symbols adaptively. `Verifies` says that a set of queries and answers holds an accepting verification of the compiled proof, and `extract` reads the transcript from a database and applies $E$. By `IOP.format` and `bad_walk`, the points of Section A are a format whose bad databases are the set $\mathcal{P}$.

- `IOP.reading` is Lemma 2.
- `IOP.extraction_classical` and `IOP.extraction_quantum` are the oracle's part of Theorem 1(a) and (b). One algorithm stands for the adversary and validation together.
- `IOP.soundness_quantum` gives the quantum bound for accepting a false statement, stated against a random function with no database.
- `toy` is a proof of one round with error one over the number of challenges. Its honest proof verifies against every function (`toy_complete`), and two queries prove a false statement if the challenge is the lucky one (`toy_lucky`). By `bounds_P1`, the bounds are below 1 at $2^{127}$ classical and $2^{62}$ quantum queries in profile P1.

[Instances.lean](RegisteredClaims/Instances.lean) meets the hypotheses of Lemmas 4 and 3. In `phase_real` and `phase_complex`, one query records a chosen answer with probability at least $(4/N)(1-1/N)^2$, where the bound is $8/N$. In `toyFormat_flips`, one new record moves a database of `toy` into $\mathcal{P}$, and `toyFormat_bound` applies Lemma 3 there. `toy_classical` applies `IOP.extraction_classical` to `toy` at $2^{127}$ queries in profile P1 and $2^{191}$ in P2. There, extraction fails with probability at most $7/8$, and with positive probability for the cheater of `toy_lucky`, whereas the quantum bound exceeds 1.

## Paths in the ledger tree

These results are in the namespace `HashProofs.LedgerPaths`, in [LedgerPaths.lean](RegisteredClaims/LedgerPaths.lean). The trees are those of Section B: ternary, with a tag for each level and for each call in a leaf's chain, and with the entries' trees attached under the slots of the ledger tree. A collision is between two lists, the inputs of $h$ on the path and those in the tree.

- `Ledger.paths` is Lemma 6. An anchor is the root of any tree over entries' roots and empty roots.
- `Ledger.derivation` is the deterministic part of Theorem 1. Its hypotheses are the entries' witnesses, and that the receipts of their children pass Check at anchors over strictly earlier entries and meet no collision, so no probability appears. Then every receipt that passes Check names a derived claim of an entry under its anchor, or meets a collision. A claim is identified with the words of its leaf, and the predicate takes the entry in place of its context. A release enters through its children, which are openings.
- `Ledger.check_complete` says that every non-empty slot under an anchor has a receipt.
- `twoEntries_der` states these hypotheses for two entries at the page's sizes, with leaves of 7 calls and a path of 21 levels, and proves them for a hash on formal terms. `byte_tree` takes a hash on bytes, which has collisions, and shows a path that meets none and a forged path that meets one.
- `self_citing` and `der_needs` show claims with no derivation: one that cites itself, one whose child is no earlier, and one that is in no slot.

## Covers and the window

These results are in the namespace `HashProofs.NullifierCovers`, in [NullifierCovers.lean](RegisteredClaims/NullifierCovers.lean). Epochs are lists of bits, and $F$ is any function.

- `val_Cov`, `val_Res`, `Res_Cov` and `mem_Cov` are Lemma 8(i) to (iv).
- `absent` turns an absence witness into absence or a collision. It assumes that the epoch tree's leaves are gaps of the published set.
- `derived_true` says that every derived claim is true, by the step `extension_true`. Its predicate is the $\Phi$ of Section G, with the added condition that no absence path meets a collision, and the published sets are fixed. Like `double_spend`, it makes the assumption of `absent` for every epoch tree. `byte_claim` shows a claim that meets the predicate and one that does not.
- `double_spend` is the deterministic part of Theorem 3. Take two releases of one occurrence, each accepted in an epoch that the window rule allows, the first no earlier than the creation epoch. Suppose that the second has no child and a cutoff no later than the creation epoch, or has a derived child that is the occurrence's cover up to the second's own cutoff, starting no later than the creation epoch. Then it repeats a value that the first published inside the window. Its window argument is `second_release`, and `late_start` shows why a child must start no later than the note.
