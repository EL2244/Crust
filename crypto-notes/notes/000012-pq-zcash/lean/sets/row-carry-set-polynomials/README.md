# Lean proofs for row carry

These files check the algebra of [row carry](../../../notes/sets/row-carry-set-polynomials.md), which carries set polynomials $`f_S=\prod_{e\in S}(X-e)`$ in the leaves of a hash-based accumulator. Theorems 1 and 2 of that page, and everything about digests, are proved on paper only.

## From agreement to multisets

These results are in [RowCarryAgreement.lean](RowCarry/RowCarryAgreement.lean).

- `RowCarry.mca_lift` shows that if a folded word agrees with a codeword on a large set, then every row does on the same set. It takes mutual correlated agreement as a hypothesis, the predicate `RowCarry.Good`, which honest words meet (`RowCarry.good_honest`). `RowCarry.mca_bad_count` bounds the challenges that violate it for one pair of rows, but only within a third of the minimum distance; for its larger radius the page cites a published bound.
- `RowCarry.phi_identity` (Lemma 4), `RowCarry.prod_identity` and `RowCarry.agreement_union` turn a relation that holds at enough points into a polynomial identity. `RowCarry.union_tight` shows that a union of rows of length $k$ needs all $2k-1$ points. For an insertion of $E$, $k+|E|$ points suffice (`RowCarry.insertAll_identity`), and are needed if $E$ has no repeats (`RowCarry.insert_tight`). On that many points it fails if $|E|\ge k$ and the input is nonzero (`RowCarry.insert_overflow`).
- `RowCarry.pin_count_psi` counts the bad pin points of Theorem 1(a), for a list of given size: those that fail to separate two members, and those at which a member's false relation vanishes.
- `RowCarry.Dag.sound` and `RowCarry.Dag.set_row_conclusions` (Lemma 6) give every SET row its multiset, in a typed graph of any depth and sharing. They assume that each step's relation holds on more than $2k$ points at which the input words agree with their rows, and for an insertion of $E$ on at least $k+|E|$, which covers the page's $|E|\le k$ and the prototype's bound on the degree. `RowCarry.Dag.checked_of_step` derives that agreement from `Good`, given that the graph's rows are the only decoding of the words that folds to the tested row, which is what binding gives on the page. A partition, of one row or of a product $LR$, takes the sides of its roots as a hypothesis, which `Part.part_sides_AS` supplies for two hints. The outputs of a Split are the prover's choice, so their multisets are defined as their roots. The rule `subset` is the page's Split of a product $LR$, and Certify is not modeled. `RowCarry.dag_example` is an honest graph with a union, a difference and an insertion, on any multisets of total size below $k$.

## Partitions

These results are in [CharTwoPartition.lean](RowCarry/CharTwoPartition.lean), for any finite field of characteristic 2.

- `Part.AS_iff_trace` and `Part.bit_is_trace` are Lemma 7.
- `Part.AS_iff_tr` is the two-hint certificate (Lemma 8), with degree bounds in `Part.AS_complete`. `Part.nf_iff_tr` is the one-hint certificate (Lemma 9), with degree bounds in `Part.nf_degree_half` and `Part.nf_half_rows`.
- `Part.part_sound_AS` shows that a two-hint partition of a nonzero input is exact. `Part.part_sound_nf` shows the same with one hint, if the input also has no repeated root. `Part.zero_break` and `Part.duplicate_break_inst` show that the one-hint form needs both conditions, and `Part.part_complete` that honest hints exist.
- `Part.consumer_absent` is the half of Corollary 1 that proves absence: if a range has no repeats, an element that matches a bucket's filter and is not a root of the bucket is not in the range. It rests on `Part.bucket_invariant`, and takes the identities between rows as exact. `Part.bucket_honest` shows that side 1 of an honest two-hint partition of a Base row is a bucket.
