# Lean for the lattice set digests

These files check deterministic steps in [Lattice set digests that strangers can merge by addition](../../../notes/sets/blind-set-digests.md). They contain no games or probabilities, and take the extracted lists as given. Each file's namespace lies under `BlindSetDigests`.

## Certified edges (Section A, Lemma 1 and Theorem 1)

`CertifiedDerivations.lean`, in the namespace `EdgeCertification`, models the history of a digest as a derivation built from lists, unions, quotients, equalities, full openings and partitions. The verifier sees only sums, sizes, bits and lists. The function `diffs` collects the differences that the equalities, openings and partitions compare.

- `sound_or_collision` holds for any additive digest map. An accepted certified edge is the digest of the multiset that its history defines, with every removal contained and the size within the capacity, or else one of those differences is a collision: nonzero, with digest zero and equal positive and negative masses of at most $n$. `cert_sound` is the same statement with the absence of collisions as a hypothesis, `NoBreak`.
- `table_sound` is the deterministic part of Theorem 1, for the table digest with a matrix over $`\mathbb{Z}_q`$ and $`n<q`$. In place of a collision it gives a difference whose tables vanish, which is the event of Lemma 2, or tables that are nonzero modulo $q$, lie in the kernel and have squared norm at most $2wn^2$.
- `inv`, `chain` and `balanced` are the three parts of Lemma 1.
- `acc_of_good` and `noBreak_of_good` show that a true history is accepted and meets `NoBreak`, for every digest map, if it stays within the capacity and has certified inputs where the rules ask for them. `roundTrip_meets` is such a history that uses all six rules, on any two multisets that fit the capacity together and any part of their sum.
- Three counterexamples show what is needed: a digest that binds (`bind_needed`), certified inputs to a union (`union_needs_cert`) and the comparison of sizes (`eq_needs_size`).

Point openings and the tree of the indexed digest are not modeled.

## Reduced words (Lemma 5)

`TopWindowReduction.lean`, in the namespace `TopWindowReduced`, proves the lemma for the table digest, with words as natural numbers. As in the lemma, the top $s$ bits of each word that a window reads are themselves a window. The slots have nonnegative multiplicities, and words congruent modulo $q$ to those of their elements. Their windows fit the tables, as they do when the bits are Boolean. If the slots' tables and those of a set of admitted elements have the same image under the matrix, with equal sizes within a capacity $`n<q`$, then `reduced_or_sis` shows that the words read from every slot in use are reduced, or that the difference of the tables solves SIS at the radius of Theorem 1. It joins `slots_or_sis` and `reduced_at_openings`, and `push` adds that the slots' tables are those of the listed multiset. Words read by a partition's predicate are not modeled.

`reduced_instance` meets the hypotheses with honest slots, $q=2^{32}-2^{20}+1$, $s=16$, 128 windows and $n=2^{13}$, where only the word $q-1$ is barred (`inst`). The example `top_needed` shows that the top bits of each word must be a window.

## Short multiples (Lemma 6)

`DoublingResidue.lean`, in the namespace `DoublingResidue`, proves the lemma's identity for the distance to the nearest integer, as `identity`. Then `doubling_norm_any` shows that an integer vector $z$, multiplied by some power of two and centered modulo $q$, has squared norm at most $`q|z|_1/3`$. For odd $q$, `double_ne_zero` adds that an entry that is nonzero modulo $q$ stays so, as Proposition 4 needs.

## Swapping petals (Lemma 7)

`PetalSwap.lean`, in the namespace `PetalSwapBall`, takes the petals as given. For congruent side data, `swap` and `fibre` show that one petal can replace another without changing the side data. Then `ball` shows, in any seminorm, that the petals' labels lie in one ball whose radius is $\beta$ divided by the number of petals.
