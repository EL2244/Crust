# Algebra of the lattice merge with a height test

These files check separate algebraic steps of [the lattice merge with two challenges and a height test](../../../notes/recursion/two-call-lattice-merge.md). Its extractor finds openings that are fractions over a ring of integers, and reads them modulo ideals. The height test, clearing, the radius and the forking extractor are proved on that page, and are not formalized.

**FoldExtractionAlgebra.lean** (namespace `ForkAlgebra`) works over any domain and its field of fractions.

- `Red` defines the reading of a fraction modulo an ideal. The reading exists exactly when the denominator is prime to the ideal (`red_exists`, `den_coprime`), and it is unique (`red_unique`).
- `fold_column_diff` recovers an opening from two accepted folds whose challenges differ in one coordinate, if the difference is a unit modulo the ideal.
- `cross_kernel` cross-multiplies two different openings of one commitment into a kernel vector, a nonzero opening of 0. Such a vector has nonzero integral multiples (`clearing_exists`), and one whose coefficients are below $q$ is nonzero modulo $q$ and in the kernel (`short_multiple_solves`). That a short multiple exists, when the vector is built from witnesses of small height and the resulting bound is below $q$, is Lemma 2 of the page, which is proved on paper.
- `recompose_switch` recombines the openings of the digits, and shows that if the switch check passes, the error in the old claim vanishes against the test challenge. `late_opening_switch` shows the latter for a late opening, modulo its ideal.
- `point_mass_error` and `late_opening_error` are parts (ii) and (iii) of Lemma 5: a fixed nonzero row rarely vanishes against the test challenge. Both follow from `class_step`, and they take bounds on the point and class masses of the challenge distribution as hypotheses.
- `merge_soundness` concerns one check of the merge. It combines `late_opening_switch` with `late_opening_error` to bound the probability that a false late opening passes, for a witness fixed before the challenge.

**RoughIdeals.lean** (namespace `RoughIdeals`) has the steps of Lemma 1(ii). An ideal is rough if all its primes have norm above a bound $P$. A proper ideal that contains a rough one has norm above $P$ (`proper_norm_gt`), and a denominator of norm at most $P$ is prime to a rough ideal (`coprime_of_norm_le`).

**RoughChallenges.lean** (same namespace) joins the two. `late_opening_rough` is Lemma 5(iii) for a rough ideal, from the bound of Lemma 3(ii) on class masses. The uniform distribution on representatives modulo the ideal meets that bound (`class_mass_witness`), and the ideal $qR$ is rough at $P=2^{130}$ for $q=2^{40}-687$ in the 512th cyclotomic field (`rough_q_cyclotomic`).

**LocalExactness.lean** (namespace `LocalExactness`) proves Lemma 16: an entry of bounded height that reduces to a short integer modulo an ideal of large norm equals that integer. `local_exactness` covers totally complex number fields, and `local_exactness_sq` covers any signature. The reduction of an entry exists when the denominator is prime to the ideal (`exists_cong`), and is unique (`cong_unique`). `heightSq_le` is the inequality of Lemma 1(i), and `den_integral` says that an integral matrix has denominator 1.
