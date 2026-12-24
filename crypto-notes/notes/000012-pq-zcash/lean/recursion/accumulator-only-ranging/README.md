# Range checks only on the accumulator: Lean

These modules check the algebra behind [lattice commitments to sets, with range checks only on the accumulator](../../../notes/recursion/accumulator-only-ranging.md). The statements are deterministic or count bad challenges. They do not model the protocols or their extractors, so they cover lemmas and steps of the page's theorems, and no theorem as a whole.

## Sets as polynomials

`MultisetPolynomials.lean`, namespace `MultisetPolys`, works over any field. `Sem` is the relation "derives", and the size rules can be switched on or off.

| On the page | In Lean |
| --- | --- |
| Lemma 1(a): a multiset's polynomial determines it | `g_injective`, `g_natDegree`, `mem_iff` |
| Lemma 1(b): the outputs of union, difference and partition are right, with true sizes | `sem_sound`, from `g_add`, `quot` and `part` |
| The repeat-free form of partition is sound without repeats, and puts $`\{x,x\}`$ on the wrong side | `norm_forms`, `repeat_form_unsound` |
| Lemma 1(d): the collection is true | `sem_consequences` |
| The example over $`\mathbb{F}_7`$ has a valid partition record | `part_example` |
| Theorem 2, fixing the views: few batching challenges hide a false evaluation, and few points hide a false identity | `pole`, `false_identity` |

## Binding

`RelaxedOpeningBinding.lean`, namespace `RelaxedBinding`, works over any commutative ring, and uses norms only through the triangle inequality. Its hypotheses are that denominators have bounded operator norm and are units where views are read. A short kernel vector exists for any compressing matrix, so each statement names the one that it gives, a cross product $\bar{c}'\bar{z}-\bar{c}\bar{z}'$ of two given openings. So `bind_single`, `two_level_bind`, `common_pages` and `one_view` each show that the claim in their row holds or that such a cross product is a short nonzero kernel vector.

| On the page | In Lean |
| --- | --- |
| An opening whose denominator is a unit has exactly one view | `view_exists` |
| Lemmas 6(b) and 8(b): a commitment has one view | `bind_single`, `two_level_bind` |
| Theorems 1 and 2, opening the columns: subtracting two runs gives an opening with the claimed value | `subtract`, `subtract_tower`; an honest prover's run is `honestRun` |
| Theorem 1: two runs read the same messages from their pages | `common_pages` |
| Proposition 7, first step: in a family of openings, the view depends only on the commitment | `one_view` |
| Lemma 3, over all coordinates: few accepted challenges lack a partner | `star_count` |
| Corollary 10: few folding challenges cancel a fixed error | `diff_unit_count` |

## The seal's ring

`SealBinding.lean` (namespace `SealBinding`) states Lemma 8 over $R=\mathbb{Z}[X]/(X^{64}+1)$, using Euclidean norms, the challenges defined on the page and reduction modulo $X^2-332$. It builds on `NegacyclicUnits.lean`, which uses Hadamard's inequality to bound the norm of a ring element.

| On the page | In Lean |
| --- | --- |
| $332^{32}+1$ is prime | `NegacyclicUnits.p_prime` |
| Multiplying by $c$ raises a norm by at most a factor $\Vert c\Vert_1$ | `op_le` |
| Lemma 8(a): denominators are units modulo $X^2-332$ | `denom_unit` |
| Lemma 8(b), with $T=56$ | `seal_bind` |
| The quotient is not the zero ring, and distinct challenges exist | `nontrivial_S`, `exists_challenges` |
| Two honest runs on two unit columns meet the hypotheses of `subtract` in this ring | `runs_meet` |

## The forgery of Theorem 3

`ValuationLadder.lean`, namespace `ValuationLadder`, treats one fixed linear check. The tools and their norms are hypotheses, and so is the acceptance of each challenge, whose probability H4 bounds.

| On the page | In Lean |
| --- | --- |
| A lie is held, and a fold preserves the forger's invariant | `held_lie`, `held_fold` |
| Each accepted challenge raises $`\mathrm{ord}\,\chi`$ by $h$, and order $2ld$ makes $D^2$ divide $\chi$ | `ladder`, `top` |
| The accumulator is then integral, within the first bound | `sink_finish` |
| The climb without retries | `noretry` |
| $\pi=1-X$ has the properties used, in $\mathbb{Z}[X]/(X^d+1)$ for every power of two $d$ | `ring_instance` |
