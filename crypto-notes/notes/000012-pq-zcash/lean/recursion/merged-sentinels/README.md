# Merged sentinels

These files go with [merged sentinels](../../../notes/recursion/merged-sentinels.md). They prove Lemmas 1, 2 and 12, Lemma 15 with the branching program unfolded to a tree and its output in place of $`[x\in\mathcal{L}^{*}]`$, the main steps of several other lemmas, and a skeleton of each theorem's induction over levels. The skeletons take the cryptographic steps as hypotheses, so neither theorem is proved here from its assumptions. The smoothing lemma for $\mathbb{Z}$ is imported from [shared/gaussian-sums](../../shared/gaussian-sums/README.md).

## The lemmas

| On the page | In Lean | File |
|-|-|-|
| Lemma 1, and its part (W3) | `Walk.walk_lemma`, `Walk.random_signs` | WalkLemma |
| Lemma 1 at the parameters of Theorem 4 | `Walk.walk_matrix_form` | WalkLemma |
| Lemma 2 | `HintReleaseLaws.convolution` | NoiseStep |
| Lemma 3, as a pointwise ratio of probabilities | `HintReleaseLaws.splitG` | PointwiseRatioRows |
| Exactly one slot is on, and a dual reads that slot; without the order check a carrier can forget a child | `IntervalWeights.one_on`, `IntervalWeights.reads_on`; `IntervalWeights.order_cheat` | IntervalWeights |
| The path reaches a leaf with its mass, taking a slot's width as the probability that it is on | `IntervalWeights.mass_rule` | IntervalWeights |
| The two steps of Lemma 5: slots of one merge, and the growth of the weight | `IntervalWeights.width_rounding`, `IntervalWeights.width_growth_bound` | IntervalWeights |
| A message that is linear in the secret is a shift of the matrix (Lemma 7) | `HintReleaseLaws.shiftLWE` | NoiseStep |
| Merged duals carry the next world's messages (Lemma 8) | `WorldAlgebra.merged_K`, `WorldAlgebra.merged_J` | WorldAlgebra |
| Freeing a reader's rows when a sum of noises is known, for one key (Lemma 8) | `HintReleaseLaws.hint_reduction`, `HintReleaseLaws.hint_reduction_rows` | PointwiseRatioRows |
| The step $`\mathsf{e}_{i+1}=y+\rho_i\eta`$ in the three cases of Section F.3 | `WorldAlgebra.eps_top`, `WorldAlgebra.eps_node`, `WorldAlgebra.eps_skip` | WorldAlgebra |
| Lemma 10: the fact about the projection | `Walk.projection_miss` | WalkLemma |
| Lemma 10: the skip case, step (2) given bounds on the noise, and step (3) | `MergeReading.skip_large`, `MergeReading.rel_Q`, `MergeReading.fault_miss`, `MergeReading.hit_long` | MergeRelation |
| Lemma 12 | `Walk.short_right_inverse`, `Walk.short_right_inverse_small` | DifferenceSetMass |
| Lemma 13 for one column, and the two facts about uniform duals that it uses | `Plant.planted_column`; `Plant.dual_unif`, `Plant.rank_fail` | DualLaws |
| Lemma 14, given the matrix $C'$ | `HintReleaseLaws.unmasked_sum`, `HintReleaseLaws.basis` | NoiseStep |
| Lemma 15, with the branching program unfolded to a tree and its output in place of $`[x\in\mathcal{L}^{*}]`$ | `LevelKeys.patterns`, `LevelKeys.selector` | GadgetKeys |
| The top end in Section K.1 | `LevelKeys.top_end` | GadgetKeys |
| The algebra of steps H2 to H4 in Section K.2 | `LevelKeys.hybrid_diff_split`, `LevelKeys.anchor_duals_add`, `LevelKeys.carry`, `LevelKeys.layer_messages` | GadgetKeys |

The rows on Lemmas 3, 8 and 14 state the smoothing error $\epsilon_1$ of one coordinate, and lose a factor $(1+\epsilon_1)/(1-\epsilon_1)$ for each coordinate. In dimension $c$ the page's $\epsilon$ is $(1+\epsilon_1)^c-1$ (`HintReleaseLaws.theta_pow`), and $c$ such factors come to at most $1+3\epsilon$ when $\epsilon\le 1/3$ (`HintReleaseLaws.three`). The hybrid for Lemma 8 splits the noise row by row, where the page splits all rows at once. The term that a reduction samples is named in each statement, as a discrete Gaussian of a given covariance. The Gaussians and the gadget exist by `HintReleaseLaws.exists_sph` and `LevelKeys.gad_exists`.

## The two skeletons

The model is abstract. Keys, duals and noise live in abelian groups, ring elements are written out as coefficients, predicates act as projectors, and running time is not modeled.

For Theorem 1(b), the skeleton is `LevelChain.multistep_bound`, and `LevelChain.level` is its step for one level. The LWE hops, the node proof's interface, collapsing, collisions and the noise bounds enter as inequalities between the masses of named events. The score is that of Section F.2, and the constants are those of Section F.4. `LevelChain.cond_of_params` derives the conditions of Lemma 1 from the parameters of Section F.1, and `LevelChain.tally` turns the bound into $2.2(D\varepsilon_1+\nu)$.

The conditions hold for $D=64$, $\kappa=1$, $u=54$ and $u'=8$ (`LevelChain.example_params`, `LevelChain.example_cond`). `LevelChain.Lvl.point` is a world with one outcome and no errors. It covers an honest level, and also a long step below which the view is invalid, so the hypotheses do not assume the conclusion (`LevelChain.long_step_seen`).

For Theorem 4, the skeleton is `Join.mainHops`, in FirstHopWorld, with the hops and a bound on the fault event as hypotheses. `OracleFreeBadEvent.mainHops_closed`, in EventHopChain, derives that bound from invariants of single steps, again given the hops and the moves. `OracleFreeBadEvent.tally` counts the units and moves in $\delta_4$. An honest merge with noise-free planting meets all the hypotheses, in a world of mass 1 with every error zero (`hyp`, `short_step`, `world_score` and `world_link`, in `OracleFreeBadEvent.Honest`). Take $\lambda=128$, $d=32$, $l_B=2^{30}$ and $\bar{W}=2^{10}$ as in Section L.2, and round $m$ and $L$ up to $2^{25}$ and $2^{58}$. Then $B_0\le 2^{60}$ for $\sigma\le 16$ (`noise_fits`). With $B_S$ and $B_C$ as in Lemma 15 at $B_0=2^{60}$, the modulus condition holds for every $q\ge 2^{238}$ (`par_example`) and fails below $2^{237}$ (`par_needs`). The rounding puts this about four bits above the modulus of Section L.2. The honest merge meets all the hypotheses together for every $q$ from $2^{238}$ to $2^{256}$ (`together`), a range that holds a prime (`prime_modulus`), and the bound is then below $2^{-59}$ (`bound_small`).

## Reading the comments

In the comments, "CBD" and "coin" mean a ternary variable, "law" a distribution, and "F*" the fault event $\mathsf{F}$. Greek letters are shortened: "om" is $\omega$, "gam" or "Ga" is $\gamma$, "lam" is $\lambda$, and "eps" is the walk's position $`\mathsf{e}_i`$. "Wb" is the weight cap $\bar{W}$. In names and comments, "anchor" is the page's fingerprint $\mathsf{An}$.
