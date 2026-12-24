# Lean proofs for hidden queries

These files check the algebra and counting in [Hidden queries: extracting from lattice folds without rewinding](../../../notes/recursion/hidden-queries-lattice-folds.md). That page follows a cheating prover's lie through a tree of lattice folds. Lean checks the inequalities that keep the lie large, and proves Theorem 2. The planting rule that sets them up, the leaf, the reduction to LWE with its running time, and the bounds on quantum queries are argued on the page.

In the files, a `coin` is a challenge and a `link` is a tie.

## Following a lie through a merge (Lemmas 2 to 4)

[CenteredBinomialGauge.lean](CenteredBinomialGauge.lean), namespace `MergeNormChain`. The prover's answers are arbitrary elements of an abelian group with a *gauge*: a size that is subadditive, even, and 0 at 0. The centered size modulo any $q$ is one.

- **Lemma 2.** A random ternary combination keeps half the size of a chosen term with probability at least one half (`cbd_halve_row`, with the distribution in `cbd_law`). So $t$ combinations all fail with probability at most $2^{-t}$ (`cbd_halve_lanes`).
- **Lemma 3.** Part (a) is `phase_small`, for one lane. The identity in part (b) is `link_pointer`, over any commutative ring. The count in part (c) is `fold_lane_bound`.
- **The first row.** `kappa_scale` scales a nonzero phase past $q/4$. `ask_twice` and `reading_long_cell` show that the same row can be read under a second secret.
- **Lemma 4.** A *run* is a list of answers that satisfies the inequalities of a merge with no broken tie and no bad challenge. `false_row_bound` and `long_cell_bound` bound the lie from which a run can start. `fold_no_break` concludes that no run starts from a doomed child's phase when $q\ge 2^{\mu+5}\hat{b}a^{\mu_d}\Lambda$. Its hypotheses hold together at the first parameter set of Section 9 (`par20_instance`). Runs do exist from every lie of the form $2^{\mu}a^{\mu_d}x$ with $x$ of size at most $\Lambda$ (`runFalseRow_exists`, `runLongCell_exists`), and at that parameter set from a lie of size $2^{71}$ (`par20_runs`).

## How many hidden questions are needed (Theorem 2)

[LocalityLaw.lean](LocalityLaw.lean), namespace `HiddenReadGame`, treats the noise-free game, which is the predicate `Alive`.

- **Part (a).** Over any field, if $L\prod_i(k_i+1)<(1-\varepsilon)^{\mu}m$ then some cell has a live start, whatever the lie (`locality_law_increments`).
- **Part (b).** Over a finite field $F$ with $`\varepsilon\ge 1/\#F`$, uniform challenges and $L$ tensor checks catch every lie (`tight_increments`) on $L\prod_i(k_i+1)$ cells (`card_cell`).
- **Part (c).** If every start with value 1 is dead, then $`\mu\varepsilon\ge(\#F)^{-L}(1-L/m)`$ (`small_field`).
