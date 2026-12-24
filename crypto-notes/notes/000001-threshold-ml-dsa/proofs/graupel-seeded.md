# Seeded Graupel: a lower bound on seeded noise

Lemma 1, proved in this file, is a lower bound on the variance of seeded noise. [The lower bounds](lower-bounds/README.md) take this bound as the cost of seeded noise. Seeded Graupel, described in [its page](../ideas/test-hidden/graupel-seeded.md), is the design in question.

## 1. The model

**Parties and seeds.** There are $`N \le 128`$ parties, at most $`f \ge 1`$ of them corrupt, a degree $`e \ge f`$ and the threshold $`T = e + f + 1 \le N`$. A family of $`K`$ sets of $`e`$ parties covers every set of $`f`$ parties. The seed $`k_B`$ of a set $`B`$ is held by the $`N - e`$ parties outside $`B`$. The polynomial $`g_B`$ has degree $`e`$, is 1 at 0 and vanishes on $`B`$. At $`e = f`$ the family holds all sets of $`f`$ parties; at $`e \gt f`$ a covering design needs fewer ([Benhamouda et al., 2021](../references.md#gprss), section 3).

## 2. No cheaper seeded noise

**Lemma 1.**<sup>[Lean](../lean/Graupel/Seeded/Statement.lean)</sup> Let noise be a sum of independent terms over the integers, each computed from a seed and placed on a polynomial of degree $`e`$, modulo a number whose prime factors exceed $`N`$, that vanishes at the parties who lack the seed. If the terms hidden from each set of $`f`$ parties have covariance at least $`\sigma^2 I`$, the total variance is at least $`\sigma^2 \binom{N}{f} / \binom{e}{f}`$ along each direction. The bound is reached at $`e = f`$.<sup>[Lean](../lean/Graupel/Seeded/Witness/Noise.lean#L38 "Graupel.Seeded.Witness.noise_tight")</sup>

*Proof.* The parties stand at the places 1 to $`N`$, whose differences are units, so a polynomial of degree $`e`$ that vanishes at $`e + 1`$ parties is zero. A term that is nonzero at 0 is therefore lacked by at most $`e`$ parties, so it is hidden from at most $`\binom{e}{f}`$ sets of $`f`$ parties. Fix a direction. The terms hidden from one set have variances that sum to $`\sigma^2`$ or more. The sum over all $`\binom{N}{f}`$ sets counts each term at most $`\binom{e}{f}`$ times, which gives the bound. At $`e = f`$, one term of covariance $`\sigma^2 I`$ for each set of $`f`$ parties, lacked by this set, meets the premise with total variance $`\sigma^2\binom{N}{f}`$. $`\square`$

Lemma 1 is the necessity of covers ([Benhamouda et al., 2021](../references.md#gprss), Theorem 3.5) put in terms of variance. The unweighted count appears in [Micali and Sidney](../references.md#ms95) (Theorem 1, following Schönheim), and the case $`e = f`$ in [Cramer, Damgård and Ishai](../references.md#pw-prss) (Proposition 1). Guaranteed output needs $`T \le N - f`$, which at $`N = 3f + 1`$ gives $`e = f`$. There the ratio for $`N`$ = 4, 7, 10, 13, 16, 19 and 25 is 4, 21, 120, 715, 4,368, 27,132 and 1,081,575.
