# Gaussian sums over lattices

A wide enough Gaussian gives almost the same mass to every coset of a lattice. These files derive that fact and its relatives from Poisson summation. They are imported by the Lean for [the lattice value commitment](../../commitments/lattice-value-commitment/), [extraction from one lattice fold](../../quantum-proofs/quantum-lattice-fold-extraction/), [capped merging](../../recursion/capped-fixed-size-merging/), [merged sentinels](../../recursion/merged-sentinels/), [one-challenge proofs](../../short-proofs/single-challenge-proofs/) and [the oracle-free NIZK](../../zero-knowledge/oracle-free-lattice-nizk/).

## Any lattice

`DiscreteGaussianTails.lean` gives a lattice as $\mathbb{Z}^n$ with a positive definite Gram matrix.

- `LatticeThetaSums.poisson` is Poisson summation for a Gaussian with any center and phase.
- `LatticeThetaSums.smoothL` is the smoothing lemma, and `IntegerGaussian.smooth` is its case in one dimension.
- `LatticeThetaSums.coset_le` says that no coset has more mass than the lattice itself.
- `LatticeThetaSums.tail` is [Banaszczyk](https://doi.org/10.1007/BF01445125)'s tail bound. From it, `LatticeThetaSums.lam1` bounds the mass of a lattice with no short nonzero vector.

## Ideals

An ideal's norm limits how short its dual vectors can be, so one width smooths every nonzero ideal of norm at most $N_0$. `DualMinimumDeterminant.lean` proves this in a totally complex number field $K$, where `LatticeThetaSums.nf` presents a nonzero ideal $J$ as a lattice, with a positive weight at each infinite place.

The bounds assume the width condition `LatticeThetaSums.Wide`, with an error $`\beta < 1`$. `LatticeThetaSums.wide_of` derives it from explicit parameters when $K$ has degree $d$ and discriminant at most $d^d$ in absolute value. In particular, the weight $`\exp(-2\pi\sum_w |w(c)|^2/(ds^2))`$, summed over the infinite places $w$, has $`\beta = 4^{-d}`$ once $`s \ge \sqrt{d}\,N_0^{1/d}`$ (`LatticeThetaSums.wide_explicit`). The lower bounds say something once $`\beta < 1/2`$.

- `LatticeThetaSums.coset_mass_bound` bounds the mass of any coset of $J$ from above, and also from below if $N(J)$ times the product of the weights is at most $N_0$.
- `LatticeThetaSums.normaliser` bounds the mass of the whole ring of integers from below, for unit weights and $N_0 \ge 1$.
- `LatticeThetaSums.class_mass` combines the two. If also $`\beta < 1/2`$, a residue class modulo $J$ has probability at most $1/((1-2\beta)\min(N(J), N_0))$.

## Integer samples

`GammaMixtureScale.lean` handles samples $n$ drawn from the centered discrete Gaussian on $\mathbb{Z}$, viewed as the coefficients of a step in a random walk. The namespace, `GaussianCoinWalk`, takes its name from this walk, which is the subject of the Lean files on capped merging. `GaussianCoinWalk.exists_DG` constructs the distribution provided its smoothing error is less than 1.

- `GaussianCoinWalk.one` bounds the mean of $e^{-\theta(y+n\eta)^2}$ by its value for a continuous Gaussian, times $1+\varepsilon$. This holds for $\theta \ge 0$ with $\theta v \le X$. Here $v$ is twice the variance of the continuous step, and $`\varepsilon < 1`$ bounds the smoothing error of a Gaussian narrower than the sample's by a factor $\sqrt{1+X}$.
- `GaussianCoinWalk.core` applies a Gamma mixture to convert a product of $u$ bounds of this form into a bound on the $m$-th inverse moment of $b+N'$, with $N$ and $N'$ the squared distances before and after the step. Its hypotheses are $b > 0$ and $u \ge 2m+2$, together with the bounds restricted to $\theta > 0$ with $\theta v \le X$. It bounds the moment by the same factor times $(b+N)^{-m}$, with $(1+X)^{-u/2}b^{-m}$ added inside the factor when $N > Xb$.
- `GaussianCoinWalk.sparse` bounds the probability that one sample falls in a set with no two consecutive integers by $(1+\varepsilon)/2$, under a smoothing condition of its own.
