# Folding polynomial oracles with Module-SIS: Lean proofs

These files prove pieces of algebra and counting from [the page on folding polynomial oracles](../../../notes/recursion/polynomial-oracle-folding.md). The oracle model, Lemmas 2 and 5, and the extractor and the reduction to Module-SIS in Theorem 6, are on paper. [The closed merge](../../../notes/recursion/module-sis-closed-merge.md) uses `loose_opening_binds`, `coin_count_single`, `two_level_instance` and `norm_lifts`.

## LooseOpenings.lean

The namespace is `LooseOpeningBinding`.

- `loose_opening_binds` (Lemma 1). If two loose openings $(\bar{z},\bar{c})$ and $(\bar{z}',\bar{c}')$ of one commitment have different views, then $\bar{c}'\bar{z}-\bar{c}\bar{z}'$ is nonzero modulo $p$, lies in the kernel of the key and has norm at most $8Tb_z$. The norm is any function with the triangle inequality for differences, and the definition `Loose` asks that a multiplier be a unit modulo $p$ with operator norm at most $2T$. An example over the integers meets the bound with equality, and the toy `loose_instance`, modulo 101, meets all the hypotheses under a nonzero key.
- `Loose.view_opens`. The view $s$ satisfies $As=U$.
- `identity_step` (Theorem 3). If some recommitment is false, then the new claims all hold for at most $m-1$ values of the challenge.
- `error_accounting` (Theorem 3). So the normal form adds at most $(m-1)/|E|$ to the error, when that challenge is uniform on a set $E$ and independent of the run. The error of the underlying reduction is a hypothesis, stated over a finite weighted space of runs.

## StridedShortnessTest.lean

The namespace is `StridedShortness`. The size is any symmetric, subadditive function that vanishes at zero, and a polynomial passes if all its coefficients lie in a window of width $2Y$. Products are taken in the polynomial ring, as on the page. The "coins" are the uniform bits of the test polynomials, drawn after the tested vector is fixed.

- `two_values` and `coin_count_single` (Lemma 4(a)). Let some $u_t$ have degree below $2h\sigma$, for stride $\sigma$, and a coefficient of size above $2^hY$. Then at most a $2^{-D}$ fraction of the coins pass. The page's $h$ meets the condition (`ceil_half_h_covers`). For one polynomial and a window that contains 0, the zero test polynomial always passes, so the bound cannot be lowered (`zero_coins_pass`).
- `coin_count_two` and `coin_count_strided` (the latter is the probability in Lemma 4(b)). With two or three levels, each meeting that condition on the degree, the fraction is at most $2\cdot 2^{-D}$ or $3\cdot 2^{-D}$, and the exponents $h$ add.
- `strided_instance`. That probability as Theorem 6 uses it: $D=134$, strides 1, 2 and 6, centered size modulo $p$, outputs written in 22 base-4 digits from $-1$ to 2 (`digits_window`), and an entry above $2^{112}$.
- `two_level_instance`. Lemma 4(a) of the closed merge: $D=136$, strides 4 and 9, polynomials of degree below 256, and a coefficient above $2^{77}Y$.
- `norm_lifts` (case 4 in the proof of Theorem 6). Let a vector have $N$ entries of size at most $B$, with $`NB^2<p`$. If its squared norm is congruent modulo $p$ to a claimed value in $[0,p)$, then the two are equal as integers.
