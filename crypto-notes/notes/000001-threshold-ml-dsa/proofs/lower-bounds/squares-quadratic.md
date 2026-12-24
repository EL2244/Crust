# The leak of a nonce of degree two

This file extends [the bound on squares](squares.md) to nonces of degree two. A coordinate of such a nonce is built from products $`\varepsilon_a\varepsilon_{a'}`$ of two hidden signs, each product under its own public sign. With $`m`$ hidden signs a graph can have many more than $`m`$ edges, and in this way a few hidden signs can be spread over many coordinates. [Theorem 2 on squares](squares.md) is silent once a coordinate involves more signs than one pass can carry. We show that even in that regime a pass leaks.

The theorem is a lower bound on the divergence of the joint distribution of the shift and the view on a pass from the shift's distribution before the test, paired independently with any view. Writing $`\mathsf{d} = K/m`$ for the number of coordinates per hidden sign, the divergence is at least $`2^{-18}\kappa\alpha^6\min(\mathsf{d}, 1)^6`$ for any number of signs per coordinate, and once $`\mathsf{d} \ge 1/4`$ it is at least $`2^{-23.5}\kappa\alpha^6`$. As a bound on a divergence, it constrains statistical proofs but places no constraint on efficient adversaries. [Section 7 on squares](squares.md#7-generators-of-degree-two) works out an estimate for a test that reads the shifts.

A corollary derives from the divergence a lower bound on a simulator's loss in Theorems 3 and 4 on squares, where no two attempts share an edge. At Moulin's sizes, with seeds and attempts in one-to-one correspondence, four signs per coordinate of an attempt give a loss above 2.9 (the figure in Moulin's theorem is 1.004). With a seed for each attempt and four signs per coordinate, a nonce of this kind is thus unable to match Moulin's theorem at those sizes. If one seed feeds $`N`$ attempts, the bound is above 1.004 only for up to $`m/NK = 4`$ signs per coordinate of an attempt, and past that point it is positive but less than 1.004. The theorem adds at most $`5.9/N`$ to the count of Theorem 2 on squares, a quantity below 1.004 at $`N = 6`$ and beyond. Unaided Moulin spends 22 signs per coordinate of an attempt.

The proofs call on sections 1, 3, 4 and 7 of [the bound on squares](squares.md) and are written in its notation.

## 1. The theorem

Take [the nonce of degree two](squares.md#7-generators-of-degree-two), with $`m`$ hidden signs $`\varepsilon_a`$, public signs $`\varsigma_e`$, all uniform and independent, a matrix $`W`$ with $`K`$ orthonormal rows, and $`\mathsf{d} = K/m`$. Take the exact test and the Gaussian shift of [one pass](squares.md#3-one-pass), with one $`p_0`$ for all public signs. The list is $`\varsigma`$, and a longer one only raises the divergence. Let $`Q`$ be the distribution of $`(\pmb{\nu}, \varsigma, \mathbf{z})`$ on a pass.

**Theorem.** Let $`\chi\sqrt K \le 1/300`$. For every distribution $`\Omega`$ of $`(\varsigma, \mathbf{z})`$,<sup>proof, constants [computed](../../code/calc/bounds/squares-quadratic-leak.py)</sup>

```math
\mathrm{KL}(Q \Vert \pi \otimes \Omega) \ge 2^{-18}\kappa\alpha^6\min(\mathsf{d}, 1)^6,
```

and the divergence is at least $`2^{-23.5}\kappa\alpha^6`$ if $`\mathsf{d} \ge 1/4`$.

By way of comparison, Theorem 2 on squares with $`M = 2^m`$ offers a bound that grows with $`K`$ while the $`1/\mathsf{d}`$ signs per coordinate fall short of the capacity $`\frac12\log_2(1+\Gamma)`$ of one pass, and none otherwise. The left side, as in that theorem, includes the change that a pass makes to the distribution of the shift, and no view of one pass shows that change. A bound on a simulator's loss therefore has to come from the corollary.

**Corollary (attempts with edges of their own).** In [Theorem 3 or 4 on squares](squares.md#4-many-attempts-and-short-shifts), let $`J/N`$ independent seeds feed $`N`$ attempts each. A seed is such a graph on $`m`$ hidden signs, with its public signs. Its edges are split among its attempts, and each attempt has a matrix with $`K`$ orthonormal rows on its own edges. Let $`\chi\sqrt{NK} \le 1/300`$ and $`p_1 = p_0e^{-K\chi^2/2}`$. Put $`D(0) = 0`$, and let $`D(\lambda)`$ be the largest of the bounds that the theorem and Theorem 2 on squares give for $`\lambda K`$ coordinates on $`m`$ signs. Then, for $`\lambda`$ binomial with $`N`$ trials of chance $`p_1`$,<sup>proof</sup>

```math
(1 - J\mathsf{tail})\frac JN\mathbb{E}D(\lambda) \le L + \mathsf{slack}.
```

For the figures at Moulin's sizes, the choices are $`K = 2816`$, $`\Gamma = 160`$, $`Y = 555`$ (enough for up to $`555^2`$ edges in an attempt), $`J = 2^{60}`$, $`p_0 \ge 1/2`$, $`\chi = B^2/4K`$ and $`B = 8.4 \cdot 10^{-4}`$, the last slightly shorter than the length up to which [Moulin's clip](squares.md#a-clipped-test-and-a-bound-on-events) does not act. With a seed for each attempt, four signs per coordinate of an attempt (eight per shown coordinate at $`p_0 = 1/2`$) are more than the capacity 3.67 of one pass, and the second bound of the theorem gives $`L \gt 2.9`$, as opposed to 1.004 in Moulin's theorem. The theorem's two bounds are both capped for any $`K`$. Substituting the second for $`D`$ puts the left side at or below $`5.9/N`$, which is less than 1.004 from $`N = 6`$ up.<sup>[computed](../../code/calc/bounds/squares-quadratic-leak.py)</sup>

The proof tests the total with one polynomial of low degree, and needs no upper bound on masses. None holds in $`\mathsf{d}`$ and $`\alpha`$ alone. Take any graph with $`K`$ edges and $`W = I`$. Each $`G_e`$ is 1, so Lemma 7.1 on squares gives $`\mathbb{E}_\varsigma\mathcal{M}_4 \ge \alpha^4K/6`$, which grows with $`K`$ at a fixed $`\mathsf{d}`$.<sup>proof</sup>

## 2. Tools

Drop the edges with $`W_e = 0`$. For a set $`\Phi`$ of edges, $`\varsigma_\Phi`$ and $`G_\Phi`$ are products over its edges. Let $`\mathbb{E}_1`$ be the mean over all signs and the noise, with $`\mathbf{y} = \mathbf{x} + \pmb{\zeta}`$, and $`\mathbb{E}_0`$ the mean over $`\varsigma`$ and an independent $`\mathbf{y} \sim \varphi`$. Put $`\varsigma'_e = \varsigma_e\varepsilon_a\varepsilon_{a'}`$. Given the hidden signs these are independent uniform signs. So under $`\mathbb{E}_1`$ we have $`\mathbf{y} = \sqrt\alpha W\varsigma' + \pmb{\zeta}`$, and $`\varsigma_\Phi = \varsigma'_\Phi`$ on even sets.

**T1 (hypercontractivity).** A polynomial $`f`$ of degree at most $`n`$ in independent uniform signs and standard normals has $`\lVert f\rVert_p \le (p-1)^{n/2}\lVert f\rVert_2`$ for $`p \ge 2`$. For signs this is Theorem 9.21 of [O'Donnell, 2014](https://arxiv.org/abs/2105.10386), and a normal is a limit of scaled sums of signs, with all moments.

**T2 (Hermite forms).** A symmetric tensor $`f`$ of order $`j`$ is the form $`\langle f, \mathbf{a}^{\otimes j}\rangle`$. A product of forms is the symmetrized product, whose norm is at most the product of the norms. Define $`\mathsf{H}_f(\mathbf{y})`$, linear in $`f`$, by $`e^{\langle\mathbf{a}, \mathbf{y}\rangle - \lVert\mathbf{a}\rVert^2/2} = \sum_j\mathsf{H}_{\mathbf{a}^{\otimes j}}(\mathbf{y})/j!`$. The product of this series at $`\mathbf{a}`$ and at $`\mathbf{b}`$ is $`e^{\langle\mathbf{a}, \mathbf{b}\rangle}`$ times the series at $`\mathbf{a} + \mathbf{b}`$. Comparing terms, $`f`$ and $`f'`$ of order $`i`$ have $`\mathsf{H}_f\mathsf{H}_{f'} = \sum_{r \le i}r!\binom ir^2\mathsf{H}_{f_r}`$. Here $`f_r`$ contracts $`r`$ places of $`f`$ and $`f'`$ and is symmetrized, so it has order $`2i - 2r`$ and norm at most $`\lVert f\rVert\lVert f'\rVert`$. Under $`\varphi`$ only order 0 has a mean, so $`\mathbb{E}_\varphi\mathsf{H}_f\mathsf{H}_{f'} = i!\langle f, f'\rangle`$.

**T3 (permanents).** Let $`W_\Phi`$ be the symmetrized product of the $`W_e`$ on $`\Phi`$, and $`\mathrm{per}_\Phi = \lvert\Phi\rvert!\lVert W_\Phi\rVert^2`$. A new edge $`e`$ multiplies $`\mathrm{per}_\Phi`$ by at least $`G_e`$, since $`f`$ of order $`j`$ has $`(j+1)\lVert\mathrm{sym}(\mathbf{a} \otimes f)\rVert^2 = \lVert\mathbf{a}\rVert^2\lVert f\rVert^2 + j\lVert\langle\mathbf{a}, f\rangle\rVert^2`$.

**T4 (the transform).** For a set $`\Delta`$ of $`o`$ edges, let $`T_{\Delta,j}`$ be the part of order $`j`$ of $`\mathbb{E}_1[\varsigma'_\Delta e^{\langle\mathbf{a}, \mathbf{y}\rangle - \lVert\mathbf{a}\rVert^2/2}]`$, so that $`\mathbb{E}_1[\varsigma'_\Delta\mathsf{H}_f] = j!\langle T_{\Delta,j}, f\rangle`$ for $`f`$ of order $`j`$. Put $`s_e = \sqrt\alpha\langle\mathbf{a}, W_e\rangle`$. As $`\sum_es_e^2 = \alpha\lVert\mathbf{a}\rVert^2`$, the series is

```math
\prod_{e \in \Delta}s_e \cdot \prod_{e \in \Delta}\frac{\tanh s_e}{s_e} \cdot \exp\sum_e\left(\ln\cosh s_e - \tfrac12s_e^2\right).
```

Put $`\mathsf{h}^4 = \lVert\sum_eW_e^{\otimes4}\rVert^2 = \sum_{e,e'}\langle W_e, W_{e'}\rangle^4`$. Its diagonal terms give $`\sum_eG_e^4 \le \mathsf{h}^4`$, so $`G_e \le \mathsf{h}`$, and $`\lVert\sum_eW_e^{\otimes2k}\rVert^2 = \sum\langle W_e, W_{e'}\rangle^{2k} \le \mathsf{h}^{2k}`$ for $`k \ge 2`$. Up to sign, $`\tanh s/s`$ and $`\ln\cosh s - s^2/2`$ have the coefficients of $`\tan s/s`$ and $`-\ln\cos s - s^2/2`$, which are not negative, and the second starts at $`s^4/12`$. The norm of a sum or a product is at most the sum or the product of the norms. So $`T_{\Delta,j} = 0`$ for $`j \lt o`$, $`T_{\Delta,o} = \alpha^{o/2}W_\Delta`$, $`T_{\emptyset,4} = -\alpha^2\sum_eW_e^{\otimes4}/12`$ and $`\lVert T_{\Delta,o+2k}\rVert \le \lVert W_\Delta\rVert\Xi_{o,k}\mathsf{h}^k`$, where $`\Xi_{o,k} \ge 0`$ is the coefficient of $`s^{2k}`$ in $`(\tan s/s)^o\sec s \cdot e^{-s^2/2}`$.

## 3. A polynomial test bounds the divergence

Put $`v = \varphi_{1+\chi}/\varphi`$, $`Z_\varsigma = \mathbb{E}_1[v(\mathbf{y}) \mid \varsigma]`$, $`\bar Z = \mathbb{E}_1v`$ and $`\ell_n = 1.01(38/37)^n`$.

**Lemma 1.** Let $`\psi(\varsigma, \mathbf{y})`$ be a polynomial of degree at most $`n`$ whose terms read $`\varsigma`$ only through $`\varsigma_\Phi`$ on even sets. Then $`\bar Z \le 1`$, and $`\mathrm{KL}(Q \Vert \pi \otimes \Omega) \ge \frac{\kappa(\mathbb{E}_1\psi - \mathbb{E}_0Z\psi)^2}{2\ell_n(\mathbb{E}_1\psi^2 + \mathbb{E}_0\psi^2)}`$.

*Proof.*

1. By Lemmas 3.1 and 3.2 on squares, the divergence is at least $`\kappa`$ times that of $`(\varsigma, \mathbf{g})`$ from $`Q_\varsigma \otimes \mathcal{N}_{1+\chi}`$. These two have the densities $`v/\bar Z`$ against $`\mathbb{E}_1`$ and $`Zv/\bar Z`$ against $`\mathbb{E}_0`$. A divergence of $`\mu_1`$ from $`\mu_0`$ is at least $`\int(\sqrt{\mu_1} - \sqrt{\mu_0})^2`$, so by the Cauchy–Schwarz inequality at least the squared gap of a test's means over twice the sum of its second moments. The test $`\psi/v`$ gives $`(\mathbb{E}_1\psi - \mathbb{E}_0Z\psi)^2`$ over $`2\bar Z(\mathbb{E}_1[\psi^2/v] + \mathbb{E}_0[Z\psi^2/v])`$.
2. Since $`\cosh s \le e^{s^2/2}`$, $`\mathbb{E}_1e^{\langle\mathbf{a}, \mathbf{y}\rangle} \le e^{\lVert\mathbf{a}\rVert^2/2}`$. Average this over $`\mathbf{a} \sim \varphi_\kappa`$ to get $`\mathbb{E}_1e^{\kappa\lVert\mathbf{y}\rVert^2/2} \le (1+\chi)^{K/2}`$, which is $`\bar Z \le 1`$.
3. Put $`R = \lVert\mathbf{y}\rVert^2 - K`$. As $`0 \le \ln(1+\chi) - \kappa \le \chi^2/2`$, we have $`e^{\kappa R/2 - K\chi^2/4} \le v \le e^{\kappa R/2}`$. Under both means $`\lVert\mathbf{y}\rVert^2`$ is the quadratic form of a projection of rank $`K`$ in independent signs and normals, so $`R`$ has mean 0 and variance at most $`2K`$. For $`\lvert s\rvert \le 1/(8\sqrt K)`$, T1 and $`j^j/j! \le e^j`$ give $`\mathbb{E}e^{sR} \le 1 + \sum_{j \ge 2}(e\sqrt2/8)^j \lt 1.445`$. This covers $`s = \pm75\kappa/2`$.
4. So in $`L^{75}`$ the norm of $`1/v`$ is at most $`1.445^{1/75}e^{K\chi^2/4}`$ under both means, and that of $`Z`$ at most $`1.445^{1/75}`$ by Jensen's inequality. Under $`\mathbb{E}_0`$ they are independent, and the product of the two bounds is under 1.01. Under $`\mathbb{E}_1`$, $`\psi`$ is a polynomial of degree at most $`n`$ in $`\varsigma'`$ and the noise. Hölder's inequality and T1 at $`p = 75/37`$ finish the proof. $`\square`$

## 4. Heavy columns

From here on $`\mathsf{d}`$ is any positive value up to $`K/m`$. Fix $`\delta \gt 0`$ and $`\xi`$ with $`12\delta^4 \lt 1`$ and $`\delta^4 \le \xi^3`$.

**Lemma 2.** If $`\mathsf{h} \ge \delta\mathsf{d}`$, the divergence is at least $`\kappa\min\left(\frac{(\alpha\delta\mathsf{d})^4}{30\ell_4}, \frac{1}{26 \cdot 9^4\ell_8}\right)`$.

*Proof.* Let $`\psi_0 = -\mathsf{H}_f/(\sqrt{24}\mathsf{h}^2)`$ with $`f = \sum_eW_e^{\otimes4}`$. It reads no public sign, and $`\mathbb{E}_0Z\psi_0 = 0`$, $`\mathbb{E}_0\psi_0^2 = 1`$ by T2 and $`\mathbb{E}_1\psi_0 = \alpha^2\mathsf{h}^2/\sqrt6`$ by T4. Put $`S = \mathbb{E}_1\psi_0^2`$. If $`S \le 3/2`$, Lemma 1 gives the first bound. Otherwise test $`\psi_0^2`$. Its gap is $`S - \bar Z \ge S - 1`$, its second moments are at most $`9^4S^2`$ and $`9^4`$ by T1, and $`(S-1)^2/(S^2+1) \gt 1/13`$. $`\square`$

## 5. Light columns

Let $`\mathsf{h} \lt \delta\mathsf{d}`$. Step 1 of Lemma 7.2 on squares works at this $`\mathsf{d}`$. Take its subgraph, $`\hat G`$ and $`X_a`$, and let $`\mathsf{c}_i`$ sum the products $`\hat G_\Phi`$ over the cycles of $`i`$ edges there.

**Lemma 3 (walks).** An edge has $`\hat G_e \lt \delta`$, and $`(\hat G^j)_{aa'} \le \xi`$ for $`j \ge 2`$. Some $`i \in \lbrace3, 4, 6\rbrace`$ has $`\mathsf{c}_i \ge \mathsf{c} = (1 - 12\delta^4)/(12 + 90\xi)`$.

*Proof.* First $`\hat G_e \le G_e/\mathsf{d} \le \mathsf{h}/\mathsf{d}`$. By Hölder's step in Lemma 7.2, $`X_a^3 \le \sum_eG_e^4/\mathsf{d}^4 \lt \delta^4`$, so $`X_a \le \xi`$. The spectrum of $`\hat G`$ lies in $`[-1, 1]`$, so $`(\hat G^j)_{aa'} \le \sqrt{X_aX_{a'}}`$. The triangles at $`a`$ weigh $`(\hat G^3)_{aa}/2 \le \xi/2`$, so their pairs weigh at most $`\xi/4`$ times as much, and $`3\xi\mathsf{c}_3/4`$ over all $`a`$. Steps 2 to 5 there then read $`1 \le 12\mathsf{c}_6 + 18\xi\mathsf{c}_3 + 72\xi\mathsf{c}_4 + 12\delta^4`$. $`\square`$

**Lemma 4 (pairs).** Let $`\Phi`$ and $`\Phi'`$ be sets of $`i`$ edges with $`l`$ in common, and $`\Delta`$ their symmetric difference. Then $`\lvert\mathbb{E}_1[\varsigma'_\Delta\mathsf{H}_{W_\Phi}\mathsf{H}_{W_{\Phi'}}]\rvert \le \mathrm{per}_\Phi\mathrm{per}_{\Phi'}P_{i,l}/G_{\Phi \cap \Phi'}`$, where

```math
P_{i,l} = \frac{1}{i!\,(i-l)!}\sum_{r=0}^{l}r!\binom ir^2(2i-2r)!\ \Xi_{2i-2l,\,l-r}(\delta\mathsf{d})^{l-r}, \qquad P_{i,0} = \binom{2i}{i}.
```

*Proof.* Expand the product by T2, with $`\lVert f_r\rVert \le (\mathrm{per}_\Phi\mathrm{per}_{\Phi'})^{1/2}/i!`$, and apply T4 with $`o = 2i - 2l`$. Terms with $`r \gt l`$ vanish. By T2 and T3, $`\lVert W_\Delta\rVert \le \lVert W_{\Phi \setminus \Phi'}\rVert\lVert W_{\Phi' \setminus \Phi}\rVert \le (\mathrm{per}_\Phi\mathrm{per}_{\Phi'})^{1/2}/((i-l)!G_{\Phi \cap \Phi'})`$. $`\square`$

Fix a cycle $`\Phi`$ and let $`\Phi'`$ share $`l`$ edges with it, $`0 \lt l \lt i`$. The common edges form $`k`$ arcs, and $`\Phi'`$ joins their ends by $`k`$ new paths. A *pattern* names the common edges, the ends that are joined (in one of $`(k-1)!2^{k-1}`$ ways) and the lengths, which sum to $`i - l`$. No new single edge lies on $`\Phi`$. By Lemma 3, $`\hat G_{\Phi' \setminus \Phi}`$ sums to at most $`\delta^{n_1}\xi^{n_2}`$ over the $`\Phi'`$ of a pattern with $`n_1`$ single edges and $`n_2`$ longer paths. The table counts the patterns.<sup>[computed](../../code/calc/bounds/squares-quadratic-leak.py)</sup>

| $`i`$ | $`(l, n_1, n_2)`$: number of patterns |
|-|-|
| 3 | (1,0,1): 3 |
| 4 | (1,0,1): 4; (2,0,1): 4; (2,2,0): 2 |
| 6 | (1,0,1): 6; (2,0,1): 6; (2,0,2): 18; (2,1,1): 30; (3,0,1): 6; (3,1,1): 36; (3,3,0): 8; (4,0,1): 6; (4,2,0): 9 |

Let $`S_i`$ be $`P_{i,i}\mathsf{d}^{-i}`$ plus the sum of $`P_{i,l}\delta^{n_1}\xi^{n_2}\mathsf{d}^{-l}`$ over the patterns.

**Lemma 5.** For the $`i`$ of Lemma 3, the divergence is at least $`\frac{\kappa\alpha^i\mathsf{c}}{2\ell_{2i}(P_{i,0}\mathsf{c} + S_i + \mathsf{d}^{-i})}`$.

*Proof.* Let $`\psi = \sum_\Phi\varsigma_\Phi\mathsf{H}_{W_\Phi}\hat G_\Phi/\mathrm{per}_\Phi`$ over the cycles of $`i`$ edges in the subgraph, of degree $`2i`$. T4 gives $`\mathbb{E}_1\psi = \alpha^{i/2}\mathsf{c}_i`$, and T2 gives $`\mathbb{E}_0Z\psi = 0`$. Characters are orthogonal and $`\mathrm{per}_\Phi \ge G_\Phi \ge \mathsf{d}^i\hat G_\Phi`$, so $`\mathbb{E}_0\psi^2 = \sum\hat G_\Phi^2/\mathrm{per}_\Phi \le \mathsf{d}^{-i}\mathsf{c}_i`$. By Lemma 4 a pair adds at most $`\hat G_\Phi\hat G_{\Phi' \setminus \Phi}P_{i,l}\mathsf{d}^{-l}`$ to $`\mathbb{E}_1\psi^2`$, which is thus at most $`\mathsf{c}_i(P_{i,0}\mathsf{c}_i + S_i)`$. Lemma 1 gives the bound at $`\mathsf{c}_i`$, and it grows with $`\mathsf{c}_i`$. $`\square`$

## 6. The constants and the corollary

*Proof of the theorem.* Lower each power of $`\alpha`$ to $`\alpha^6`$. The table gives the bounds of Lemmas 2 and 5 over $`\kappa\alpha^6`$, as logarithms to base 2, rounded down.<sup>[computed](../../code/calc/bounds/squares-quadratic-leak.py)</sup>

| $`\mathsf{d}`$, $`\delta`$, $`\xi`$ | $`\mathsf{c}`$ over | $`S_3`$, $`S_4`$, $`S_6`$ under | Lemma 2 | Lemma 5 at $`i = 3, 4, 6`$ |
|-|-|-|-|-|
| 1, 1/9, 0.0535 | 0.0593 | 5.4; 51.8; 5,498 | −17.76; −17.71 | −8.24; −11.23; −17.99 |
| 1/4, 1/6, 0.0918 | 0.0488 | 87.9; 757.1; 153,518 | −23.42; −17.71 | −12.86; −15.67; −23.10 |

The second row gives the bound for $`K/m \ge 1/4`$, and the first for $`K/m \ge 1`$. For $`K/m \lt 1`$ take $`\mathsf{d} = K/m`$, with $`\delta`$ and $`\xi`$ of the first row. The reciprocal of each bound is a sum of terms, and each term times $`\mathsf{d}^6`$ is at most its value at 1. $`\square`$

*Proof of the corollary.* Take as labels $`\Lambda`$ and the public signs of the passes, and let $`F`$ sum over the runs that agree with them. Steps 1, 2 and 4 to 6 of Theorem 3, and the change for Theorem 4, count no nonces and hold for these labels, so only step 3 is new. Let $`\overline{\mathsf{pass}}_j`$ and $`\overline{\mathsf{fail}}_j`$ be the means over the run.

1. Given the hidden signs, the $`\varsigma'_e`$ are independent and uniform, and an attempt reads only those on its own edges. So the public signs of a failed attempt sum out to the constant $`\overline{\mathsf{fail}}_j`$. On each $`\Lambda`$, $`F`$ is thus a product over seeds, and $`\Psi`$ a sum.
2. The $`\lambda`$ passes of a seed are one pass of a nonce with $`\lambda K`$ coordinates on $`m`$ signs, whose rows are orthonormal since no two attempts share an edge. The seed's factor has the mass $`\prod\overline{\mathsf{pass}}_j\prod\overline{\mathsf{fail}}_j`$. A test that is exact at all shifts has a far smaller $`p_0`$, but $`Q`$ does not depend on $`p_0`$. So the normalized factor is the $`Q`$ of this nonce, and the seed's term of $`\Psi`$ has the mean $`\mathrm{KL}(Q \Vert \pi \otimes Q_{\varsigma,\mathbf{z}}) \ge D(\lambda)`$.
3. Hence $`\int\Psi d\tilde Q`$ is at least the sum, over seeds and $`\Lambda`$, of $`D(\lambda)\prod_{j \in \Lambda}\overline{\mathsf{pass}}_j\prod_{j \notin \Lambda}\overline{\mathsf{fail}}_j`$. In attempt $`j`$ this sum reads $`\overline{\mathsf{pass}}_jD^+ + \overline{\mathsf{fail}}_jD^-`$ with $`D^+ \ge D^- \ge 0`$, since $`D`$ does not decrease. Steps 2 and 3 there give $`\overline{\mathsf{pass}}_j + \overline{\mathsf{fail}}_j \ge 1 - \mathsf{tail}`$ and $`\overline{\mathsf{pass}}_j \ge p_1`$. So the sum is at least $`p_1D^+ + (1 - \mathsf{tail} - p_1)D^- \ge (1 - \mathsf{tail})(p_1D^+ + (1 - p_1)D^-)`$. Apply this to each attempt in turn. $`\square`$

## 7. Limits

- *Reach at the sizes of section 1.* At $`\lambda K/m = 0.28`$ and beyond, the largest bound comes from Theorem 2 on squares, and below that point the first bound of the theorem contributes less than $`0.13/N`$. The upshot is that the theorem adds at most $`5.9/N`$ to that count, and the corollary goes above 1.004 only for up to $`m/NK = 4`$ signs per coordinate of an attempt. Unaided Moulin, for its part, [spends 22](squares.md#which-noise-counts). As $`\lambda \ge 1`$ has probability at most $`Np_0`$, the left side is at most $`Jp_0D(N)`$. With the bounds of Lemmas 2 and 5 for $`D`$, no choice of $`\delta`$ and $`\xi`$ lifts it above 1.004 at six signs and $`p_0 = 1/2`$. A different $`\chi`$ gains a factor of less than 2.9, given that $`\mathsf{tail} \le 1`$, and no choice of $`\chi`$, $`p_0`$, $`\delta`$ and $`\xi`$ lifts the left side above 1.004 at ten signs. These figures rise with $`B^2`$. Fewer edges make room for a shorter $`Y`$, and a shorter $`Y`$ for a longer $`B`$.<sup>[computed](../../code/calc/bounds/squares-quadratic-leak.py)</sup>
- *Edges that feed several attempts (open).* A failure reweights the $`\varsigma'_e`$ of its edges. If a pass also reads them, there is no guarantee that they are independent and uniform, as Lemma 1 and T4 require. If the rows of a seed's attempts are jointly orthonormal, part of the bound survives. Since seeds are independent, $`\Psi`$ is still a sum over seeds. For a seed whose $`N`$ attempts all pass, no failure reweights its signs, which lets step 2 give its term a mean of at least $`D(N)`$, over a mass of at least $`p_1^N`$ by Jensen's inequality. Its other terms are divergences, hence nonnegative, and the other seeds have a mass of at least $`1 - J\mathsf{tail}`$. Summing over seeds yields $`(1 - J\mathsf{tail})(J/N)p_1^ND(N) \le L + \mathsf{slack}`$.<sup>proof</sup> The terms with a failure are unresolved.
- *Divergence versus test.* The polynomial $`\psi`$ takes the total as input, and Lemma 3.2 on squares carries its bound to all $`\Omega`$ with no test on shift and response. The bound is therefore confined to statistical proofs.
- *Class considered.* The class excludes public signs that are picked, shared or fixed, a $`p_0`$ that reads them, two edges joining the same pair of hidden signs, other seeds, and maps over a finite field.

## Credit

T1 appears as Theorem 9.21 in [O'Donnell, 2014](https://arxiv.org/abs/2105.10386). The setting, the reduction to one pass and the counting argument of Theorems 3 and 4 are borrowed from [the bound on squares](squares.md).
