# The bound survives on the integers, and for key parts drawn like ML-DSA keys

*This file extends [the bound for local Gaussian nonces](reject-gauss.md) to distributions that can be sampled. It keeps that file's model, notation and numbered steps, and records only the changes. The symbols $`g`$, $`h`$, $`r`$, $`s`$, $`v`$, $`y`$, $`\delta`$, $`\zeta`$, $`\theta`$, $`\xi`$, $`\psi`$, $`\Delta`$, $`P`$ and $`S`$ are local to this file.*

Real Gaussians cannot be sampled, and ML-DSA keys are uniform on a short interval. The cost of about $`\exp(0.15 \cdot T^{1.5})`$ attempts (an attempt being one nonce paired with one challenge) does not rely on the continuous model.

Here the bound is proved on the integers in two versions, one for key parts with discrete Gaussian coefficients and one for key parts distributed like an ML-DSA-65 key. Each is a bound on proofs. Consider $`T`$ signers, each of which draws its own discrete Gaussian piece of the nonce (the short part known to the signer that drew it). Let them run any test, local or joint, and suppose inputs are free. With all signers but one corrupt and the commitment opened, a key-free proof then needs the attempts of Table 1 for each pass.

No estimate of hardness enters the second proof. Because it fixes the distribution of each key part, the group's key is $`\sqrt{T}`$ times the width of a key of unmodified FIPS 204. Bounded parts that are narrower give smaller counts.

Both proofs start by adding real noise to the response. This cannot make a simulation worse, and it turns the response into a real vector with density bounded by a Gaussian. After that, one needs, at each response, a weight that favours the key parts under which that response is unlikely. The first proof puts this weight on a real centre from which the key part is drawn, and the second puts it on the key part itself.

## The model

Conditions 4 to 6 of the continuous model stay, with sums over integer responses in the place of integrals. So do condition 1, but for the matrix, and the independence in condition 2: all coefficients of all key parts and pieces are independent of each other and of $`\mathsf{pub}`$. Responses are read over the integers. In short, $`T`$ parties sign and all but one may be corrupt. The proof of security is key-free, so it must produce the honest party's accepted response without its key part. Inputs are free, so a corrupt party may pick any state it could hold after seeing the challenge. A *discrete Gaussian* of width $`s`$ gives the integer $`i`$ a chance proportional to $`\exp(-i^2/2s^2)`$. Three things change.

- The challenge matrix $`\mathbf{C}`$ has integer entries, and their squares sum to $`n\tau`$ exactly. It still stretches no vector by more than $`\tau`$.
- On polynomial $`m`$, party $`j`$'s piece has independent discrete Gaussian coefficients of width $`s_{jm} \ge 3`$, and $`\sum_j s_{jm}^2 \le \sigma_m^2`$. So a nonce narrower than $`\sigma_m`$ is covered too.
- Key parts have independent integer coefficients, of a kind that each theorem names.

When the commitment is opened, so that a pass reveals the responses on both $`\mathbf{s}_1`$ and $`\mathbf{s}_2`$, the total is $`\bar{n}`$ coefficients, 2,816 for ML-DSA-65. The theorems, like those of the continuous case, limit key-free proofs under free inputs and break no scheme.

| Attempts at least | $`T = 9`$ | $`T = 13`$ | $`T = 17`$ | Evidence |
|-|-|-|-|-|
| hard key parts, real Gaussian | 66 | 1,500 | 60,000 | Lean |
| hard key parts, discrete Gaussian | 44 | 740 | 20,000 | Lean |
| key parts uniform on $`[-4, 4]`$ | 40 | 580 | 12,000 | Lean |
| discrete Gaussian of the same deviation, 2.58 | 328 | 24,600 | 3,890,000 | computed |

**Table 1.** Error $`2^{-64}`$, opened commitment, width 24,500 on the $`\mathbf{s}_2`$ block, any distribution of challenges. The width on the $`\mathbf{s}_1`$ block is 124,000, except in the third row, which allows any width up to $`2^{19}`$. The last row is Theorem 1 at $`K = 8`$ and $`\varsigma = 0.7`$, with each polynomial's share of the shift as its weight. The widths are premises. The first two rows judge the hardness of key parts by [an estimate](reject-gauss.md#from-hard-key-parts-to-b_0).<sup>estimated</sup> All rows are also [computed](../../code/calc/bounds/reject-discrete.py).

## Noise on the response

Fix the data and a play in which $`j`$ is honest, and average over the other parties as in step 1 of the continuous proof. Now add independent real Gaussian noise of variance $`v_{jm} - s_{jm}^2`$ to each coefficient of the response, where

```math
v_{jm} = \max\Big(s_{jm}^2 + 9, \frac{8\sigma_m^2}{27T}\Big).
```

The same noise acts on $`F_\mathbf{u}`$, on $`G`$ and on the error's integrand. Minkowski's inequality keeps $`\lvert\sqrt{F_\mathbf{u}} - \sqrt{G}\rvert \le \sqrt{e_\mathbf{u}}`$, and all masses stay. Completing the square turns the noisy density of one coefficient into a real Gaussian of variance $`v = v_{jm}`$ times the ratio of $`\theta_{s'}(a)/s'`$ to $`\theta_s(0)/s`$. Here $`\theta_s(a) = \sum_i \exp(-(i - a)^2/2s^2)`$ is a sum over the integers, $`s = s_{jm}`$, and $`s'^2 = s^2(v - s^2)/v`$ is at least 4.5, since $`s \ge 3`$ and $`v - s^2 \ge 9`$. By Poisson summation that ratio is at most $`1 + 2^{-112}`$. So $`F_\mathbf{u}(\mathbf{z}) \le Me^{\bar{n}/2^{112}}\phi(\mathbf{z})e^{\langle\mathbf{a}, \mathbf{u}\rangle}`$, where $`\phi`$ is the Gaussian density of variances $`v_{jm}`$ and $`\mathbf{a}_m = \mathbf{C}^\top\mathbf{z}_m/v_{jm}`$.

The second entry of the maximum widens narrow pieces, which keeps all later corrections small whatever the split. It costs nothing. A widened piece has $`Tv_{jm}/\sigma_m^2 = 8/27 \lt 1/e`$, so $`\hat\alpha_{jm} \le \exp(\alpha'_{jm} - 1)`$ holds in both cases, for $`\hat\alpha_{jm} = Tv_{jm}/\sigma_m^2`$ and $`\alpha'_{jm} = T(s_{jm}^2 + 9)/\sigma_m^2`$. That is all step 6 needs, since the $`\alpha'_{jm}`$ have mean at most $`1 + 9T/\sigma_m^2`$ over the parties.

## Discrete Gaussian key parts

Let the key part have width $`\rho_{jm} \ge \rho_0`$. Choose $`\varsigma \ge 1/2`$ with $`2\varsigma^2 \le \rho_0^2`$ and $`14T\varsigma^2\tau^2 \le \sigma_m^2`$, and let condition 7 hold with $`\rho_{jm}^2 - \varsigma^2`$ in the place of $`\rho_{jm}^2`$. As before, $`\varepsilon`$ is the error, $`p`$ the chance of a pass and $`K \gt 0`$ a cut-off, which fixes $`L`$ and $`V`$, while the weights fix $`\Gamma`$. With $`r = e^{-2\pi^2\varsigma^2}`$, put

```math
x = \sqrt{\varepsilon}\big(1 + \sqrt{Ve^{2.1\bar{n}r}}\big), \qquad
\Delta = 13r\varsigma^2\sqrt{\frac{\bar{n}}{\rho_0^2 - \varsigma^2}}, \qquad
\xi = T(1.7n\tau\varsigma^2 + 7)\sum_m\sigma_m^{-2} + \frac{\bar{n}}{2^{112}}.
```

**Theorem 1.** If $`\Delta \lt K`$, $`x \lt 1`$ and $`0 \le \kappa \le \min(3/2, L(1 - \Delta/K)\sqrt{\Gamma T}b_0)`$, then $`p \le \big(e^{\xi - \kappa}/(1 - x)^2\big)^T`$.<sup>[Lean](../../lean/LowerBounds/Reject/Discrete/Main.lean)</sup>

**Draw the key in two steps.** Draw a real centre $`\bar{\mathbf{u}}`$ with Gaussian coefficients of variance $`\rho_{jm}^2 - \varsigma^2`$, and then an integer vector from the discrete Gaussian of width $`\varsigma`$ around $`\bar{\mathbf{u}}`$. Since $`\theta_\varsigma(a)`$ lies within a factor $`1 \pm 2.015r`$ of $`\varsigma\sqrt{2\pi}`$, this draw gives each integer vector at most $`e^{2.1\bar{n}r}`$ times its true chance. The condition $`2\varsigma^2 \le \rho_0^2`$ bounds the normalising sum $`\theta_\rho(0)`$ here. Let $`\chi^2 = \sum_i(\rho_{jm}^2 - \varsigma^2)a_i^2`$, the variance of $`\langle\mathbf{a}, \bar{\mathbf{u}}\rangle`$. Put the weight $`W`$ of step 2 on the centre, through the standard normal $`Y = -\langle\mathbf{a}, \bar{\mathbf{u}}\rangle/\chi`$. Cauchy and Schwarz then bound the weighted error with $`Ve^{2.1\bar{n}r}`$ in the place of $`V`$.

**The integer step moves little.** For one coefficient, the mean of $`e^{\zeta u}`$ around the centre $`\bar{u}`$ is $`e^{\zeta\bar{u} + \zeta^2\varsigma^2/2}\theta_\varsigma(\bar{u} + \zeta\varsigma^2)/\theta_\varsigma(\bar{u})`$. Term $`i`$ of Poisson's series moves at rate $`2\pi i`$ with the centre, which bounds the last ratio by $`e^{13r\varsigma^2\lvert\zeta\rvert}`$. Take $`\zeta = a_i/2`$, multiply over coefficients, and use $`\sum\lvert a_i\rvert \le \chi\sqrt{\bar{n}/(\rho_0^2 - \varsigma^2)}`$. Where $`W \gt 0`$ we have $`Y \gt K`$, so the mean of $`e^{\langle\mathbf{a}, \mathbf{u}\rangle/2}`$ is at most $`\exp(-\chi(1 - \Delta/K)Y/2 + \varsigma^2\lVert\mathbf{a}\rVert^2/8)`$.

**The rest.** Step 3 applies with $`L(1 - \Delta/K)`$ for $`L`$. Hölder's inequality with exponents $`2/\kappa`$ and $`2/(2 - \kappa)`$ separates $`\chi^{-\kappa}`$ from $`e^{\varsigma^2\lVert\mathbf{a}\rVert^2/4}`$. Step 4 bounds the first, with $`\rho_{jm}^2 - \varsigma^2`$ and $`v_{jm}`$ as the variances of key part and piece, and an eigenbasis bounds the second by $`\exp(\sum_m n\tau\varsigma^2/2v_{jm})`$, which the widening bounds by the first part of $`\xi`$. The conditions $`14T\varsigma^2\tau^2 \le \sigma_m^2`$ and $`\kappa \le 3/2`$ and the exact sum $`n\tau`$ keep this product finite and small. Steps 5 and 6 end the proof, and the 9 added to each variance gives the term with 7, which is $`9\kappa/2 \le 6.75`$ rounded up. $`\square`$

For the second row of Table 1 each party's key part has one width on each block. We ask that both are at least 1.41 and that the two form a hard pair by the estimate of hardness.<sup>estimated</sup> We take $`\varsigma = 0.7`$ and $`K = 7.9`$. Then $`r = 6.3 \cdot 10^{-5}`$, $`e^{2.1\bar{n}r} = 1.45`$ and $`\Delta = 0.017`$. The line that supports the hard pairs at $`(\rho_2, \rho_1) = (1.41, 6.3)`$ forces $`\rho_2 \ge 1.63`$ when $`\rho_1 \le 5`$, and $`\rho_2 \ge 2.56`$ when $`\rho_1 \le 2.5`$. With the range $`\rho_1 \ge 5`$ this makes three cases, and they give $`b_0 \ge 0.01853`$, against 0.02028 on the reals. Nearly all of the loss is the 0.49 taken from $`1.41^2`$. The power $`T^{1.5}`$ holds up to $`T = 106`$, where $`\kappa`$ reaches $`3/2`$.<sup>[computed](../../code/calc/bounds/reject-discrete.py)</sup>

## Key parts drawn like ML-DSA keys

A bounded key has no Gaussian centre, so we tilt it directly. Let $`\mathcal{M}(\zeta) = \mathbb{E}e^{\zeta u}`$ for one coefficient. Say that its distribution *tilts well* with constants $`\rho`$ and $`\delta`$ if some function $`g`$ satisfies, for all real $`\zeta`$ and $`h`$,

```math
\mathcal{M}(\zeta + h) \le \mathcal{M}(\zeta)e^{hg(\zeta) + \rho^2h^2/2}, \qquad \zeta g(\zeta) \ge \max\big(0, \rho^2\zeta^2 - \delta\rho^4\zeta^4\big).
```

One may read $`g(\zeta)`$ as the mean after reweighting by $`e^{\zeta u}`$, although the definition requires only some function satisfying the two inequalities. Under that reading, the first inequality holds when no such reweighting pushes the variance above $`\rho^2`$, and the second states that this mean agrees with a Gaussian's up to a cubic term.

**Lemma.** A uniform value on $`[-4, 4]`$ tilts well with $`\rho^2 = 20/3`$ and $`\delta = 0.205`$.<sup>[Lean](../../lean/LowerBounds/Reject/Discrete/Main.lean)</sup> It is $`u_1 + 3u_2`$ for independent uniform $`u_1, u_2`$ on $`\{-1, 0, 1\}`$. For these, the second derivative of $`\ln\mathcal{M}`$ is $`(2\cosh\zeta + 4)/(1 + 2\cosh\zeta)^2`$, which lies between $`2/3 - \zeta^2/3`$ and $`2/3`$. Integrate, and add the two parts.

Let all coefficients on polynomial $`m`$ tilt well with $`\rho_m`$ and $`\delta`$. Put $`B_m = n\tau\rho_m^2/\sigma_m^2`$, take weights $`w_m \gt 0`$ that sum to 1, with $`2\tau w_m \lt n`$ and $`b_0^2 \le \prod_m(B_m/w_m)^{w_m}`$, and assume that each column of $`\mathbf{C}`$ has squared length at most $`\tau`$ and that $`57T\rho_m^2\tau^2 \le \sigma_m^2`$. In this part $`K`$ is the size of the tilt in deviations, and $`x`$ changes with it. Put $`x = \sqrt{\varepsilon}(1 + e^{K^2/2})`$ and

```math
U = e^{-\kappa + \frac{9}{32}\kappa(1/\Gamma - 1) + 3T\sum_m\sigma_m^{-2}}
+ \frac{4.67\delta K^3}{n}\sum_mw_m^2\sqrt{\frac{27T B_m}{8w_m}}
+ \big(e^{0.87T\sum_m B_m} - 1\big).
```

**Theorem 2.** If $`x \lt 1`$ and $`0 \lt \kappa \le \min(2/3, K\Gamma\sqrt{T}b_0)`$, then $`p \le \big(Ue^{\bar{n}/2^{112}}/(1 - x)^2\big)^T`$.<sup>[Lean](../../lean/LowerBounds/Reject/Discrete/Main.lean)</sup>

**The weight.** Let $`\psi_m^2 = n\tau\rho_m^2/(v_{jm}w_m)`$, and scale the coefficients to $`\hat{a}_i = \rho_ma_i/\psi_m`$, so that polynomial $`m`$ holds the share $`w_m`$ of $`Q = \sum\hat{a}_i^2`$ on average and $`\mathbb{E}Q = 1`$. This spreads the tilt over all polynomials, however the variance was split. Put $`\tilde\chi^2 = \max(Q, 3/4)`$, $`\zeta_i = K\hat{a}_i/(\rho_m\tilde\chi)`$ and $`W = \prod_ie^{-\zeta_iu_i}/\mathcal{M}(-\zeta_i)`$. Then $`\mathbb{E}W = 1`$. The first inequality at $`h = \pm\zeta_i`$ gives $`\mathcal{M}(-2\zeta_i) \le \mathcal{M}(-\zeta_i)^2e^{\rho^2\zeta_i^2}`$, so $`\mathbb{E}W^2 \le e^{K^2}`$.

**What is kept at one response.** The first inequality at $`h = a_i/2`$ gives $`(\mathbb{E}[We^{\langle\mathbf{a}, \mathbf{u}\rangle/2}])^2 \le ye^{S/4}`$, with $`S = \sum\rho^2a_i^2`$ and $`y = \exp(\sum a_ig(-\zeta_i))`$. The second gives $`y \le 1`$ and $`y \le e^{A' - A}`$, for $`A = (K/\tilde\chi)P`$ with $`P = \sum\psi_m\hat{a}_i^2`$, and $`A' = \delta(K/\tilde\chi)^3\sum\psi_m\hat{a}_i^4`$. Hence $`ye^{S/4} \le e^{-A} + A' + (e^{S/4} - 1)`$, the three terms of $`U`$.

**The means.** Step 3 gives $`e^{-A} \le e^{-\kappa}(\kappa/K)^\kappa P^{-\kappa}\tilde\chi^\kappa`$, and Hölder's inequality with weights $`\kappa`$, $`\kappa/2`$ and $`1 - 3\kappa/2`$ bounds the mean of $`P^{-\kappa}\tilde\chi^\kappa`$ by $`(\mathbb{E}P^{-1})^\kappa(\mathbb{E}\tilde\chi^2)^{\kappa/2}`$. Step 4 gives $`\mathbb{E}P^{-1} \le 1/(\Gamma\prod\psi_m^{w_m})`$ and $`\mathbb{E}Q^{-1} \le 1/\Gamma`$. So $`\Gamma`$ stands where Theorem 1 has $`\sqrt{\Gamma}`$, since $`\mathbb{E}P^{-1}`$ is raised to $`\kappa`$. From $`(3/4 - Q)^+ \le \frac{9}{16}(Q + 1/Q - 2)`$ we get $`\mathbb{E}\tilde\chi^2 \le 1 + \frac{9}{16}(1/\Gamma - 1)`$. Each $`\hat{a}_i`$ is normal of variance at most $`w_m/n`$, its fourth moment is 3 times the squared variance (Lean uses 3.03), and $`\tilde\chi^{-3} \le 1.54`$. The widening bounds $`\psi_m^2`$ by $`27T B_m/8w_m`$, which settles $`A'`$ and $`e^{S/4}`$.

**All splits.** Since $`\prod_m\psi_m^{w_m} \ge b_0\sqrt{T}\prod_m\hat\alpha_{jm}^{-w_m/2}`$, the main term of party $`j`$ carries the factor $`\prod_m\hat\alpha_{jm}^{\kappa w_m/2}`$. It is at most $`\sum_mw_m(1 + \frac{\kappa}{2}(\alpha'_{jm} - 1))`$, also for a widened piece, since $`(8/27)^{\kappa/2} \le 1 - \kappa/2`$ when $`\kappa \le 2/3`$. This is linear in the variances, so the shares kept have mean at most $`U`$ over the parties, and their product is at most $`U^T`$. Step 5 ends the proof. $`\square`$

The third row of Table 1 uses $`K = 5.8`$, at which $`x = 0.0047`$. It puts weight $`1/200`$ on the $`\mathbf{s}_1`$ block, spread evenly over its polynomials, and the remaining weight on the $`\mathbf{s}_2`$ block. This gives $`b_0 = 0.02891`$ and an exponent of about $`4.7 \cdot T^{1.5}b_0`$, valid up to roughly $`T = 18`$, where $`\kappa`$ reaches $`2/3`$. For larger $`T`$, taking the best $`K`$ for each $`T`$, the bound gives about $`e^{0.57T}`$ up to $`T = 50`$ and weakens after that. Since the bound comes from the $`\mathbf{s}_2`$ block, its width matters. With $`K`$ and weight chosen as the best on a grid, the counts are roughly 30, 340 and 5,700 at width 27,000, and roughly 21, 200 and 2,500 at width 30,000.<sup>[computed](../../code/calc/bounds/reject-discrete.py)</sup>

The $`\mathbf{s}_1`$ block can be left out. Its states average out, and six polynomials at equal weights give the same three counts.<sup>[computed](../../code/calc/bounds/reject-discrete.py)</sup> Hence the third row holds for any nonce on $`\mathbf{s}_1`$, a box included, and also when a wide piece wraps modulo $`q`$.

For a tilt by $`K`$ deviations, $`\mathbb{E}W^2`$ is close to $`e^{K^2}`$, whereas for a cut at $`K`$ it is about $`e^{K^2/2}`$. This reduces $`K`$ by a factor of roughly $`\sqrt{2}`$, from 8 to 5.8. The main term then has the constant $`K\Gamma = 5.4`$, and the other terms of $`U`$ and the factor $`(1 - x)^2`$ bring it down to 4.7. The size of this loss can be gauged from the last row of Table 1. At that row's width of 124,000 on the $`\mathbf{s}_1`$ block, the third row gives 45, 706 and 16,400 with the grid's best $`K`$ and weight.<sup>[computed](../../code/calc/bounds/reject-discrete.py)</sup>

## How tight, and what is left out

The cut test of the continuous file works on the integers. Its moments are at most the continuous ones whenever $`\mathcal{M}(\zeta) \le e^{\rho^2\zeta^2/2}`$, since the exponential of a square is a Gaussian mean of exponentials of linear forms. With equal pieces and discrete Gaussian key parts at the hard pair $`(1.41, 6.3)`$ it passes at least once in 250, 15,200 and 1,950,000 attempts at $`T = 9`$, 13 and 17, and for stock key parts, at the widest budget of $`2^{19}`$ on $`\mathbf{s}_1`$, once in 7,400 at $`T = 9`$, for every challenge. With checked inputs, at the same hard pair, a joint test passes at least once in 5, 11 and 22 attempts, and with key parts equal to 0 every attempt may pass. For stock key parts the joint test passes at least once in 11, 31 and 90 attempts, so the third row needs free inputs too.<sup>[Lean](../../lean/LowerBounds/Reject/Discrete/Witness/Mldsa.lean)</sup> Under half of the gap between 40 and 7,400, in the exponent, is the worst challenge: on 100 random ones the cut passes once in 760 attempts or fewer.<sup>[computed](../../code/calc/bounds/reject-discrete.py)</sup>

The following cases are not covered.

- Nonces on balls or boxes, and pieces narrower than 3, make up a separate class. Boxes are treated in [the case of no error](reject.md), and real pieces of any distribution in [a further file](any-law.md).
- With a hidden commitment, only the five $`\mathbf{s}_1`$ polynomials are revealed, and the counts there are much smaller.
- The second row does not cover hard pairs with a width below 1.41, or with several widths on one block.
- Each interval other than $`[-4, 4]`$ needs constants $`\rho`$ and $`\delta`$ specific to it. Independent values that tilt well have a sum that tilts well: the functions $`\mathcal{M}`$ multiply, so $`g`$, $`\rho^2`$ and $`\delta\rho^4`$ add. Lean proves only the case of the lemma.
- The Gaussian bounds for checked inputs, and for local tests under honest play, are proved only on the reals. [Theorem 2 on any distribution](any-law.md#2-the-envelope-with-an-error) also holds on the integers, but gives no count.
- As in the continuous case, the model does not cover steered challenges or keys screened at generation.

## What Lean covers

[The statement](../../lean/LowerBounds/Reject/Discrete/Statement.lean) formalises the model as written. Both theorems, the lemma, the six counts and [five examples](../../lean/LowerBounds/Reject/Discrete/Witness/Mldsa.lean) from the section above are proved: the local cut and the joint test, each on both kinds of key part, and key parts equal to 0. The theorems are proved for all splits of the variance among parties and polynomials, and the examples at equal pieces. The widths are hypotheses, as is the line of hard pairs for the second row.
