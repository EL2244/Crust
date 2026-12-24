# Pingo: how often key checks fail

We bound here the factor $`\eta_{\rm chk}`$ through which failed key checks enter the adaptive theorems on Pingo with keys on a ramp. For every one of Pingo's ten parameter sets the factor is at most 1.012 (a loss of no more than 0.017 bit). The probability that a fresh key fails its check is at most 0.67%. We work in the model of [section 1 of the file on adaptive keys](pingo-adaptive-keys.md#1-the-model), with the key and its check taken from [section 4 of the specification](../specs/pingo.md#4-the-key).

When corruption is adaptive, a party may fail its key check in view and later be corrupted, after which the adversary signs on its behalf. [The lemma on keys](pingo-adaptive-keys.md#2-the-lemma) covers this case through the factor $`\eta_{\rm chk}`$. At worst the factor equals $`n_f`$, the number of sets of at most $`f`$ parties, which comes to 20.8 bits at 17 of 25. The bound given here is for the check as specified and for Pingo's ten parameter sets with keys on a ramp. It assumes dealerless key generation and that no run of key generation is cloned.

The numbers in Lemmas 3 and 4 come from sums that [the script](../code/calc/variants/pingo_check_factor.py) evaluates in double precision. Section 7 explains how the script keeps rounding under control and which parts Lean verifies. We use the notation of the specification and of [the file on keys](pingo-keys.md#1-seeds-pieces-rests-and-the-key-check).

## 1. The theorem

Fix a parameter set, as Tables 1 and 2 of the specification give it. Draw all $`n_V = \binom{N}{g} + \binom{N}{s}`$ pieces and noises by Sample, from independent uniform strings. A party *fails* if a draw that it holds fails, or if (K1), (K2) or (K3) refuses its rest in some set of $`T'`$ parties. This is test (G5). Let $`\Phi`$ be the set of parties that fail, $`W = \sum_{1 \le j \le f}\binom{\lvert\Phi\rvert}{j}`$ and $`\eta_{\rm chk} = (1 + 2^{-184})(1 + \mathbb{E}W)`$.

**Theorem.** For each parameter set, $`\eta_{\rm chk}`$ and $`\Pr[\Phi \ne \emptyset]`$ are at most the values in the last two columns of Table 1. The same holds with the tests of [Shape as the proof prints it](pingo-fixed.md#3-the-programs) in place of (K1) to (K3).<sup>[proof](#6-proof-of-the-theorem); figures [computed](../code/calc/variants/pingo_check_factor.py)</sup>

**Table 1.** The constants of Lemmas 1 to 4 and the bounds, rounded up.<sup>[computed](../code/calc/variants/pingo_check_factor.py)</sup>

| $`T`$ of $`N`$; $`T'`$ | $`\beta^\ast`$; $`\lambda`$ | $`p`$ | largest $`r`$ | $`p_1`$; $`p_2`$; $`p_3`$ | a key fails | $`\eta_{\rm chk}`$; bits |
|-|-|-|-|-|-|-|
| 5 of 5; 3 | 133,444; 12.58 | $`1.23 \cdot 10^{-4}`$ | 0.573 | $`7.4 \cdot 10^{-4}`$; $`4.8 \cdot 10^{-5}`$ | 0.37% | 1.005; 0.007 |
| 5 of 7; 3 | 37,547; 10.52 | $`2.62 \cdot 10^{-5}`$ | 0.564 | $`4.0 \cdot 10^{-4}`$; $`2.6 \cdot 10^{-5}`$ | 0.28% | 1.004; 0.005 |
| 5 of 7; 5 | 47,349; 11.59 | $`4.04 \cdot 10^{-5}`$ | 0.519 | $`6.1 \cdot 10^{-4}`$; $`4.3 \cdot 10^{-5}`$ | 0.43% | 1.006; 0.008 |
| 5 of 9; 3 | 10,624; 9.94 | $`8.20 \cdot 10^{-6}`$ | 0.562 | $`2.3 \cdot 10^{-4}`$; $`1.4 \cdot 10^{-5}`$ | 0.21% | 1.003; 0.004 |
| 7 of 10; 4 | 10,773; 9.23 | $`7.95 \cdot 10^{-6}`$ | 0.539 | $`6.7 \cdot 10^{-4}`$; $`5.0 \cdot 10^{-5}`$; $`2.2 \cdot 10^{-5}`$ | 0.67% | 1.012; 0.017 |
| 7 of 10; 7 | 77,815; 12.01 | $`3.61 \cdot 10^{-6}`$ | 0.430 | $`3.1 \cdot 10^{-4}`$; $`1.2 \cdot 10^{-5}`$; $`3.0 \cdot 10^{-6}`$ | 0.31% | 1.004; 0.006 |
| 9 of 13; 7 | 9,643; 8.35 | $`1.56 \cdot 10^{-7}`$ | 0.378 | $`1.5 \cdot 10^{-4}`$; $`1.6 \cdot 10^{-6}`$; $`1.6 \cdot 10^{-7}`$ | 0.19% | 1.003; 0.004 |
| 9 of 13; 9 | 33,213; 9.59 | $`4.00 \cdot 10^{-7}`$ | 0.351 | $`2.0 \cdot 10^{-4}`$; $`3.5 \cdot 10^{-6}`$; $`5.2 \cdot 10^{-7}`$ | 0.26% | 1.004; 0.005 |
| 13 of 19; 13 | 9,865; 8.51 | $`4.82 \cdot 10^{-9}`$ | 0.257 | $`9.0 \cdot 10^{-5}`$; $`4.4 \cdot 10^{-7}`$; $`2.3 \cdot 10^{-8}`$ | 0.18% | 1.003; 0.004 |
| 17 of 25; 17 | 4,183; 8.23 | $`5.68 \cdot 10^{-11}`$ | 0.205 | $`4.2 \cdot 10^{-5}`$; $`6.9 \cdot 10^{-8}`$; $`1.4 \cdot 10^{-9}`$ | 0.11% | 1.004; 0.006 |

The factor appears in, among others, [the adaptive theorem](pingo-adaptive.md#6-the-theorem), [Lemma 1 and Theorem 2 on the default form](glaze-bound-late.md#3-the-full-form-under-falls) of the specification, [Theorem 2 on quantum queries](pingo-quantum.md#2-the-theorems) together with [its form with no database](pingo-quantum-database.md#4-under-falls), [Theorems 4 and 5 under cloning](resets-lift-glaze.md#21-the-game-and-the-theorems), [two more quantum bounds for the default form](pingo-default-quantum.md#1-games-and-theorems), and the bounds without a guess [for strong forgery](pingo-strong.md#2-the-theorems) and [beside committees that the adversary holds](second-committees-pingo-glaze.md#counts-and-the-theorem). Each of them splits the win by a set of parties that fail test (G5) on new, uniform strings.

When cloning is allowed, a further factor, denoted $`n_{\rm E}`$ in those theorems, comes from parties that are hit in key generation and fail. For 17 of 25 this factor is 15.3 bits when 16 parties are hit, and 20.3 bits when all parties but one are.<sup>[computed](../code/calc/security/resets-lift-glaze-pingo-falls.py)</sup> Since [the raised parameter sets](pingo-adaptive.md#7-numbers-and-costs) differ only in level and chain, Table 1 also covers them. For static corruption and no cloned run, the honest checks in game $`(r)`$ of the static lemma on keys succeed with probability no less than 99.3%, up to the term in [its claim K9](pingo-keys.md#3-the-model-and-the-lemma).

The proof goes through four lemmas. By Lemma 1, a failed check implies an event $`\mathcal{F}`$ on real vectors. Lemma 2 bounds the chance that several rests fail by the probability of $`\mathcal{F}`$ for normal vectors. According to Lemma 3, one normal vector lies in $`\mathcal{F}`$ with probability at most $`p`$. Lemma 4 handles two or three correlated vectors lying in $`\mathcal{F}`$ together, by means of a Gaussian Hölder inequality.

## 2. From Shape to real vectors

Let $`\zeta_k = e^{i\pi(2k + 1)/256}`$ for $`k \lt 128`$, one root of each conjugate pair. Means, deviations and root mean squares (rms) run over these $`k`$. For $`\mathbf{y} \in \mathbb{R}^{2816}`$ with polynomials $`y_j`$ put $`h_k(\mathbf{y})^2 = \mathcal{G}\sum_j\lvert y_j(\zeta_k)\rvert^2/V_{(j)}`$, where $`\mathcal{G} = \varpi^2/(1 - \omega^2)`$ and $`V_{(j)}`$ is $`V_1`$ or $`V_2`$, by the part of $`y_j`$. Each $`h_k`$ is a Euclidean seminorm, and $`\mathrm{rms}\,h(\mathbf{y})^2 = \mathcal{G}\sum_j\lVert y_j\rVert^2/V_{(j)}`$. Put $`\Psi(v) = 49\,\mathrm{mean}(v) + 44.76\,\mathrm{sd}(v)`$ and $`n_k(\mathbf{y}) = \max(h_k(\mathbf{y}), 2^{-10}\varpi)`$. For the number $`\lambda`$ of the parameter set, which section 3 defines, put

```math
a_k = n_k(\mathbf{y}) + 82, \qquad \mathcal{S}(\mathbf{y}) = \Psi(a^2) + 89.52\,\lambda\max_k a_k, \qquad \mathcal{L} = \tilde{B}^2 - 14\lambda\tilde{B} - 556\lambda^2,
```

and let $`\mathcal{F}`$ be the set of all $`\mathbf{y}`$ with $`\mathcal{S}(\mathbf{y}) \gt \mathcal{L}`$.

**Lemma 1 (margin).** Let $`\mathbf{x} = \hat{\mathbf{x}}/D`$ be a rest, and let $`\mathbf{y} \notin \mathcal{F}`$ have $`\mathrm{rms}\,h(\mathbf{x} - \mathbf{y}) \le \lambda - 7.99`$. Then (K2) and (K3) pass on $`\hat{\mathbf{x}}`$.<sup>proof; sizes [computed](../code/calc/variants/pingo_check_factor.py)</sup>

*Proof. The goal.* From $`\Psi(a^2) \le \tilde{B}^2`$ we get $`\mathrm{rms}\,h(\mathbf{x}) \le \tilde{B}/7 + \lambda`$. So the constant coefficient of $`\Gamma`$ is under $`2^{-10}`$, and each $`h_k(\mathbf{x})`$ is under $`2^{20}`$, for all parameter sets. As in [Lemma I](pingo-fixed.md#3-the-programs), the value $`\mathsf{G}_k + 512`$ of line 3 then exceeds $`2^{120}\Gamma(\zeta_k)`$ by less than $`2^{10}`$, and the scale there exceeds $`\mathcal{G} \gt 2^{45}`$ by at most 1. Hence $`g_k = 2^{-32}\mathrm{goal}_k`$ lies in $`[n_k(\mathbf{x}), n_k(\mathbf{x}) + 10^{-6}]`$.

*The rounding.* The element with the values $`g_k`$ has the coefficients $`c_t = \sum_kg_k\cos(\pi(2k + 1)t/256)/128`$. Line 4 first rounds them, with errors $`\lvert\epsilon_t\rvert \le 1/2 + 2^{-100}`$. At the roots the errors are $`E_k = \epsilon_0 + 2\sum_{t \ge 1}\epsilon_t\cos(\pi(2k + 1)t/256)`$. Their mean is $`\epsilon_0`$, and their mean square is $`\epsilon_0^2 + 2\sum_{t \ge 1}\epsilon_t^2`$, so $`\mathrm{rms}\,E \lt 7.985`$. An odd factor permutes the values $`\lvert\cos(\pi t/256)\rvert`$ for $`1 \le t \le 127`$, so $`\lvert E_k\rvert \le (1/2 + 2^{-100})\cot(\pi/512) \lt 81.5`$. The shift of $`\kappa_0`$ is the integer $`\Delta = \lfloor\max_k(-E_k) + 1 + \theta\rfloor`$ with $`\lvert\theta\rvert \lt 2^{-31}`$, and $`\max_k(-E_k) \ge -\epsilon_0`$. So $`0 \le \Delta \le 82`$, and $`\kappa(\zeta_k) = b_k + \varepsilon_k`$ for $`b_k = n_k(\mathbf{y}) + \Delta`$, with $`\mathrm{rms}\,\varepsilon \le \lambda`$, since $`\lvert n_k(\mathbf{x}) - n_k(\mathbf{y})\rvert \le h_k(\mathbf{x} - \mathbf{y})`$.

*The test.* By Parseval's identity (K3) says $`\Psi(\kappa^2) \le \tilde{B}^2`$. The value $`\Psi((n + \Delta)^2)`$ does not decrease in $`\Delta \ge 0`$. The mean grows, and the variance of $`n^2 + 2\Delta n`$ has the derivative $`4\,\mathrm{cov}(n^2 + 2\Delta n, n) \ge 0`$, since both terms grow with $`n \ge 0`$. So $`\Psi(b^2) \le \Psi(a^2)`$, $`\mathrm{rms}\,b \le \tilde{B}/7`$ and $`\max b \le \max a`$. The mean of $`\kappa^2`$ exceeds that of $`b^2`$ by at most $`2\lambda\tilde{B}/7 + \lambda^2`$. The deviation grows by at most $`\mathrm{rms}((2b + \varepsilon)\varepsilon) \le (2\max a + \sqrt{128}\,\lambda)\lambda`$. With $`49 + 44.76\sqrt{128} \lt 556`$ this gives $`\Psi(\kappa^2) \le \mathcal{S}(\mathbf{y}) + 14\lambda\tilde{B} + 556\lambda^2 \le \tilde{B}^2`$. Then each coefficient of $`\kappa`$ is at most $`\tilde{B}/7 \lt 2^{18}`$ in size, which is (K2). $`\square`$

## 3. From integer draws to normal ones

In this section and the next two, pieces and noises are *exact*: independent discrete Gaussians on the integers, in steps of $`2^{-10}`$, at the variances of the parameter set. By [ShareAndRest](../specs/rime-wider.md#5-shares-rests-and-the-key-check) the rest of $`i`$ in $`A`$ lies within $`1/2D`$, in each coefficient, of the weighted sum $`\mathbf{y}^{(i, A)}`$ that gives a piece of $`i`$ with $`m`$ holders in $`A`$ the weight $`1/m - 2^{-20}w_m`$ and the noise of a group $`G \ni i`$ the weight $`-2^{-20}\beta_{\lvert G \cap A\rvert - 1}`$. No weight passes 1 in size. For the integer variances $`\sigma_{\rm pc}^2`$ of a piece and $`\sigma_{\rm ns}^2`$ of a noise in one part, a coefficient of this sum has the variance

```math
\varsigma^2 = 2^{-20}\sigma_{\rm pc}^2\sum_m\binom{T' - 1}{m - 1}\binom{N - T'}{g - m}\big(1/m - 2^{-20}w_m\big)^2 + 2^{-20}\sigma_{\rm ns}^2\sum_a\binom{T' - 1}{a}\binom{N - T'}{s - 1 - a}\big(2^{-20}\beta_a\big)^2,
```

the same for all parties and sets. Its values in the two parts are $`\varsigma_1^2`$ and $`\varsigma_2^2`$.

Let $`\ell^\ast = \min(f, 3)`$. Take $`\ell \le \ell^\ast`$ *named* parties $`i`$, each with a set $`A_i \ni i`$. For each parameter set, each named party has a group $`G_i`$ that holds no other named party and has $`0 \lt \beta_{\lvert G_i \cap A_i\rvert - 1} \le \beta^\ast`$, for the $`\beta^\ast`$ of Table 1 and all choices of the sets. Put $`\tau = 2^{-30}\beta^\ast`$ and

```math
\lambda = 7.99 + \sqrt{256\,\mathcal{G}\,(5/V_1 + 6/V_2)}\,\big(1/2D + \sqrt{1.2}\,\tau\big) .
```

The *normal rests* $`\mathbf{u}_i`$ are the vectors $`\mathbf{y}^{(i, A_i)}`$ on real normal pieces and noises of the same variances, each plus a vector $`\pmb{\xi}_i`$ of its own with independent normal coefficients of deviation $`\tau`$.

**Lemma 2 (normal rests).** The chance that (K2) or (K3) refuses each of the $`\ell`$ rests is at most $`(1 + 2^{-14})(1 - 2^{-16})^{-\ell}\Pr[\mathbf{u}_i \in \mathcal{F} \text{ for all } i]`$.<sup>proof; groups and variances [computed](../code/calc/variants/pingo_check_factor.py)</sup>

*Proof.* By Chernoff's bound the squares of each part of $`\pmb{\xi}_i`$ sum to at most 1.2 times their mean, except with chance $`(1.2e^{-0.2})^{640} + (1.2e^{-0.2})^{768} \lt 2^{-16}`$. For such a vector, $`\mathrm{rms}\,h(\mathbf{x} - \mathbf{y} - \pmb{\xi}) \le \lambda - 7.99`$. So if a rest is refused, Lemma 1 puts $`\mathbf{y} + \pmb{\xi}`$ in $`\mathcal{F}`$ with chance $`1 - 2^{-16}`$ or more over $`\pmb{\xi}`$. It remains to show that the density of $`(\mathbf{y}^{(i, A_i)} + \pmb{\xi}_i)_i`$ on exact draws is at most $`1 + 2^{-14}`$ times that of $`(\mathbf{u}_i)_i`$ at each point.

The 2,816 places are independent. Fix one, work in steps, and let $`z_\iota`$ be the pieces and noises there, with variances $`\sigma_\iota^2`$ and weights $`\mathbf{w}_\iota \in \mathbb{R}^\ell`$. With $`\tau_0 = 2^{10}\tau`$, the density at $`\mathbf{u} \in \mathbb{R}^\ell`$ is a sum over all integer $`z`$ of $`\exp(-\sum_\iota z_\iota^2/2\sigma_\iota^2 - \lVert\mathbf{u} - \sum_\iota z_\iota\mathbf{w}_\iota\rVert^2/2\tau_0^2)`$, over normalisers. By Poisson summation a normaliser $`\sum_ze^{-z^2/2\sigma^2}`$ is at least its integral, and a sum over the integers of a normal density of variance $`V`$ is at most $`1 + \vartheta(V)`$, for $`\vartheta(x) = 2\sum_{l \ge 1}e^{-2\pi^2xl^2}`$ and each centre. Replace the sums by integrals one after another. Once those of a set $`\mathcal{E}`$ are replaced, the summand is a normal density in the next $`z_\iota`$, of variance $`(\sigma_\iota^{-2} + \mathbf{w}_\iota^\top K^{-1}\mathbf{w}_\iota)^{-1}`$ for $`K = \tau_0^2I + \sum_{\iota' \in \mathcal{E}}\sigma_{\iota'}^2\mathbf{w}_{\iota'}\mathbf{w}_{\iota'}^\top`$.

Take the noises of the groups $`G_i`$ first. The noise of $`G_i`$ has a weight at $`i`$ alone, of size at most $`\tau_0`$, so its variance is at least $`(1 + \sigma_\iota^{-2})^{-1} \gt 0.99999`$, where $`\vartheta \lt 5.4 \cdot 10^{-9}`$. After these $`\ell`$ steps $`K`$ lies above $`2^{-40}\beta_{\min}^2\sigma^2I`$, for the least positive $`\beta_a`$ and the variance $`\sigma^2`$ of a noise. So for each parameter set all later variances are over 100, where $`\vartheta \lt 2^{-2800}`$, and there are under $`2^{33}`$ of them. The product of all factors is under $`e^{3 \cdot 2816 \cdot 5.4 \cdot 10^{-9}}(1 + 2^{-2700}) \lt 1 + 2^{-14}`$. $`\square`$

## 4. One rest

**Lemma 3 (one rest).** A normal rest lies in $`\mathcal{F}`$ with chance at most $`p`$.<sup>proof; [computed](../code/calc/variants/pingo_check_factor.py)</sup>

*Proof.* Its coefficients are independent, with the variance $`\varsigma_1^2 + \tau^2`$ in the first part and $`\varsigma_2^2 + \tau^2`$ in the second. So the values $`y_j(\zeta_k)`$ are independent complex normals, and the $`X_k = h_k^2`$ are independent with the distribution of $`\alpha_1Y_5 + \alpha_2Y_6`$. Here $`Y_\nu`$ is a gamma variable of shape $`\nu`$ and scale 1, $`\alpha_1 = 256\mathcal{G}(\varsigma_1^2 + \tau^2)/V_1`$, and $`\alpha_2`$ is formed alike. All parameter sets have $`\alpha_1 \lt \alpha_2`$, and the generating functions show that the sum is $`\alpha_1Y_{11 + J}`$, with $`J`$ negative binomial of order 6 and parameter $`\alpha_1/\alpha_2`$. This mixture gives the masses of $`X`$ on cells of width $`\alpha_1/1000`$.

Cut the range of $`\max_kX_k`$ at eleven points $`x_0 \lt \dots \lt x_{10}`$, from 4.5 to 17.5 deviations above the mean. It passes $`x_{10}`$ with chance at most $`128\Pr[X \gt x_{10}]`$. In the shell that ends at $`x_i`$, the event asks $`\Psi(v) \gt \mathcal{L}_i = \mathcal{L} - 89.52\,\lambda\,a(x_i)`$, for $`v = a^2`$ and the value $`a(x)`$ of $`a_k`$ at $`X_k = x`$. For all $`c`$ and $`d \gt 0`$, $`\mathrm{sd}(v) \le \mathrm{rms}(v - c) \le (\mathrm{mean}((v - c)^2) + d^2)/2d`$. So $`\sum_k\varphi(v_k) \gt 128\mathcal{L}_i`$ for $`\varphi(v) = 49v + 22.38((v - c)^2/d + d)`$. This function is convex and $`v`$ grows with $`X`$, so on a cell it is largest at an end. Round that value up to a multiple $`m\gamma`$ of a step $`\gamma`$. The integers $`m_k`$ then sum to $`m^\ast = \lfloor 128\mathcal{L}_i/\gamma\rfloor + 1`$ or more. In the first shell all $`X_k`$ are at most $`x_0`$. In a later one we take 128 times the chance that $`X_0`$ lies in the shell and the others are at most $`x_i`$.

Weigh each cell by $`e^{\mu\gamma m}`$ for a $`\mu \ge 0`$, let $`M`$ be the product of the 128 total weights, and let $`Q`$ be the distribution of the sum under the normalised weights, read modulo $`2^{21}`$. A sum $`m \ge m^\ast`$ with $`m - m^\ast \equiv \rho`$ and $`0 \le \rho \lt 2^{21}`$ has $`m \ge m^\ast + \rho`$. So the chance is at most $`M\sum_\rho Q(m^\ast + \rho)e^{-\mu\gamma(m^\ast + \rho)}`$, where the sum is at most $`e^{-\mu\gamma m^\ast}`$, and a Fourier transform gives $`Q`$. Each choice of $`c`$, $`d`$ and $`\mu`$ yields a bound. The script searches one for each shell, and takes 128 times the mass of the shell if this is less. $`\square`$

As a cross-check, sampling the event itself with the same weights on two parameter sets yields 0.6 and 0.8 times the bound on the first three shells.<sup>[measured](../code/calc/variants/pingo_check_factor.py)</sup>

## 5. Several parties

We use Theorem 1 (i) of [Chen, Dafnis and Paouris](../references.md#cdp15). Let $`(\mathbf{u}_1, \dots, \mathbf{u}_\ell)`$ be a centred normal vector with the covariance $`C = (C_{ij})`$ in blocks, and let $`C \preceq \mathrm{diag}(q_1C_{11}, \dots, q_\ell C_{\ell\ell})`$. Then $`\mathbb{E}\prod_if_i(\mathbf{u}_i) \le \prod_i(\mathbb{E}f_i(\mathbf{u}_i)^{q_i})^{1/q_i}`$ for all measurable $`f_i \ge 0`$.

For two named parties with their sets, let $`r_{ij}`$ be the larger, over the two parts, of the size of the correlation of $`\mathbf{y}^{(i, A_i)}`$ and $`\mathbf{y}^{(j, A_j)}`$ in one place. It depends only on whether $`i \in A_j`$, whether $`j \in A_i`$, and how many other parties lie in both sets. Put

```math
p_\ell = \frac{1 + 2^{-14}}{(1 - 2^{-16})^\ell}\sum_{A_1, \dots, A_\ell}\ \prod_{i \le \ell}p^{1/(1 + \sum_{j \ne i}r_{ij})} .
```

**Lemma 4 (several parties).** Let $`\Phi'`$ be the set of parties with a rest that (K2) or (K3) refuses, on exact draws, and let $`W'`$ be $`W`$ for $`\Phi'`$. For $`\ell \le \ell^\ast`$, any $`\ell`$ given parties lie in $`\Phi'`$ with chance at most $`p_\ell`$. So $`\mathbb{E}W' \le Np_1 + \binom{N}{2}p_2 + (n_f - 1 - N - \binom{N}{2})p_3`$, where the last term is empty at $`f = 2`$.<sup>proof; [computed](../code/calc/variants/pingo_check_factor.py)</sup>

*Proof.* Each of the $`\ell`$ parties has a refused rest, so we sum Lemma 2 over the choices of sets. In each place the normal rests have equal variances, and their covariances are at most $`r_{ij}`$ times this variance in size, since the vectors $`\pmb{\xi}_i`$ add to the variances alone. Different places are independent. With $`q_i = 1 + \sum_{j \ne i}r_{ij}`$ the difference of the two sides is symmetric and diagonally dominant in each place, so it is positive semidefinite. The theorem for the indicators of $`\mathcal{F}`$ and Lemma 3 give the product. A key has all holder sets and all groups, so the sum is the same for all choices of $`\ell`$ parties. The mean of $`W'`$ sums, over all sets of 1 to $`f`$ parties, the chance that the set lies in $`\Phi'`$, and a set of three or more does so only if its first three parties do. $`\square`$

Each $`r_{ij}`$ is formed by the script in exact fractions, and the tuples of sets are counted by their intersection pattern. At 17 of 25 the third term cannot be dropped. Replacing $`p_3`$ by $`p_2`$ gives a bound of 1.126; using only $`p_1`$ gives 77.<sup>[computed](../code/calc/variants/pingo_check_factor.py)</sup>

## 6. Proof of the theorem

*The range test.* A centred discrete Gaussian has $`\mathbb{E}e^{tz} \le e^{t^2\sigma^2/2}`$ ([Micciancio and Peikert](../references.md#mp12), Lemma 2.8). So on exact draws a coefficient of $`\mathbf{y}^{(i, A)}`$ passes $`x`$ in size with chance at most $`2e^{-x^2/2\varsigma^2}`$, for the variance $`\varsigma^2`$ of its part. At $`x = 128 - 1/2D`$ and $`32 - 1/2D`$, summed over all places, parties and sets, this is $`\varepsilon_1 \lt 2^{-98}`$ for each parameter set.<sup>[computed](../code/calc/variants/pingo_check_factor.py)</sup> Off this event $`\Phi = \Phi'`$. Since $`W \lt n_f`$, exact draws have $`\mathbb{E}W \le \mathbb{E}W' + n_f\varepsilon_1`$.

*Sample.* Some draw fails with chance at most $`n_V2^{-120.9}`$, by [Rime's Appendix C](rime.md#appendix-c-tests-samplers-and-tables). Given no failure, the ratio $`\mathcal{R}`$ of the masses of all draws to the exact ones has $`\mathbb{E}\mathcal{R}^{\alpha} \le e^{(\alpha - 1)\Lambda}`$ under exact draws, for $`\alpha = 2^{14}`$ and $`\Lambda = n_V(2816 \cdot 2^{-92.43} + 2^{-118.1}) \le 2^{-60}`$, as in claim K8, [static](pingo-keys.md#3-the-model-and-the-lemma) and [adaptive](pingo-adaptive-keys.md#2-the-lemma). The figures ask that each string of 5,440 bits holds all bits that its lanes read, and [they read 5,161 at most](pingo-keys.md#1-seeds-pieces-rests-and-the-key-check). Hölder's inequality and $`W^{\alpha/(\alpha - 1)} \le n_f^{1/(\alpha - 1)}W`$ give

```math
\mathbb{E}W \le n_fn_V2^{-120.9} + e^\Lambda n_f^{1/\alpha}\big(\mathbb{E}W' + n_f\varepsilon_1\big)^{1 - 1/\alpha},
```

with $`\mathbb{E}W'`$ from Lemma 4. The indicator of $`\Phi \ne \emptyset`$ takes the same steps, with 1 for $`n_f`$ and $`Np_1`$ for $`\mathbb{E}W'`$.

*The printed program.* Its test of coefficients against $`2^{62}`$ refuses less than (K1). Its test of the constant coefficient of $`\Gamma`$ against $`2^{-10}`$ passes under the premises of Lemma 1, by the first step of the proof, so Lemmas 1, 2 and 4 hold with it beside (K3), which is the last test. $`\square`$

## 7. Limits and credit

1. *Double precision.* The numbers in Lemmas 3 and 4 are double-precision sums, and the script adjusts each of them before it is used:
   - it lowers each level by a relative $`10^{-9}`$;
   - it adds $`10^{-12}`$ to each mass after a transform;
   - it increases $`p`$ by a relative $`10^{-6}`$, then rounds it up to the printed digits;
   - it discards the mixture terms whose weights are below $`10^{-45}`$ and adds $`128 \cdot 10^{-42}`$ instead.

   Compared with a closed form evaluated at 330 bits, the masses of every 499th cell show a relative error below $`10^{-9}`$. Relative to long doubles, on one shell in each of two parameter sets, the transform's error on each mass stays below $`10^{-15}`$.<sup>[measured](../code/calc/variants/pingo_check_factor.py)</sup>
2. *These parameter sets only.* Any parameter set whose widths, weights or $`B`$ differ must be run through the script again.
3. *Off a ramp* the pieces are not Gaussian. Lemma 2 does not apply there. Six parameter sets are of this kind, none of which is specified or implemented. For these the mean in $`\eta_{\rm chk}`$ obeys [the coarse bound](pingo-adaptive-keys.md#7-the-rows) $`1 + p_{\rm key}(n_f - 1)`$, with $`p_{\rm key}`$ the failure rate of keys, estimated by sampling.
4. *Lean* checks [bounds](../lean/Pingo/Rate/Statement.lean "RampRate, RangedRate") between 3.8% and 11.6% on the probability that a key fails, for exact draws. Lean does not check the sharper figures of Table 1.

Both the split by shells of the largest value and the quadratic bound on the deviation are taken from [the Lean proof](../lean/Common/Tools/SpectrumTail.lean) behind those bounds. For two or three correlated rests, the joint bound comes from the Gaussian Hölder inequality of [Chen, Dafnis and Paouris](../references.md#cdp15). The range test relies on Lemma 2.8 of [Micciancio and Peikert](../references.md#mp12). Summing a normal density over a lattice coordinate by coordinate is Klein's method, as used by [Gentry, Peikert and Vaikuntanathan](../references.md#gpv08).
