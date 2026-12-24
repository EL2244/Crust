# The rejection theorem of Moulin

This file proves the step that removes the key from an accepted Moulin response, for Moulin's nonce built from secret signs. Descriptions of the nonce and the test are in [a Gaussian nonce from secret signs](../ideas/test-hidden/nonce-from-signs.md) and [one scalar decides an attempt](../ideas/test-hidden/one-scalar-test.md).

Each form of Moulin accepts an attempt with probability close to $`p_0 e^{\theta}`$, and an accepted attempt reveals the nonce plus the key's shift. The rejection theorem bounds the distance between this real view and an ideal one. In the ideal view no shift is applied, each attempt passes with its public probability $`p_0`$, and a simulator that lacks the key can play all the attempts. The bound is a Rényi bound, taken at order 512. For as many as $`2^{60}`$ uses, the probability of any event in the real view is at most 1.0021 times its ideal probability to the power 511/512, plus $`2^{-139}`$. For as many as $`2^{64}`$ uses, the factor becomes 1.034 and the additive term $`2^{-135}`$ (Theorem R).

The model is adaptive and classical. A computationally unbounded environment picks each attempt in light of everything it has seen, interleaves the blocks in any order, and names each shift without seeing the nonce. The dither is exactly Gaussian, and the nonce's signs and bits are uniform. The theorem concludes at the ideal view of this model. It is [the signing layer's proof](moulin-signing.md) that takes the step from the model to the protocol. That proof establishes that the real test is fair (its Lemma 6, which also spends $`1.07/P`$ on the scale of the shift). The same proof deals with the sampler of the dither, with the commitment $`\mathbf{w}`$, which must not reveal the nonce, with the choice of challenges, and with the keys unavailable to the simulator. Quantum environments are left to [the quantum section of unaided Moulin's proof](moulin-unaided.md#9-quantum-adversaries). The theorem is silent about code.

The file sets down the theorem, its game, and the abstract Theorem R° of which it is an instance. Theorem R is stated in [the proof of the signing layer](moulin-signing.md#3-tools), and in Lean it is the proposition `Moulin.Rejection.Claim`. The proofs for [the signing layer](moulin-signing.md) and [majority Moulin](moulin-majority.md) invoke it. The proofs for [Graupel](graupel.md) and [Moulin in blocks](signs-on-lines.md) build their own forms on its game and on Theorem R°. The reference is the Lean proof, which this file retraces on paper. Each lemma is stated and afterwards proved or outlined along the steps that Lean takes, and the file notes where a step is a finite computation.

## 1. The idea

Real and ideal attempts differ on three counts. The nonce, a mix of 11,264 small discrete entries, is Gaussian only approximately. The test is exact only within a window, and even there only up to a relative error $`2^{-41}`$. Attempts are chosen adaptively, and four of them share a block of nonces that are not mutually independent.

If the nonce were exactly Gaussian and the test exact, the two views would be equal. The Gaussian density at $`\mathbf{x}`$ times $`e^{\theta}`$ is the same density at $`\mathbf{x} + \pmb{\nu}`$ (Lemma 4.2), so accepting with chance $`p_0 e^{\theta}`$ and showing $`\mathbf{x} + \pmb{\nu}`$ is the same as accepting with chance $`p_0`$ and showing $`\mathbf{x}`$. All that remains is to measure how far the real density of a block is from Gaussian, and how that distance grows along an adaptive run.

The block is smoothed by the part $`\pmb{\epsilon}`$ of one honest dither, with variance $`\sigma_x^2/160`$. The density of the smoothed block with respect to the standard Gaussian is $`F`$. In section 3, $`F - 1`$ is expanded in Hermite polynomials. Moment matching in each entry clears out the low degrees, and the signed Hadamard mix spreads each direction over all entries, so that each degree left over is small. Section 4 writes out the likelihood of a run of attempts on one block and shows that an ideal attempt acts on $`F`$ by a shift or by a known weight. For every quantity the final bound needs, section 5 constructs a function of the block's state that is non-increasing in expectation from one attempt to the next. At the end of any run such a supermartingale has mean at most its starting value, and this is how these functions bound an adaptive environment directly by its worst case. Section 6 combines the blocks and applies the Rényi step of order 512. Sections 7 and 8 match the model to Moulin's tests and nonce, and the numbers are in section 9.

## 2. The model and the statement

### 2.1 Units

Let $`\sigma_x^2 = 472{,}433{,}829{,}120`$ be the variance of a coordinate of the nonce, and $`H = 11{,}264`$ the size of a block. Fix $`\rho^2 = 160/161`$ and scale by $`\kappa = \rho/\sigma_x`$. Then $`\kappa\mathbf{x}`$ has coordinates of variance $`\rho^2`$, and the part $`\pmb{\epsilon}`$ of the dither becomes $`\sqrt{1 - \rho^2}\ \mathbf{g}`$ for a standard Gaussian $`\mathbf{g}`$, so that $`\mathbf{y} = \kappa(\mathbf{x} + \pmb{\epsilon})`$ has variance 1 in each coordinate. A shift $`\pmb{\nu}`$ becomes $`\kappa\pmb{\nu}`$, and the log-ratio of the test is

```math
\theta = -\frac{2\langle \mathbf{x}, \pmb{\nu}\rangle + \lVert\pmb{\nu}\rVert^2}{2\sigma_x^2} = S_v(\kappa\mathbf{x}), \qquad S_v(\mathbf{u}) = -\frac{\langle \mathbf{u}, \mathbf{v}\rangle}{\rho^2} - \frac{\lVert \mathbf{v}\rVert^2}{2\rho^2},\quad \mathbf{v} = \kappa\pmb{\nu} .
```

A bound $`\lVert\pmb{\nu}\rVert \le B\sigma_x`$ reads $`\lVert\mathbf{v}\rVert^2 \le B^2\rho^2`$. We also write $`\tilde{\mathbf{v}} = \mathbf{v}/\rho^2`$, the shift as it acts on $`\mathbf{y}`$.

### 2.2 Blocks, slots and actions

A *block* is one draw of the nonce of section 4.1 of the [specification](../specs/moulin-signing.md): 11,264 entries $`t_h`$, each a function of 14 signs and 7 bits, mixed by the Kronecker product $`\hat{U}`$ of Paley's Hadamard matrix of order 44 and Sylvester's of order 256, and a last sign on each coordinate,

```math
\mathbf{x} = D\hat{U}\mathbf{t}, \qquad D = \mathrm{diag}(\pm 1) .
```

The matrix $`U = \hat{U}/\sqrt{H}`$ is orthogonal with entries $`\pm H^{-1/2}`$, which we call *flat*. A block serves four attempts, on the disjoint *slots* $`I_0, \dots, I_3`$ of 2,816 coordinates each. Signs and bits are uniform and independent, and blocks are independent.

An *action* on a slot $`j`$ names a shift $`\mathbf{v}`$ supported on $`I_j`$, a public chance $`g`$ and a chance $`p(\mathbf{x})`$ that the attempt passes, given the nonce. In Moulin an action is the pair of the challenge $`c`$ and the opened value of the masked statistic, $`g`$ is $`p_0(v)`$, and $`p`$ is the true chance that the hidden accept bit is 1. A use of slot $`j`$ by an action passes with chance $`p(\mathbf{x})`$ and then shows $`\mathbf{z} = \kappa\mathbf{x} + \mathbf{v} + \sqrt{1 - \rho^2} \mathbf{g}`$ on $`I_j`$. The *ideal* action has no shift and passes with chance $`g`$. It shows the smoothed nonce and reads no key, so a simulator can play it.

The *environment* has coins of its own. At each step it reads its coins and all that it has seen, and either idles or names a block, an unused slot of it and an action. It may interleave blocks in any order and stop at any time. It sees no nonce. Counting a step that idles (such as a hash query) as free, let $`N_u`$ bound the number of *uses* along any run.

### 2.3 The tests

Fix a block and its bound $`0 \lt B \le 0.06273`$. Put $`\theta_{\max} = 9B`$ and $`\theta_{\mathrm{cap}} = 16.8B`$. A countable family of actions is *fair at* $`B`$ if each has $`\lVert\mathbf{v}\rVert^2 \le (1.0000005B)^2\rho^2`$, $`0 \lt g \le 0.738`$, $`g e^{\theta_{\max}} \le 0.989`$, $`0 \le p \le 1`$, and for every $`\mathbf{x}`$ with $`\theta = S_{\mathbf{v}}(\kappa\mathbf{x})`$:

- (window) if $`-\theta_{\mathrm{cap}} \le \theta \le \theta_{\max}`$, then $`\lvert p(\mathbf{x}) - g e^{\theta}\rvert \le 2^{-41} g e^{\theta}`$;
- (above) if $`\theta_{\max} \lt \theta \le \theta_{\mathrm{cap}}`$, then $`g e^{\theta} - 0.738 (e^{\theta} - e^{\theta_{\max}}) - 2^{-41} g e^{\theta_{\max}} \le p(\mathbf{x}) \le (1 + 2^{-41}) g e^{\theta}`$.

Nothing is asked when $`\lvert\theta\rvert \gt \theta_{\mathrm{cap}}`$. These are the conditions of `Moulin.Rejection.Test.Fair` for one outcome. The factor 1.0000005 absorbs the scale $`1/(1 - 1/P)`$ of the real shift, where $`P`$ is Moulin's 44-bit prime. Events and the environment's strategy are measurable.

Here one recognises the rejection rule of [Lyubashevsky, 2012](https://eprint.iacr.org/2011/537), accept with probability $`\min(1, D(\mathbf{z})/(M D_{\pmb{\nu}}(\mathbf{z})))`$, stated for the nonce rather than for the response. In this form $`g`$ acts as $`1/M`$, and $`\theta`$ is the logarithm of the ratio of the two densities. Within the window the real test agrees with the rule up to a relative error $`2^{-41}`$. Above the window the test may accept with lower probability, the shortfall being at most the *clip* of section 4.3. [Devevey, Fawzi, Passelègue and Stehlé, 2022](https://eprint.iacr.org/2022/1249) bound the effect of imperfect rejection in terms of a smooth Rényi divergence. The test of the [signing layer](moulin-signing.md) meets these conditions with one accepting outcome, and its three-round form does so with two (section 7).

### 2.4 The theorem

**Theorem R.** Let each block $`b`$ carry a family of actions fair at its own bound $`B_b`$. For any environment, any number $`n`$ of blocks, any bound $`N_u`$ on the uses, and any event $`\mathcal{E}`$ of the environment's coins and what it has seen after its last step,

```math
\Pr\nolimits_{\mathrm{real}}[\mathcal{E}] \le \left(c_{\mathrm{b}}^{\min(n, N_u)} c_{\mathrm{u}}^{N_u}\right)^{1/512} \Pr\nolimits_{\mathrm{ideal}}[\mathcal{E}]^{511/512} + \min(n, N_u)\ \varepsilon_{\mathrm{b}} ,
```

with $`c_{\mathrm{b}} = 1 + 57693\cdot 2^{-79} \lt 1 + 0.89\cdot 2^{-63}`$, $`c_{\mathrm{u}} = 1 + 120635\cdot 2^{-77} \lt 1 + 0.93\cdot 2^{-60}`$ and $`\varepsilon_{\mathrm{b}} = 44477\cdot 2^{-215} \lt 2^{-199.5}`$. At $`N_u \le 2^{60}`$ this gives the factor 1.0021 and the added term $`2^{-139}`$, and at $`N_u \le 2^{64}`$ the factor 1.034 and $`2^{-135}`$. The same holds with $`k`$ accepting outcomes for any $`k \ge 1`$ (section 7).<sup>[Lean: Moulin.rejection](../lean/Moulin/Rejection/Main.lean#L5 "Moulin.rejection")</sup>

Order 512 is a chosen parameter. Applying a finite order to a search event is the approach of [Prest, 2017](https://eprint.iacr.org/2017/480) (section 3.3). A smaller order means a smaller factor but a worse power. At order 512 the power costs a quarter of a bit for a forgery bound near $`2^{-128}`$. The three constants result from the analysis of one block (sections 3 to 5) and from the counts of section 9. The constant $`c_{\mathrm{b}}`$ enters the bound $`\min(n, N_u)`$ times, at most once per use, and $`c_{\mathrm{u}}`$ enters once per use. The constant $`\varepsilon_{\mathrm{b}}`$, the mass that the proof cuts away, enters in the same way as $`c_{\mathrm{b}}`$.

### 2.5 The abstract theorem

Theorem R is a special case of a theorem on arbitrary finite sources of blocks, smoothed at any $`0 \lt \rho \lt 1`$. [Tracked Moulin](moulin-tracked.md) uses it at other constants, and [Graupel's form](graupel.md#6-the-rejection-theorem-and-the-fit-of-the-test) broadens it.

**Theorem R°.** Fix a block with finitely many values, an order $`a \ge 2`$ and a countable family of actions on at most $`n_s`$ slots that meets the *gate* at parameters $`(B, \theta_{\max}, \theta_{\mathrm{cap}}, g_{\max}, c_{\max}, \rho_0)`$: the conditions of section 2.3 with $`0.738`$, $`0.989`$ and $`2^{-41}`$ replaced by $`g_{\max}`$, $`c_{\max}`$ and $`\rho_0`$. Suppose that

1. the *one-attempt facts* (A.1) hold with constants $`b_2, \zeta, \omega_1, \psi_1, \mu_1`$ and test functions of means and norms $`m_{1c}, m_{2c}, m_{1r}, m_{2r}, m_{1t}, m_{2t}`$,
2. a *norm certificate* (A.2) for the density $`F`$ of the smoothed block gives pieces $`G_\pi`$ with exponents $`q_\pi`$ and norms $`N_\pi`$, a flat $`U`$, coefficients $`d_k`$ and degrees $`K_1`$ with bounds on $`\lVert F_{1,k}\rVert_2`$, and a rest of $`L^2`$ norm $`N_A`$, and
3. the *closing inequalities* (A.3) hold for these numbers with constants $`c_{\mathrm{b}}`$, $`c_{\mathrm{u}}`$ and $`\varepsilon_{\mathrm{b}}`$.

Then the bound of Theorem R holds with $`a`$, $`c_{\mathrm{b}}`$, $`c_{\mathrm{u}}`$ and $`\varepsilon_{\mathrm{b}}`$, for any number of outcomes, and with a family of actions for each block that all meet the same facts. Appendix A states the three hypotheses in full. Lean proves the form with one outcome as [a theorem of its own](../lean/Moulin/Proof/Renyi/Ad.lean#L20 "Moulin.Proof.Renyi.Ad.theoremG"). It proves the form with several outcomes and a family for each block in two steps of the proof of Theorem R, a bound for one block and the joining of the blocks.

The proof of Theorem R° runs through sections 3 to 7. Moulin's nonce is shown to be an instance in section 8, and its numbers are in section 9. The fairness of Moulin's test is Lemma 6 of [the signing layer's proof](moulin-signing.md#5-the-commitment-and-the-test-games-3-and-4). Each Moulin block has the form $`\mathbf{x} = D\hat{U}\mathbf{t}`$ of section 2.2, and section 3 constructs the certificate for such blocks.

### 2.6 Symbols

| Symbol | Meaning |
|-|-|
| $`H`$, $`n_s`$ | coordinates of a block (11,264), slots of a block (4) |
| $`\hat{U}`$, $`U = \hat{U}/\sqrt{H}`$, $`D`$ | the $`\pm 1`$ mixing matrix, its flat form, the last signs |
| $`\rho^2 = 160/161`$, $`\kappa = \rho/\sigma_x`$ | the share of the nonce in a smoothed coordinate, the scale |
| $`\theta`$, $`\theta_{\max} = 9B`$, $`\theta_{\mathrm{cap}} = 16.8B`$ | the log-ratio of the test, the top of its window, the cap |
| $`g`$, $`p`$ | the public chance of an action, the true chance given the nonce |
| $`\tilde{\mathbf{v}} = \mathbf{v}/\rho^2`$, $`b_2`$ | the shift as it acts on the smoothed block, a bound on its square |
| $`F`$ | the density of a smoothed block against the standard Gaussian $`\gamma_H`$ |
| $`R_{\mathrm{real}}`$, $`R`$, $`R_{\mathrm{id}}`$, $`Q`$ | real, majorant, ideal and simulated densities of a block's state |
| $`\ell`$ | the likelihood ratio of the shifts applied so far |
| $`C_i`$, $`L_i`$, $`T_i`$, $`\delta_i`$ | the shells, their levels on $`\ell`$, their summed thresholds, their potentials |
| $`a = 512`$ | the Rényi order |
| $`N_u`$ | the bound on the number of uses |
| $`c_{\mathrm{b}}`$, $`c_{\mathrm{u}}`$, $`\varepsilon_{\mathrm{b}}`$ | the constants paid for each block, for each use, and cut for each block |

## 3. The smoothed block and its pieces

The object of this section is a bound on $`F - 1`$. Lean proves all of its lemmas but for three clauses. One is the shift clause of Lemma 3.3(5): Lean has it only under the premise that the shifted norms of the pieces are summable, and no later step makes use of it. The other two are Lemma 3.5(4) and the second formula of Lemma 3.10. For Lemma 3.5(5), Lean has a version stated as a bound on sums of derivatives. The proofs below retrace the steps of the Lean proof, but not for Lemma 3.5(2) and (3), which Lean proves directly for rank-one terms.

Three facts underlie the bound. The first is that the entry is symmetric and has the normal variance, and this forces its Hermite coefficients after smoothing to vanish at odd degrees and at degree 2. Its weights make those at degrees 4, 6 and 8 very small. The second is that the last sign on each coordinate makes the fixed Hadamard mix a random one. The random mix spreads each term of $`F - 1`$ over all coordinates and picks up a factor $`r/H`$ for each pair of degrees. The third is that the degree-four term of one entry dominates what is left. The nonce construction draws on three sources. [Rader, 1969](https://archive.org/details/DTIC_AD0695042) mixes with a Hadamard matrix before flipping signs. [Thomas, 2013](https://cas.ee.ic.ac.uk/people/dt10/research/thomas-13-table-hadamard-rng.pdf) first matches moments up to order 8 (section III.B). In [Ailon and Chazelle, 2006](https://doi.org/10.1145/1132516.1132597), random signs used with a Hadamard matrix flatten a vector. Later sections use the summary in section 3.10 and nothing more.

### 3.1 Normal coordinates

Fix a block. It has $`H = 11{,}264`$ coordinates. Each coordinate starts as an *entry* $`t_h`$, the value $`a + b\,n`$ of section 4.1 of the specification (14 signs, 7 bits, two weight vectors), drawn independently for $`h = 1, \dots, H`$. The entries are symmetric integers with variance $`\sigma_t^2 = 167{,}767{,}695/4`$. The block's nonce is

```math
\mathbf{x} = D\,\hat{U}\,\mathbf{t}, \qquad D = \mathrm{diag}(\epsilon_1, \dots, \epsilon_H),
```

where $`\hat{U}`$ is the $`\pm 1`$ Hadamard matrix of order $`H`$ introduced in section 2.2, and the $`\epsilon_g`$ are fresh uniform signs. The variance of each coordinate is $`\sigma_x^2 = H\sigma_t^2 = 472{,}433{,}829{,}120`$.

The theorem shows $`\mathbf{x} + \pmb{\nu} + \pmb{\epsilon}`$, where $`\pmb{\epsilon}`$ is a normal vector of variance $`\sigma_x^2/160`$ in each coordinate. We work in units in which the shown value has unit variance. Put

```math
\rho^2 = \frac{160}{161}, \qquad \tau_h = \frac{t_h}{\sigma_t}, \qquad U = H^{-1/2}\hat{U} .
```

Then $`U`$ is orthogonal and *flat*: every entry has square $`1/H`$. In these units the nonce is $`\rho\,D U \pmb{\tau}`$ and the smoothing noise is $`\sqrt{1 - \rho^2}\,\mathbf{z}`$ for a standard normal $`\mathbf{z}`$. The scale is $`\kappa = \rho/\sigma_x`$, and an integer nonce $`\mathbf{x}`$ corresponds to $`\kappa\mathbf{x}`$. The ratio of signal to noise is $`\rho^2/(1 - \rho^2) = 160`$.

Write $`\gamma_1`$ for the standard normal distribution on the line and $`\gamma_H`$ for its product on $`\mathbb{R}^H`$. Let $`\mathrm{He}_k`$ be the monic Hermite polynomials ($`\mathrm{He}_0 = 1`$, $`\mathrm{He}_1(x) = x`$, $`\mathrm{He}_{k+2} = x\,\mathrm{He}_{k+1} - (k+1)\mathrm{He}_k`$), and $`h_k = \mathrm{He}_k/\sqrt{k!}`$ the orthonormal ones in $`L^2(\gamma_1)`$. For a multi-index $`m`$ put $`h_m(\mathbf{y}) = \prod_i h_{m_i}(y_i)`$.

### 3.2 One coordinate: Mehler's formula

**Lemma 3.1 (Mehler).** For $`0 \le \rho \lt 1`$ the density of $`\rho\tau + \sqrt{1 - \rho^2}\,Z`$ against $`\gamma_1`$, for a fixed $`\tau`$ and a standard normal $`Z`$, is

```math
\mathrm{mehler}_\rho(y, \tau) = \frac{1}{\sqrt{1 - \rho^2}} \exp\Bigl(-\frac{(y - \rho\tau)^2}{2(1 - \rho^2)} + \frac{y^2}{2}\Bigr) = \sum_{k \ge 0} \rho^k\, h_k(y)\, h_k(\tau),
```

with the series converging pointwise and in $`L^2(\gamma_1)`$ in $`y`$. The kernel is positive and at most $`(1 - \rho^2)^{-1/2} e^{\tau^2/2}`$, so it lies in every $`L^p(\gamma_1)`$.

*Proof.* The generating function $`\sum_k \mathrm{He}_k(y)s^k/k! = e^{sy - s^2/2}`$ holds for complex $`s`$, and the Hermite polynomials are orthogonal with $`\int \mathrm{He}_j\mathrm{He}_k\,d\gamma_1 = k!\,[j = k]`$. Expanding the kernel in $`h_k(y)`$ and integrating term by term against $`h_k`$ gives the coefficients $`\rho^k h_k(\tau)`$; the bound and the $`L^2`$ convergence follow from the closed form. $`\square`$

**The distribution of one smoothed entry.** Let $`f_0(y) = \mathbb{E}_\tau\,\mathrm{mehler}_\rho(y, \tau)`$, the density of a smoothed normalized entry against $`\gamma_1`$. By Lemma 3.1,

```math
f_0 = \sum_{k \ge 0} c_k h_k, \qquad c_k = \rho^k\,\mathbb{E}\,h_k(\tau), \qquad \sum_k c_k^2 = \int f_0^2\, d\gamma_1 .
```

Since $`\tau`$ is symmetric with mean 0 and variance 1, $`c_0 = 1`$, $`c_1 = c_2 = 0`$ and $`c_k = 0`$ for odd $`k`$. Put $`d_k = c_k`$ for $`k \ge 1`$ and $`d_0 = 0`$, so that $`\delta = f_0 - 1 = \sum_k d_k h_k`$ has only even degrees from 4 on.

The entry's weights are picked to make $`d_4`$, $`d_6`$ and $`d_8`$ very small. The coefficients come out of exact rational arithmetic over the $`2^{21}`$ equally likely patterns of signs and bits, and section 9.1 tabulates $`\log_2\lvert d_k\rvert`$ for degrees 4 to 16. The proof needs two tables of the sequence $`d`$. Both stand as rationals in [Spec.lean](../lean/Moulin/Proof/Nonce/Spec.lean), and [the kernel's arithmetic checks them](../lean/Moulin/Proof/Nonce/Tab.lean#L144 "Moulin.Proof.Nonce.dbh"):

- upper bounds on $`d_{2j}^2`$ for $`2 \le j \le 40`$, as dyadic rationals rounded up from the exact moments;
- upper bounds $`X(z) \ge \sum_k d_k^2 z^k`$ at 14 points $`z`$ from $`1/2`$ to 1, obtained at the nine points from $`9/10`$ on from Mehler's formula (Lemma 3.1) averaged over two independent entries, with a relative margin of $`2^{-12}`$, and at the five lower points from the first table and the tail $`z^{82}X(1)`$.

At $`z = 1`$ the bound is $`X(1) = 106{,}406 \cdot 2^{-34} \approx 2^{-17.3}`$, so $`H\,X(1) \approx 0.07`$.

### 3.3 The density of a smoothed block

**Lemma 3.2 (density of the block).** Let $`\mathbf{y} = \rho\,DU\pmb{\tau} + \sqrt{1 - \rho^2}\,\mathbf{z}`$ with $`D`$, $`\pmb{\tau}`$ and $`\mathbf{z}`$ as above. Its density against $`\gamma_H`$ is

```math
F(\mathbf{y}) = \mathbb{E}_D \prod_{i=1}^H f_0\bigl((U^{\mathsf{T}} D\mathbf{y})_i\bigr).
```

*Proof.* Fix $`D`$. The map $`\mathbf{y} \mapsto U^{\mathsf{T}}D\mathbf{y}`$ is orthogonal, so it preserves $`\gamma_H`$, and it sends $`\mathbf{y}`$ to $`\rho\pmb{\tau} + \sqrt{1 - \rho^2}\,U^{\mathsf{T}}D\mathbf{z}`$, whose noise is again standard normal. Its coordinates are independent smoothed entries, with density $`\prod_i f_0`$. Average over $`D`$. $`\square`$

Write $`\Pi g(\mathbf{y}) = \mathbb{E}_D\,g(D\mathbf{y})`$ for the average over sign flips and $`(\mathrm{rot}\,g)(\mathbf{y}) = g(U^{\mathsf{T}}\mathbf{y})`$. Then $`F = \Pi\,\mathrm{rot}\prod_i f_0(\cdot_i)`$. Both operations are contractions of every $`L^p(\gamma_H)`$ with $`p \ge 1`$, since $`\gamma_H`$ is invariant under $`D`$ and $`U`$.

### 3.4 The chaos decomposition

Expand the product over coordinates by the set $`S`$ of coordinates where $`\delta`$ is taken:

```math
\prod_{i} (1 + \delta(x_i)) = \sum_{S} \delta_S(\mathbf{x}), \qquad \delta_S(\mathbf{x}) = \prod_{i \in S} \delta(x_i) = \sum_{K} (\delta_S)_K(\mathbf{x}),
```

where $`(\delta_S)_K = \sum d_{m}\,h_m`$ over multi-indices $`m`$ supported on $`S`$ with $`\lvert m\rvert = K`$ and $`m_i \ge 1`$ on $`S`$, and $`d_m = \prod_{i \in S} d_{m_i}`$. Define the *pieces*

```math
F_{r,K} = \Pi\,\mathrm{rot}\sum_{\lvert S\rvert = r}(\delta_S)_K, \qquad F - 1 = \sum_{r \ge 1}\sum_{K} F_{r,K}, \qquad F_{\bullet,K} = \sum_{r \ge 1} F_{r,K}.
```

A piece $`F_{r,K}`$ has $`r`$ source coordinates and total degree $`K`$. The Lean development represents a function in the $`K`$-th Wiener chaos as the *Wick image* of a homogeneous polynomial $`p`$ of degree $`K`$ (each monomial $`\mathbf{x}^m`$ goes to $`\prod_i \mathrm{He}_{m_i}(x_i)`$), with the Fischer inner product $`\langle p, q\rangle = \sum_m m!\,p_m q_m`$, which equals the $`L^2(\gamma_H)`$ inner product of the Wick images. Under this map a rotation acts by substitution and $`\Pi`$ keeps the monomials whose exponents are all even. So:

**Lemma 3.3 (structure of the pieces).**
1. $`F_{r,K}`$ is the Wick image of a homogeneous polynomial of degree $`K`$, so pieces of different degree are orthogonal in $`L^2(\gamma_H)`$.
2. $`F_{r,K} = 0`$ for odd $`K`$, and $`F_{r,K} = 0`$ unless $`K \ge 4r`$.
3. $`\lVert(\delta_S)_K\rVert_2^2 = a_{r,K}`$ for $`\lvert S\rvert = r`$, where $`a_{r,K} = [z^K]\bigl(\sum_k d_k^2 z^k\bigr)^r`$.
4. For $`z \ge 0`$ and any finite set of degrees, $`\sum_K a_{r,K} z^K \le X(z)^r`$ whenever $`X(z) \ge \sum_k d_k^2 z^k`$. In particular $`a_{r,K} \le X(z)^r z^{-K}`$ (the saddle bound).
5. $`F - 1 = \sum_K F_{\bullet,K}`$ in $`L^2(\gamma_H)`$, and the same holds after a shift of $`\mathbf{y}`$ by a fixed vector.

*Proof.* (1) to (3) are algebra of the Fischer product: $`\Pi`$ maps a monomial to itself or to 0, commutes with homogeneity, and is an orthogonal projection ($`\langle\Pi p, \Pi p\rangle = \langle p, \Pi p\rangle \le \langle p, p\rangle`$). A monomial with an odd total degree has an odd exponent. (4) is the multinomial expansion with nonnegative terms. (5) is Parseval in one variable (Lemma 3.1) tensored over the coordinates, followed by the contraction of $`\Pi\,\mathrm{rot}`$. After a shift by $`\mathbf{v}`$, the integral of $`\lvert g(\mathbf{y} + \mathbf{v})\rvert^2`$ against $`\gamma_H`$ is a weighted $`L^2`$ norm, which $`L^2`$ convergence alone does not control. The series also converges in $`L^{2 + \varepsilon}`$ for $`\varepsilon \lt 1/\rho^2 - 1 = 1/160`$, since the coefficients of one bounded entry decay like $`\rho^k`$ while $`\lVert h_k\rVert_{2+\varepsilon} \le (1 + \varepsilon)^{k/2}`$, and Hölder's inequality then covers the shift. $`\square`$

### 3.5 Norms in $`L^2`$: what the mix buys

For a set $`S`$ of $`r`$ coordinates and signs $`\eta \in \lbrace\pm 1\rbrace^H`$ put

```math
W_S(\eta) = \sum_{a=1}^H \eta_a\, u_a u_a^{\mathsf{T}}, \qquad u_a = (U_{a,i})_{i \in S} \in \mathbb{R}^r, \qquad \beta_{r,K} = \max_{\lvert S\rvert = r}\ \mathbb{E}_\eta\,\lVert W_S(\eta)\rVert^K ,
```

with the operator norm. The vectors $`u_a`$ have $`\lvert u_a\rvert^2 = r/H`$ and $`\sum_a u_a u_a^{\mathsf{T}} = I_r`$, since $`U`$ is flat and orthogonal.

**Lemma 3.4 ($`L^2`$ norm of a piece).** For $`r \ge 1`$ and even $`K`$,

```math
\lVert F_{r,K}\rVert_2^2 \le \binom{H}{r}\, a_{r,K}\, \min\Bigl(1, \binom{H}{r}\beta_{r,K}\Bigr), \qquad \Bigl\lVert\sum_{r \in R} F_{r,K}\Bigr\rVert_2^2 \le \sum_{r \in R}\binom{H}{r} a_{r,K} .
```

*Proof.* Let $`p`$ be homogeneous of degree $`K`$ on the variables of $`S`$. Then $`\lVert\Pi\,\mathrm{rot}\,p\rVert^2 = \langle\mathrm{rot}\,p, \Pi\,\mathrm{rot}\,p\rangle = \mathbb{E}_\eta\langle p, p\circ O_\eta\rangle`$, the mean of the substitutions by $`O_\eta = U^{\mathsf{T}}D_\eta U`$ over $`\eta = \epsilon\epsilon'`$. Restricted to the variables of $`S`$, this substitution is $`W_S(\eta)`$, and a substitution by a matrix of norm $`s`$ changes the Fischer norm of a homogeneous polynomial of degree $`K`$ by at most $`s^K`$. So $`\lVert\Pi\,\mathrm{rot}\,p\rVert^2 \le \lVert p\rVert^2\,\mathbb{E}\lVert W_S\rVert^K`$. Summing over the $`\binom{H}{r}`$ sets by Cauchy–Schwarz gives the second factor. The first bound, with 1 in the minimum, and the grouped bound use instead that the $`(\delta_S)_K`$ for different $`S`$ are orthogonal and that $`\Pi\,\mathrm{rot}`$ is a contraction. $`\square`$

The flat mix makes $`\beta`$ small, and the last sign on each coordinate (the matrix $`D`$) is what turns a fixed rotation into this average. Without it, $`\Pi`$ is the identity and $`\beta = 1`$.

**Lemma 3.5 (bounds on $`\beta`$).** For a flat orthogonal $`U`$ and $`\lvert S\rvert = r \ge 1`$:
1. $`\lVert W_S(\eta)\rVert \le 1`$, so $`\beta_{r,K} \le 1`$, and $`\beta_{r,K}`$ does not increase with $`K`$.
2. (Khintchine) For $`K = 2p \ge 2`$: $`\beta_{r,2p} \le r\,(2p - 1)!!\,(r/H)^p`$.
3. (Tropp) For $`K \ge 1`$ and $`s \gt 0`$: $`\beta_{r,K} \le 2r\,\bigl(K/(es)\bigr)^K \cosh(s r/H)^{H/r}`$.
4. For $`r = 1`$: $`\beta_{1,K} = \mathbb{E}\bigl\lvert H^{-1}\sum_a \eta_a\bigr\rvert^K`$.
5. (Tensors) $`\sum_a (u_a u_a^{\mathsf{T}})^{\otimes(n+1)} \preceq (r/H)^n\,I`$ as a quadratic form on tensors over $`S`$.

*Proof.* (1) $`W_S`$ is a compression of the orthogonal matrix $`U^{\mathsf{T}}D_\eta U`$; monotonicity in $`K`$ follows from $`\lVert W\rVert \le 1`$. (2) $`\mathbb{E}\lVert W\rVert^{2p} \le \mathbb{E}\,\mathrm{tr}\,W^{2p}`$, and the noncommutative Khintchine inequality with Buchholz's constant ([Tropp, 2012](https://arxiv.org/abs/1004.4389), section 4.7) bounds this by $`(2p - 1)!!\,\mathrm{tr}\bigl(\sum_a (u_a u_a^{\mathsf{T}})^2\bigr)^p`$. Since $`(u_au_a^{\mathsf{T}})^2 = (r/H)\,u_au_a^{\mathsf{T}}`$, the sum is $`(r/H)I_r`$, and the trace is $`r(r/H)^p`$. (3) Tropp's bound on the mean trace exponential of a sum of independent random matrices (Lemma 3.4 there), with $`\mathbb{E}\,e^{s\eta A} = \cosh(sA) \preceq \exp\bigl(A\,(H/r)\ln\cosh(s r/H)\bigr)`$ for $`0 \preceq A \preceq (r/H)I`$ by convexity; then $`x^K \le (K/(es))^K e^{s x}`$, and the factor 2 covers both signs. (4) is the case $`r = 1`$ of the definition. (5) follows from $`\lvert u_a\rvert^2 = r/H`$ and $`\sum_a u_au_a^{\mathsf{T}} = I`$. $`\square`$

### 3.6 Norms in $`L^p`$: even hypercontractivity

Nelson's inequality bounds the $`L^p`$ norm of a degree-<i>K</i> chaos by $`(p - 1)^{K/2}`$ times its $`L^2`$ norm. At the low degrees, which hold most of the mass, that bound is too weak. Once $`\Pi`$ has been applied, every piece is even in each coordinate, and for even functions a sharper constant is available.

**Lemma 3.6 (two-uniform smoothness).** For $`p = 2q \ge 2`$ and functions with all moments, $`\lVert X + Y\rVert_p^2 \le \lVert X\rVert_p^2 + 2\langle JX, Y\rangle + (p - 1)\lVert Y\rVert_p^2`$, where $`JX = \lVert X\rVert_p^{2-p}\lvert X\rvert^{p-2}X`$.

This is a form of the sharp two-uniform smoothness of $`L^p`$. [Ball, Carlen and Lieb, 1994](https://doi.org/10.1007/BF01231769) give simple proofs of these inequalities for $`L^p`$ and extend them to trace norms. Lean proves the lemma for even integers $`p`$.

**Lemma 3.7 (even hypercontractivity in one variable).** Let $`p = 2q`$, $`l_m = h_{2m}`$, and let $`\nu_m \ge \lVert l_m\rVert_p`$. Suppose $`w_m, \theta_m \gt 0`$ for $`2 \le m \le M`$ with $`\sum_m w_m \le 1`$, $`C_m^2 \ge \bigl((p-1)/w_m + \theta_m\bigr)\nu_m^2`$, $`C_0 = 1`$, and

```math
C_1^2 \ge \sup_{A \in \mathbb{R}}\Bigl[\lVert A + l_1\rVert_p^2 - A^2 + \sum_{m=2}^{M}\frac{j_m(A)^2}{\theta_m\nu_m^2}\Bigr], \qquad j_m(A) = \langle J(A + l_1), l_m\rangle .
```

Then $`\bigl\lVert\sum_{m \le M} a_m l_m\bigr\rVert_p^2 \le \sum_{m \le M}C_m^2 a_m^2`$.

*Proof.* Take $`X = a_0 + a_1 l_1`$ and $`Y = \sum_{m \ge 2}a_m l_m`$ in Lemma 3.6. Bound $`\lVert Y\rVert_p^2`$ by $`\sum_m a_m^2\nu_m^2/w_m`$ (Cauchy–Schwarz with weights) and each term $`2a_m\langle JX, l_m\rangle`$ by $`\theta_m\nu_m^2a_m^2 + j_m^2/(\theta_m\nu_m^2)`$, after scaling $`X`$ so that its constant is $`A`$. $`\square`$

The constants are computed for $`p = 6, 12`$ and 30. The condition on $`C_1`$ is a supremum over all real $`A`$; Lean checks it on a fine grid and by a closed bound beyond the grid, with a proof that this check is sound. The resulting $`C_1`$ is well below Nelson's $`p - 1`$.

**Lemma 3.8 (tensorisation).** For $`p \ge 2`$, one-variable bounds $`\lVert\sum_m a_m\psi_{i,m}\rVert_p^2 \le \sum_mC_{i,m}^2a_m^2`$ in each coordinate give $`\lVert\sum_m a_m\prod_i\psi_{i,m_i}(x_i)\rVert_p^2 \le \sum_m a_m^2\prod_iC_{i,m_i}^2`$. For even functions, Lemma 3.7 in every coordinate gives this with $`\psi_{i,m} = h_{2m}`$.

*Proof.* Induction on the number of coordinates, with Minkowski's inequality in $`L^{p/2}`$ at each step. $`\square`$

**Lemma 3.9 ($`L^p`$ norm of a piece).** Let $`K = 2J`$, $`p = 2q`$, let $`C`$ satisfy Lemma 3.7 up to index $`M \ge J`$, let $`\beta(2j) \ge \beta_{r,2j}`$ for $`j \le J`$, and let a sequence $`E_j`$ dominate the coefficients of $`\exp\bigl((H/r)\sum_{m \ge 2}C_m^2 s^{2m}/(2m)!\bigr)`$ in $`s^2`$. Then

```math
\lVert F_{r,2J}\rVert_p \le \binom{H}{r}\sqrt{a_{r,2J}\,\mathcal{B}}, \qquad \mathcal{B} = \sum_{j=0}^{J}C_1^{2(J-j)}\,\frac{(2J)!}{(2J - 2j)!}\,\beta(2(J - j))\,\Bigl(\frac{r}{H}\Bigr)^{2j} E_j .
```

Also $`\lVert\sum_{r \in R}F_{r,K}\rVert_p^2 \le (p - 1)^K\lVert\sum_{r \in R}F_{r,K}\rVert_2^2`$ (Nelson).

*Proof.* $`\Pi\,\mathrm{rot}\,g`$ is even in each coordinate, so Lemma 3.8 applies to its expansion in products of $`h_{2m}`$. The part with exact degree 2 in each coordinate costs $`C_1^2`$ a pair of degrees, and its coefficients are those of the chaos of degree $`2(J - j)`$ on $`S`$ after the mix, which Lemma 3.4 bounds through $`\beta`$. The part with higher even degrees $`2m_i`$ at coordinates $`a_1, \dots, a_i`$ has a squared norm at most the squared norm of the derivative $`\prod_i\partial_{a_i}^{2m_i}\Pi\,\mathrm{rot}\,g`$ divided by $`\prod_i(2m_i)!`$. Derivatives commute with $`\Pi`$ and reduce the degree, and the sum over coordinates of such a derivative of order $`2m`$ is bounded by Lemma 3.5(5) at tensor order $`2m`$, which gives $`(r/H)^{2m - 1}`$. With the factor $`H/r`$ for each coordinate in $`E_j`$, the degrees $`2j`$ that leave the second-degree part cost $`(r/H)^{2j}`$ in all. The exponential generating function collects the choices of coordinates and degrees. $`\square`$

### 3.7 The pieces with one source coordinate

The pieces with $`r = 1`$ carry most of the mass, and for them a pointwise bound is available.

**Lemma 3.10 (closed form).** $`F_{1,k}(\mathbf{y}) = d_k\sum_{i=1}^H\mathbb{E}_\epsilon\,h_k\bigl((U^{\mathsf{T}}D_\epsilon\mathbf{y})_i\bigr)`$. Each $`(U^{\mathsf{T}}D_\epsilon\mathbf{y})_i`$ has the form $`H^{-1/2}\sum_a\pm\epsilon_a y_a`$, and the signs of $`U`$ are absorbed by the uniform $`\epsilon`$, so $`F_{1,k}(\mathbf{y}) = H d_k\ \mathbb{E}_\epsilon\ h_k\bigl(H^{-1/2}\sum_a\epsilon_a y_a\bigr)`$. It is even in each coordinate and symmetric under any exchange of coordinates.

**Lemma 3.11 (pointwise bound).** For every $`R \gt 0`$ and every $`\mathbf{y}`$,

```math
\lvert F_{1,k}(\mathbf{y})\rvert \le H\,\lvert d_k\rvert\,\sqrt{k!}\;R^{-k}\exp\Bigl(\frac{R^2\lvert m_2 - 1\rvert}{2} + \frac{R^4 m_4}{6H}\Bigr), \qquad m_q = \frac{1}{H}\sum_a y_a^q .
```

*Proof.* By Lemma 3.10 and Cauchy's estimate on the circle $`\lvert s\rvert = R`$ it suffices to bound $`\mathbb{E}_\epsilon\exp(sZ - s^2/2)`$ for $`Z = H^{-1/2}\sum_a\pm\epsilon_ay_a`$ and complex $`s`$, since $`\mathrm{He}_k`$ is $`k!`$ times the coefficient of $`s^k`$. This mean equals $`\exp(s^2(m_2 - 1)/2)\prod_a\cosh(w_a)e^{-w_a^2/2}`$ with $`w_a = sy_a/\sqrt{H}`$, and $`\lvert\cosh(w)e^{-w^2/2}\rvert \le \exp(\lvert w\rvert^4/6)`$ for all complex $`w`$ (an elementary real inequality). $`\square`$

**Lemma 3.12 (tails).** Under $`\gamma_H`$, for $`x, L, \theta \ge 0`$: $`\Pr\bigl[\lvert m_2 - 1\rvert \gt 2\sqrt{x/H} + 2x/H\bigr] \le 2e^{-x}`$ (Laurent and Massart, Annals of Statistics 28(5), 2000); $`\Pr[\max_a\lvert y_a\rvert \gt L] \le 2He^{-L^2/2}`$; and $`\Pr[\max_a\lvert y_a\rvert \le L,\ m_4 \gt t] \le e^{-\theta Ht}\,E_4(\theta, L)^H`$, where $`E_4(\theta, L) = \int_{-L}^{L}e^{\theta y^4}d\gamma_1`$ has a closed upper bound that the kernel can evaluate. So for a finite set of degrees and a level $`\tau`$ at least the sum of the bounds of Lemma 3.11 at these values of $`m_2`$ and $`m_4`$,

```math
\gamma_H\Bigl[\Bigl\lvert\sum_k F_{1,k}\Bigr\rvert \gt \tau\Bigr] \le 2e^{-x} + 2He^{-L^2/2} + e^{-\theta Ht_4}E_4(\theta, L)^H .
```

**Lemma 3.13 (shells).** For a probability measure, $`0 \lt p \lt p'`$, levels $`0 \le \Lambda_0 \le \dots \le \Lambda_n`$ with $`\Pr[\lvert g\rvert \gt \Lambda_i] \le e_i`$, and $`\mathbb{E}\lvert g\rvert^{p'} \lt \infty`$,

```math
\mathbb{E}\lvert g\rvert^p \le \Lambda_0^p + \sum_{i \lt n}e_i\,\Lambda_{i+1}^p + \bigl(\mathbb{E}\lvert g\rvert^{p'}\bigr)^{p/p'}e_n^{1 - p/p'} .
```

*Proof.* Split the space into the shells $`\lbrace\Lambda_i \lt \lvert g\rvert \le \Lambda_{i+1}\rbrace`$ and the set beyond $`\Lambda_n`$, where Hölder's inequality applies. $`\square`$

Lemma 3.13 turns the tails of Lemma 3.12 into an $`L^{20}`$ bound on the sum of the pieces with $`r = 1`$ and $`K \le 18`$, with Lemma 3.9 at $`p = 30`$ for the far term.

### 3.8 A shift of a piece

The block potential needs to compare a piece with its shift by $`\tilde{\mathbf{v}}`$, the key's shift as it acts on $`\mathbf{y}`$. Below, $`\mathbf{v}`$ is any vector.

**Lemma 3.14 (shifts).** Let $`p`$ be homogeneous of degree $`K`$ and $`g`$ its Wick image. Then

```math
\lVert g(\cdot - \mathbf{v})\rVert_2^2 \le \min\bigl(e^{\lvert\mathbf{v}\rvert^2K}, e^{2\lvert\mathbf{v}\rvert\sqrt{K}}\bigr)\lVert g\rVert_2^2, \qquad \lVert g(\cdot - \mathbf{v}) - g\rVert_2^2 \le \min\bigl(e^{\lvert\mathbf{v}\rvert^2K}, e^{2\lvert\mathbf{v}\rvert\sqrt{K}}\bigr)\lVert\partial_{\mathbf{v}}g\rVert_2^2 ,
```

and the same for a sum over $`r`$ of pieces of one degree. For the pieces with one source coordinate the gradient is isotropic:

```math
\lVert\partial_{\mathbf{v}}F_{1,k}\rVert_2^2 = \lvert\mathbf{v}\rvert^2\,\frac{k}{H}\,\lVert F_{1,k}\rVert_2^2 \quad\text{for every } \mathbf{v}.
```

Finally, a set $`B`$ has mass at most $`e^{\lvert\mathbf{v}\rvert\sqrt{2x} + \lvert\mathbf{v}\rvert^2/2}\gamma_H(B) + e^{-x}`$ after a shift by $`\mathbf{v}`$.

*Proof.* A translation acts on the Wick image of $`p`$ as the substitution $`\mathbf{x} \mapsto \mathbf{x} + \mathbf{v}`$ on $`p`$, which expands by Taylor's formula into derivatives along $`\mathbf{v}`$; each derivative of a degree-<i>K</i> polynomial costs at most $`\lvert\mathbf{v}\rvert\sqrt{K}`$ in Fischer norm. For the isotropy, let $`p`$ be the polynomial of $`F_{1,k}`$ and $`G_{ab} = \langle\partial_a p, \partial_b p\rangle`$. Since $`p`$ is even in each variable, $`\partial_a p`$ is odd in $`y_a`$ and $`\partial_b p`$ even in it, so $`G`$ is diagonal. Its diagonal entries are equal, since $`p`$ is symmetric under any exchange of variables (Lemma 3.10). Their sum is $`K\lVert p\rVert^2`$ by Euler's identity for homogeneous polynomials, so each is $`(K/H)\lVert p\rVert^2`$ and $`\lVert\partial_{\mathbf{v}}p\rVert^2 = \mathbf{v}^{\mathsf{T}}G\mathbf{v} = \lvert\mathbf{v}\rvert^2(K/H)\lVert p\rVert^2`$. The mass bound is the Gaussian change of variables with likelihood ratio $`e^{\langle\mathbf{v},\mathbf{z}\rangle - \lvert\mathbf{v}\rvert^2/2}`$. $`\square`$

The shift therefore displaces the $`r = 1`$ pieces, measured in units of their norm, by $`\lvert\mathbf{v}\rvert\sqrt{k/H}`$ rather than by $`\lvert\mathbf{v}\rvert\sqrt{k}`$. Thanks to the factor $`H^{-1/2}`$, the key's shift barely changes the dominant pieces. The block potential applies this argument to the degrees $`K_1 = \lbrace 4, 6, \dots, 24\rbrace`$.

### 3.9 The certificate for Moulin's nonce

The pieces are sorted into groups, each bounded in one norm. The groups and their bounds are tabulated in section 9.2. Lean proves these bounds for every flat mixer of order 11,264, from the two tables of section 3.2. Lemmas 3.11 to 3.13 bound $`G_1`$ ($`r = 1`$, $`K \le 18`$) in $`L^{20}`$. The far term calls on Lemma 3.9 at $`p = 30`$, which puts an $`L^{30}`$ bound of $`2^{-9}`$ on $`G_1`$. Lemma 3.9 at $`p = 12`$ bounds $`G_2`$ ($`r \ge 2`$ with $`K \le 32`$, and $`r = 1`$ with $`19 \le K \le 32`$) in $`L^{12}`$, and at $`p = 6`$ it bounds $`G_3`$ ($`33 \le K \le 63`$) in $`L^{6}`$. Finally, $`G_4`$ ($`K \ge 64`$) is bounded in $`L^2`$ by Lemmas 3.4, 3.5 and 3.3(4).

The group $`G_4`$ splits into degrees 64 to 79, with $`\sum\lVert F_{\bullet,K}\rVert_2^2 \le 2^{-224}`$ from tables of upper bounds on $`a_{r,K}`$ for $`r \le 20`$, and degrees from 80 on, with $`\sum\lVert F_{\bullet,K}\rVert_2^2 \le 2^{-236}`$. For the second, the degrees are cut into 17 blocks with edges 80, 96, 112, 128, 160, 200, 256, 320, 400, 512, 800, 1280, 2048, 4096, 8192, 16384 and 32768. For $`r \le 80`$ each block uses the saddle bound $`a_{r,K} \le X(z)^rz^{-K}`$ at a point of the grid or at one of eight more points from $`1/10`$ to $`9/20`$, whose bounds follow from the two tables, and the bound on $`\beta`$ from Lemma 3.5 (Khintchine or Tropp), and the orders $`r \gt 80`$ use $`\sum_{r \gt 80}(H\,X(1))^r/r!`$. The certificate reaches about $`2^{-242}`$ against the target $`2^{-236}`$.

Section 9.2 bounds the $`L^2`$ norms of $`F_{1,k}`$ for $`k \in K_1`$ separately, for use in the gradient terms. The remainder beyond the gradient terms satisfies $`\lVert F - 1 - \sum_{k \in K_1}F_{1,k}\rVert_2 \le 2^{-58}`$. Measured in squared norm, its degrees under 80 contribute at most $`2^{-124}`$, and all its other degrees contribute at most $`2^{-236}`$.

Each bound rests on finite computations that Lean's kernel checks: the two tables of $`d`$, the tables of upper bounds on $`a_{r,K}`$ for small $`r`$, the constants $`C_m`$ of Lemma 3.7 with the grid check for $`C_1`$, the shells of Lemma 3.13, and the closing inequalities of each group.

### 3.10 What the rest of the proof reads

The block potential of the rejection theorem reads these facts about $`F`$ and nothing else:

- $`F = 1 + \sum_\pi G_\pi`$ with four groups $`G_\pi`$ bounded in $`L^{2q_\pi}`$ for $`q = (10, 6, 3, 1)`$ by $`N = (2^{-20}, 2^{-22}, 2^{-42}, 2^{-111})`$;
- the pieces $`F_{1,k}`$, $`k \in K_1`$, with their $`L^2`$ bounds and the isotropy of Lemma 3.14;
- $`\lVert F - 1 - \sum_{k \in K_1}F_{1,k}\rVert_2 \le 2^{-58}`$.

These are the inputs that make the $`L^2`$ term of one block about $`2^{-40}`$ and its contribution to the Rényi moment of order 512 a factor below $`1 + 2^{-63}`$ for each block.


## 4. One use, seen from the nonce

### 4.1 The likelihood of a block

Fix one block. Its *state* after some uses is $`s = (d, \mathbf{y})`$: for each slot, whether it is free, or which action used it and whether the attempt passed, and in $`\mathbf{y}`$ the values shown on the slots that passed. Let $`\mathcal{N}_\varphi`$ be the centred normal density of variance $`\varphi`$ on the line, and for an action $`\mathsf{a}`$ on slot $`j`$ put

```math
n_j(\mathbf{y}, \mathbf{x}) = \prod_{i \in I_j} \frac{\mathcal{N}_{1 - \rho^2}(y_i - v_i - \kappa x_i)}{\mathcal{N}_1(y_i)} ,
```

the density of the shown values against the standard Gaussian, given the nonce. For weights $`\pi^{+}_j(\mathbf{x})`$ on passing and $`\pi^{-}_j(\mathbf{x})`$ on failing, the *likelihood* of the state is

```math
\mathrm{lik}_{\pi^{+},\pi^{-}}(s)(\mathbf{x}) = \prod_{j \text{ passed}} \frac{\pi^{+}_j(\mathbf{x})}{g_j}\ n_j(\mathbf{y}, \mathbf{x}) \prod_{j \text{ failed}} \frac{\pi^{-}_j(\mathbf{x})}{1 - g_j} ,
```

and its *density* is the mean over the nonce, $`\mathrm{Dens}_{\pi^{+},\pi^{-}}(s) = \mathbb{E}_{\mathbf{x}}\ \mathrm{lik}_{\pi^{+},\pi^{-}}(s)(\mathbf{x})`$.

Let the *base process* be the run in which each use passes with chance $`g`$ and shows a standard Gaussian on its slot, with the environment's moves unchanged. One step of it on a free slot multiplies the likelihood, in the mean over the new values and the outcome, by $`\pi^{+}_j + \pi^{-}_j`$.<sup>[Lean](../lean/Moulin/Proof/Renyi/AdXPot.lean#L15 "Moulin.Proof.Renyi.Ad.XL.estep_dens")</sup> So, against the base process:

**Lemma 4.1 (densities).** The real view of a block has density $`R_{\mathrm{real}} = \mathrm{Dens}_{p, 1 - p}`$, and the simulated view has density $`Q = \mathrm{Dens}_{g, 1 - g}`$ with every shift set to 0. Both are martingales of the base process, and both start at 1.

### 4.2 Tilt equals shift

**Lemma 4.2 (tilt).** For real vectors $`\mathbf{u}`$ (below, $`\kappa\mathbf{x}`$) and $`\mathbf{y}`$ and a shift $`\mathbf{v}`$,

```math
e^{S_{\mathbf{v}}(\mathbf{u})}\ \mathcal{N}_{1 - \rho^2}(\mathbf{y} - \mathbf{v} - \mathbf{u}) = \mathcal{N}_{1 - \rho^2}(\mathbf{y} - \tilde{\mathbf{v}} - \mathbf{u})\ \frac{\mathcal{N}_1(\mathbf{y})}{\mathcal{N}_1(\mathbf{y} - \tilde{\mathbf{v}})} .
```

*Proof.* Both sides are the exponential of a quadratic in $`(\mathbf{u}, \mathbf{y})`$, and completing the square shows that the quadratics agree. $`\square`$

Dividing by $`\mathcal{N}_1(\mathbf{y})`$: an attempt that passes with chance $`g e^{\theta}`$ and shows $`\mathbf{x}`$ plus the shift has, against the standard Gaussian, the density of an unshifted attempt at the shifted point, $`e^{\theta}n_j(\mathbf{y}, \mathbf{x}) = n^0_j(\mathbf{y} - \tilde{\mathbf{v}}, \mathbf{x})`$, where $`n^0_j`$ is $`n_j`$ with no shift. Put $`\mathsf{w}(\mathbf{y}) = \exp(-\langle\mathbf{y}, \tilde{\mathbf{v}}\rangle - \lVert\tilde{\mathbf{v}}\rVert^2/2)`$. Its smoothed value is the tilt itself: $`\mathbb{E}_{\mathbf{g}}\ \mathsf{w}(\kappa\mathbf{x} + \sqrt{1 - \rho^2}\ \mathbf{g}) = e^{S_{\mathbf{v}}(\kappa\mathbf{x})}`$, since $`1 - \rho^2 + \rho^2 = 1`$ in the exponent of the Gaussian mean.

### 4.3 The ideal weights and the majorant

Write $`\mathrm{sm}\ \Phi(\mathbf{x}) = \mathbb{E}_{\mathbf{g}}\ \Phi(\kappa\mathbf{x} + \sqrt{1 - \rho^2}\ \mathbf{g})`$ for smoothing. The *ideal* weights of an action are

```math
\pi^{+}_0(\mathbf{x}) = g\ e^{\theta(\mathbf{x})}, \qquad \pi^{-}_0 = \mathrm{sm}\ u_1, \qquad u_1(\mathbf{y}) = 1 - g\ \mathsf{w}(\mathbf{y}) + 0.738\ (\mathsf{w}(\mathbf{y}) - e^{\theta_{\max}})_+ .
```

So $`\pi^{-}_0 = 1 - \pi^{+}_0 + 0.738\ \mathrm{sm}(\mathsf{w} - e^{\theta_{\max}})_+`$. The last term is the *clip*: it covers the mass that the real test may lose above $`\theta_{\max}`$, and it is tiny, since $`\mathsf{w}`$ rarely passes $`e^{9B}`$. The *majorant* adds the test's errors: inside the window, $`\pi^{+} = p`$ and $`\pi^{-} = \pi^{-}_0 - (p - \pi^{+}_0)`$; above it, $`\pi^{+} = (1 + 2^{-41})\pi^{+}_0`$ and $`\pi^{-} = \pi^{-}_0 + 2^{-41} g e^{\theta_{\max}}`$; outside the caps, $`\pi^{\pm} = \pi^{\pm}_0`$. By the two conditions of fairness, $`p \le \pi^{+}`$ and $`1 - p \le \pi^{-}`$ wherever $`\lvert\theta\rvert \le \theta_{\mathrm{cap}}`$. Let

```math
R = \mathrm{Dens}_{\pi^{+}, \pi^{-}}, \qquad R_{\mathrm{id}} = \mathrm{Dens}_{\pi^{+}_0, \pi^{-}_0}, \qquad R_{\mathrm{good}} = \mathbb{E}_{\mathbf{x}}\left[\mathrm{lik}_{p, 1 - p}\ \mathbb{1}[\lvert\theta_j\rvert \le \theta_{\mathrm{cap}} \text{ at every used } j]\right] .
```

Then $`R_{\mathrm{good}} \le R`$ and $`R_{\mathrm{good}} \le R_{\mathrm{real}}`$, and $`R_{\mathrm{real}} - R_{\mathrm{good}}`$ is the mass of runs on which some use had $`\lvert\theta\rvert`$ beyond the cap.

### 4.4 The ideal density in terms of $`F`$

Let $`F`$ be the density of one smoothed block $`\mathbf{y} = \kappa(\mathbf{x} + \pmb{\epsilon})`$ against the standard Gaussian $`\gamma_H`$ (section 3). For a set $`T`$ of coordinates let $`\mathrm{mg}_T`$ integrate the coordinates in $`T`$ against the standard Gaussian, keeping the others. For a state with passed slots $`A(d)`$, failed slots $`\mathrm{Rej}(d)`$ and untouched coordinates $`\mathrm{Unt}(d)`$, put

```math
\mathbf{u}_d = \sum_{j \in A(d)} \tilde{\mathbf{v}}_j, \qquad W_d = \prod_{j \in \mathrm{Rej}(d)} \frac{u_{1,j}}{1 - g_j}, \qquad \mathrm{TP}_d\ G(\mathbf{y}) = \mathrm{mg}_{\mathrm{Rej}(d)}\left(W_d\ G(\cdot - \mathbf{u}_d)\right)(\mathbf{y}) .
```

**Lemma 4.3 (the ideal identity).** For any test function $`\Phi`$ of a free slot,

```math
\mathbb{E}_{\mathbf{x}}\left[\mathrm{lik}_{\pi^{+}_0, \pi^{-}_0}(s)(\mathbf{x})\ \mathrm{sm}\ \Phi(\mathbf{x})\right] = \mathrm{mg}_{\mathrm{Unt}(d)}\left(\Phi\ \mathrm{TP}_d F\right)(\mathbf{y}) .
```

In particular $`R_{\mathrm{id}} = \mathrm{PP}\ F := \mathrm{mg}_{\mathrm{Unt}}\ \mathrm{TP}_d F`$, and $`Q = \mathrm{QQ}\ F := \mathrm{mg}_{\mathrm{Unt}}\ \mathrm{mg}_{\mathrm{Rej}} F`$.<sup>[Lean](../lean/Moulin/Proof/Renyi/AdIdeal.lean#L129 "Moulin.Proof.Renyi.Ad.specIdealA")</sup>

*Proof.* Write the smoothed block as the source $`\kappa\mathbf{x}`$ plus independent Gaussian noise. For a passed slot, Lemma 4.2 turns the tilt times the density of the shown values into the same density at a point shifted by $`\tilde{\mathbf{v}}`$. For a failed slot, $`\pi^{-}_0 = \mathrm{sm}\ u_1`$ is the mean of $`u_1`$ over the slot's noise. For a free slot, $`\mathrm{sm}\ \Phi`$ is the mean of $`\Phi`$. The slots are disjoint and the noise is independent across coordinates, so the means multiply, and the mean over the source of the Gaussian density of the noise at $`\mathbf{y} - \kappa\mathbf{x}`$ is $`F(\mathbf{y})\ \gamma_H(\mathbf{y})`$. $`\square`$

Hence the ideal and the simulated densities are two linear images of one and the same function $`F`$. Were $`F`$ equal to 1, both $`R_{\mathrm{id}} = \prod_{\mathrm{Rej}} \mathbb{E}\ u_1/(1 - g)`$, which is 1 up to the clip's mass, and $`Q = 1`$ would hold. The real view is accordingly separated from the ideal one by $`F - 1`$, the errors of the test, the clip and the caps.

## 5. Potentials for one block

The usual toolkit of Rényi arguments, made up of bounds on individual queries, multiplicativity over adaptive queries and the preservation of probabilities ([Bai et al., 2018](https://eprint.iacr.org/2015/483), section 2.3), cannot be used directly here. A block's nonce is shared by four attempts, which leaves no attempt with an individual bound given the others. Moreover, the environment interleaves blocks and bases its choice of shifts on what it has seen. For this reason each quantity is bounded in one sweep over the full run of a block.

### 5.1 Supermartingales of the base process

Write $`\mathbb{E}_{\mathsf{a}} f(s) = g \int f(\mathrm{pass}(s, j, \mathsf{a}, \mathbf{z}))\ d\gamma(\mathbf{z}) + (1 - g) f(\mathrm{fail}(s, j, \mathsf{a}))`$ for one base step by an action $`\mathsf{a}`$ on a free slot $`j`$. A function $`f`$ of the block's state is a *supermartingale* if $`\mathbb{E}_{\mathsf{a}} f \le f`$ for every free slot and every action, and *grows by at most* $`c`$ if $`\mathbb{E}_{\mathsf{a}} f \le c f`$. A function $`f`$ *has a potential* $`c`$ if some nonnegative supermartingale $`\Lambda \ge f`$ starts at $`\Lambda(\mathrm{init}) \le c`$. Potentials add, and scale by nonnegative constants. If $`\mathbb{E}_{\mathsf{a}} X \le X + f`$ and $`f`$ has a potential, with supermartingale $`\Lambda`$, then $`X + m\Lambda`$ is a supermartingale, where $`m`$ counts the free slots.<sup>[Lean](../lean/Moulin/Proof/Renyi/AdPot.lean#L176 "Moulin.Proof.Renyi.Ad.specPot")</sup> Under the base process the mean of a nonnegative supermartingale at the end of any run is at most its start, whatever the environment does. That single fact carries adaptivity through the whole proof.

### 5.2 Primitive potentials

Let $`n_s = 4`$ be the number of slots of a block, let $`b_2`$ bound $`\lVert\tilde{\mathbf{v}}\rVert^2`$, let $`\omega_1 \ge 1`$ bound the $`L^2(\gamma)`$ norm of one failure weight $`u_1/(1 - g)`$, and let $`\ell(s) = \exp(\langle\mathbf{y}, \mathbf{u}_d\rangle - \lVert\mathbf{u}_d\rVert^2/2)`$ be the likelihood ratio of the shifts so far. For a function $`G`$ of the block and $`q \ge 1`$ put $`\mathrm{NP}_q G(s) = \mathrm{mg}_{\mathrm{Unt}}\left((\mathrm{TP}_d G)^{2q}\right)`$ and $`\mathrm{NQ}_q G(s) = \mathrm{mg}_{\mathrm{Unt}}\left((\mathrm{mg}_{\mathrm{Rej}} G)^{2q}\right)`$.

**Lemma 5.1 (primitives).**<sup>[Lean](../lean/Moulin/Proof/Renyi/AdPrim.lean#L268 "Moulin.Proof.Renyi.Ad.specPrim")</sup>

- (a) $`\omega_1^{2q m}\ \ell\ \mathrm{NP}_q G`$ is a supermartingale, where $`m`$ counts the free slots. It starts at $`\omega_1^{2qn_s}\int G^{2q}\ d\gamma`$.
- (b) $`e^{\vartheta(\vartheta + 1)b_2 m/2}\ \ell^{-\vartheta}`$ is a supermartingale for every integer $`\vartheta \ge 0`$.
- (c) $`\mathrm{NQ}_q G`$ is a supermartingale.
- (d) By Jensen's inequality, $`(\mathrm{PP}\ G)^{2q} \le \mathrm{NP}_q G`$ and $`(\mathrm{QQ}\ G)^{2q} \le \mathrm{NQ}_q G`$.
- (e) For a test function $`\Phi \ge 0`$ on a free slot with $`\int\Phi\ d\gamma \le m_1`$ and $`\lVert\Phi\rVert_2 \le m_2`$, and any $`t \gt 0`$, $`\mathrm{mg}_{\mathrm{Unt}}(\Phi\ \mathrm{TP}_d G) \le t\ m_1 + m_2\sqrt{\mathrm{NP}_q G}/t^{q - 1}`$.

*Proof.* (a) A pass adds $`\tilde{\mathbf{v}}`$ to the accumulated shift and multiplies $`\ell`$ by $`\exp(\langle\mathbf{z}, \tilde{\mathbf{v}}\rangle - \lVert\tilde{\mathbf{v}}\rVert^2/2)`$, the Gaussian likelihood ratio of the shift. Integrating the new values against $`\gamma`$ with that factor is integrating at the shifted point, so the pass leaves $`\ell\ \mathrm{NP}_q`$ unchanged in the mean. A failure multiplies $`\mathrm{TP}`$ by $`u_1/(1 - g)`$ inside $`\mathrm{mg}_{\mathrm{Rej}}`$, and Cauchy–Schwarz in the slot's coordinates costs at most $`\omega_1^{2q}`$. (b) On a pass, $`\ell^{-\vartheta}`$ is multiplied by a factor whose Gaussian mean is $`e^{\vartheta(\vartheta+1)\lVert\tilde{\mathbf{v}}\rVert^2/2}`$. (c) A pass leaves $`\mathrm{NQ}_q`$ unchanged in the mean. A failure integrates the slot's coordinates inside the power, which can only lower it (Jensen). (d) is Jensen for the mean $`\mathrm{mg}`$. (e) splits $`\Phi\ \mathrm{TP}`$ where $`\lvert\mathrm{TP}\rvert \le t`$ and where it is larger, and uses the Cauchy–Schwarz inequality on the second part. $`\square`$

For pieces $`G_\pi`$ with exponents $`q_\pi`$, norms $`\lVert G_\pi\rVert_{2q_\pi} \le N_\pi`$ and thresholds $`t_\pi`$, the sum $`Z_t = \sum_\pi \sqrt{\mathrm{NP}_{q_\pi} G_\pi}/t_\pi^{q_\pi - 1}`$ has a potential that (a), (b) and $`\sqrt{X} \le X/(2\lambda) + \lambda/2`$ give in closed form, with start

```math
z_0 = \sum_\pi \frac{(\omega N_\pi)^{q_\pi}\ (1 + e_b)/2}{t_\pi^{q_\pi - 1}}, \qquad \omega \ge \omega_1^{n_s}, \qquad e_b \ge e^{n_s b_2} .
```

*Shells.* For thresholds $`t_{i,\pi}`$ and levels $`L_i \ge 1`$, both rising in $`i`$, let the shell $`C_i`$ be the set of states with $`\ell \ge 1/L_i`$ and $`\lvert\mathrm{PP}\ G_\pi\rvert, \lvert\mathrm{QQ}\ G_\pi\rvert \le t_{i,\pi}`$ for every $`\pi`$. So $`C_0 \subseteq C_1 \subseteq \dots \subseteq C_{n_{\mathrm{sh}}}`$. Write $`T_i = \sum_\pi t_{i,\pi}`$. By Markov's inequality through (a) to (c), the indicator of the complement of $`C_i`$ has, for integers $`\vartheta_i \ge 0`$, the potential

```math
\delta_i = \frac{e_b^{\vartheta_i(\vartheta_i + 1)/2}}{L_i^{\vartheta_i}} + \sum_\pi (L_i\ \omega^{2q_\pi} + 1)\left(\frac{N_\pi}{t_{i,\pi}}\right)^{2q_\pi} .
```

### 5.3 The degree-one pieces

The split in section 3 is $`F - 1 = \sum_{k \in K_1} F_{1,k} + F_{\mathrm{rest}}`$, where $`F_{1,k}`$ is the part of degree $`k`$ arising from single entries, and $`\lVert F_{\mathrm{rest}}\rVert_2 \le N_A`$. Lemma 5.1 and the shells dispose of the rest. They do not dispose of $`F_{1,k}`$, whose norm $`\lVert F_{1,k}\rVert_2`$ is too large for a crude bound over four shifted slots. A sharper bound follows from two facts. The first is that $`\mathrm{PP}\ F_{1,k}`$ and $`\mathrm{QQ}\ F_{1,k}`$ differ only through the shift of the passed slots and the weights of the failed ones. The second is that $`F_{1,k}(\mathbf{y}) = H d_k\ \mathbb{E}_{\epsilon}\ h_k(H^{-1/2}\sum_a \epsilon_a y_a)`$ (Lemma 3.10, with uniform signs $`\epsilon_a`$), a polynomial of degree $`k`$, is even in each coordinate and symmetric under any exchange of coordinates. With $`\mathrm{TP}_d`$ acting only on other slots, these symmetries hold, at every state, in the untouched coordinates. On a free slot, the Gram matrix of the partial derivatives is consequently scalar. A derivative in the direction of a shift costs $`\lVert\tilde{\mathbf{v}}\rVert`$ times the root of the slot's mean squared partial derivative, which initially is $`\sqrt{k/H}\ \lVert F_{1,k}\rVert_2`$ (Lemma 3.14). The total cost of a shift of length $`\sqrt{b_2}`$ is bounded by $`\cosh\sqrt{b_2 k}`$.

**Lemma 5.2 (degree-one potential).** Let $`\zeta \ge \max g/(1 - g)`$ and $`\psi_1`$ bound the $`L^2`$ norm of the clip's part of the failure weight. For each $`k \in K_1`$ let $`\mathrm{ch}_k \ge \cosh\sqrt{b_2 k}`$, $`\lambda_k \gt 0`$, and $`\lambda_{2,k} \ge \max\left(\omega_1^2,\ g_{\max}(2\mathrm{ch}_k^2 - 1) + (1 - g_{\max})\omega_1^2\right)`$. Put

```math
c_g = b_2\ \mathrm{ch}_k^2\left(g_{\max} + \left(1 + \frac{1}{\lambda_k}\right)\frac{17}{16}\frac{\zeta b_2 k}{4}\right), \qquad c_n = 17\left(1 + \frac{1}{\lambda_k}\right)\psi_1^2 .
```

Then $`(\mathrm{PP}\ F_{1,k} - \mathrm{QQ}\ F_{1,k})^2`$ has the potential

```math
\xi_k^2 = (1 + \lambda_k)^{n_s} \lambda_{2,k}^{n_s}\ n_s\left(c_g\frac{k}{H} + c_n\right)\lVert F_{1,k}\rVert_2^2 .
```

<sup>[Lean](../lean/Moulin/Proof/Renyi/AdXi.lean#L89 "Moulin.Proof.Renyi.Ad.XiP.specXi'")</sup>

*Proof outline.* Let $`E_2 = \mathrm{mg}_{\mathrm{Unt}}(\mathrm{TP}\ G - \mathrm{mg}_{\mathrm{Rej}}\ G)^2`$ for $`G = F_{1,k}`$. On a pass, the difference in the new slot splits into a part odd in the slot's coordinates, which is orthogonal to all else, and an even part of size at most $`(\sqrt{b_2 k}/2)\cosh\sqrt{b_2 k}`$ times the slot's derivative, by Taylor's formula on even polynomials. On a failure, the weight $`1 + (g/(1 - g))(1 - \mathsf{w})`$ changes the difference by $`g/(1 - g)`$ times a symmetric difference, and the clip's part adds a term bounded by $`\psi_1`$. So $`E_2`$ grows to $`(1 + \lambda_k)E_2 + c_g N_j + c_n N_0`$, where $`N_j`$ is $`\mathrm{NP}_1`$ of the slot's gradient, its trace divided by the slot's size, and $`N_0`$ is $`\mathrm{NP}_1 G`$. Each grows by at most $`\lambda_{2,k}`$ a step. The potential $`(1 + \lambda_k)^m[E_2 + \lambda_{2,k}^m(c_g\sum_{\mathrm{free}\ j} N_j + m\ c_n N_0)]`$ is then a supermartingale, and isotropy gives its start. $`\square`$

With these, on the innermost shell,

```math
(R_{\mathrm{id}} - Q)^2 \text{ has the potential } \chi^2, \qquad \chi \ge \mu + \sum_{k \in K_1}\xi_k + (\omega s_W + 1)N_A, \qquad s_W^2 \ge L_0 ,
```

where $`1 + \mu \ge (1 + \mu_1)^{n_s}`$ bounds the mean of the failure weights.

### 5.4 The test's errors, the clip and the caps

Three more quantities enter. Let $`\eta_1`$ bound the relative error of one factor of the majorant against the ideal one. On a pass this error is at most $`\rho_0`$. On a failure it is $`\rho_0 g e^{\theta_{\max}}/(1 - g e^{\theta_{\max}})`$ at worst, so we ask $`\rho_0 \le \eta_1`$ and $`\rho_0 c_{\max} \le \eta_1(1 - c_{\max})`$, and $`1 + \eta \ge (1 + \eta_1)^{n_s}`$ bounds the product over a block.

- *The clip, charged per use.* The majorant's failure weight exceeds $`1 - \pi^{+}`$ by at most $`\mathrm{sm}\ \Phi_c`$ for a test function $`\Phi_c`$ of the slot with $`\int\Phi_c \le m_{1c}`$ and $`\lVert\Phi_c\rVert_2 \le m_{2c}`$. By Lemma 5.1(e), $`R/(1 + m_c)^{u}`$ plus a multiple of $`Z`$'s potential is a supermartingale, where $`u`$ counts the used slots and $`m_c`$ is fixed by $`m_{1c}(1 + \eta)(1 + \sum t_c) \le m_c(1 - \eta)(1 - \sum t_c)`$. So the clip costs a factor $`(1 + m_c)^{a}`$ for each use.

- *The errors of the test, charged on every use.* Cauchy–Schwarz bounds $`(R - R_{\mathrm{id}})^2/R_{\mathrm{id}}`$ by $`\mathbb{E}_{\mathbf{x}}\ (\mathrm{lik}_{\pi^{+},\pi^{-}} - \mathrm{lik}_{\pi^{+}_0,\pi^{-}_0})^2/\mathrm{lik}_{\pi^{+}_0,\pi^{-}_0}`$. With each step, this mean goes up by at most $`((1 + \eta)^2\rho_0^2 m_{1r} + 4\eta\ m_{1c})(1 + \mu + \sum t_c)`$ plus a term whose potentials, summed over the $`n_s`$ slots, come to $`n_s((1 + \eta)^2\rho_0^2 m_{2r} + 4\eta\ m_{2c})z(t_c)`$, with $`z(t)`$ equal to $`z_0`$ at thresholds $`t`$.<sup>[Lean](../lean/Moulin/Proof/Renyi/AdRho.lean#L188 "Moulin.Proof.Renyi.Ad.specRhoInc")</sup>
- *The caps.* The potential of $`R_{\mathrm{real}} - R_{\mathrm{good}}`$ is $`n_s(1 + \eta)(m_{1t}(1 + \mu + \sum t_t) + m_{2t}z(t_t))`$, for a test function of the event $`\lvert\theta\rvert \gt \theta_{\mathrm{cap}}`$, whose mean is about $`2^{-204}`$.<sup>[Lean](../lean/Moulin/Proof/Renyi/AdX.lean#L214 "Moulin.Proof.Renyi.Ad.specX")</sup>

Each test function depends on a single slot. With $`\theta`$ linear in the slot's values, its bounds are one-dimensional Gaussian integrals. They are written out in section 9.3.

### 5.5 One block

Let $`R`$ now stand for the majorant divided by $`(1 + m_c)^u`$, and put $`\Delta = R/Q - 1`$. On the shell $`C_i`$ the pieces are bounded, so $`\lvert\Delta\rvert \le D_i`$ for an explicit $`D_i`$ of $`T_i`$, $`\mu`$, $`\eta`$ and $`m_c`$. With $`a = 512`$, Taylor's formula with these bounds gives, pointwise,

```math
Q\left(\frac{R}{Q}\right)^{a}\mathbb{1}_{C_{n_{\mathrm{sh}}}} \le (1 - a)Q + aR + aQ\ \mathbb{1}_{\overline{C_{n_{\mathrm{sh}}}}} + \binom{a}{2}\left[(1 + D_0)^{a-2}\frac{(R - Q)^2}{Q}\mathbb{1}_{C_0} + \sum_{i \lt n_{\mathrm{sh}}} \mathbb{1}_{\overline{C_i}}(1 + T_{i+1})D_{i+1}^2(1 + D_{i+1})^{a-2}\right] .
```

Every term on the right has a potential or a known growth: $`Q`$ is a martingale, $`R`$ grows as section 5.4 says, and the shells' complements have the potentials $`\delta_i`$. On $`C_0`$ the term $`(R - Q)^2/Q`$ splits, by Cauchy–Schwarz with free weights $`\alpha_1, \alpha_2, \alpha_3 \gt 0`$, into $`\chi^2`$ with the weight $`\alpha_1`$, the test's errors with the weight $`\alpha_2`$, and the clip with the weight $`\alpha_3`$. Here $`\alpha_1^2(1 - T_0) \ge \chi^2`$, and $`\alpha_2`$ trades the block's constant against the per-use one.

**Lemma 5.3 (one block).** There are a function $`\Psi \ge (R_{\mathrm{good}}\mathbb{1}_{C_{n_{\mathrm{sh}}}})^{a}/Q^{a-1}`$ that grows by at most $`c_{\mathrm{u}}`$ in each use and starts at $`\Psi(\mathrm{init}) \le c_{\mathrm{b}}`$, and a potential $`\varepsilon_{\mathrm{b}}`$ of $`R_{\mathrm{real}} - R_{\mathrm{good}}\mathbb{1}_{C_{n_{\mathrm{sh}}}}`$, whenever the closing inequalities of A.3 hold. Their main terms are $`c_{\mathrm{b}} \ge 1 + \delta_0 + \binom{a}{2}(\alpha_1 + \alpha_2 + \alpha_3)(\alpha_1 + \alpha_3)(1 + D_0)^{a-2}`$ plus smaller ones, $`c_{\mathrm{u}} \ge (1 + m_c)^{a}(1 + s_r)`$, and $`\varepsilon_{\mathrm{b}}`$ at least the mass of the majorant off the last shell plus the caps' potential.<sup>[Lean](../lean/Moulin/Proof/Renyi/Ad.lean#L15 "Moulin.Proof.Renyi.Ad.specBlock2")</sup>

*Proof outline.* The outline follows the steps of the Lean proof. The function $`\Psi`$ is $`(1 + m_c)^{au}`$ times the sum of the potentials of the right side of the display and of the indicator of $`\overline{C_0}`$. The last one costs $`\delta_0`$ at the start and keeps the sum at least 1 off the first shell, so the sum is at least $`\Psi_{\min}`$ at every state. The growth of $`\Psi`$ per use is $`(1 + m_c)^a`$ from the clip and $`1 + s_r`$ from the test's errors, where $`s_r`$ is the per-step increment of section 5.4 times $`\binom{a}{2}(1 + D^{\ast})^{a-2}((\alpha_1 + \alpha_2 + \alpha_3)/\alpha_2)(1 + D(T_0, \mu, 0))`$ in the notation of A.3, divided by $`\Psi_{\min}`$. Off the last shell, the majorant is at most $`(1 + \eta)`$ times the ideal density, which is $`\mathrm{PP}(1 + \sum_\pi G_\pi)`$. For $`x^{2q} \le N`$, $`L \ge 1`$, $`t \gt 0`$ and $`\ell \gt 0`$ one has $`\lvert x\rvert \le t + (L/t^{2q - 1})\ \ell N + (t/L^{\vartheta})\ \ell^{-(\vartheta + 1)}`$. Indeed, if $`\lvert x\rvert \gt t`$ then $`\lvert x\rvert \lt N/t^{2q - 1}`$, which the second term covers when $`L\ell \ge 1`$. If the second term lies below $`\lvert x\rvert`$, then $`L\ell \lt (t/\lvert x\rvert)^{2q - 1} \le t/\lvert x\rvert`$, so the third term is at least $`t/\ell \gt \lvert x\rvert`$. Apply it to $`x = \mathrm{PP}\ G_\pi`$ and $`N = \mathrm{NP}_{q_\pi}G_\pi`$ at $`t = t_{n_{\mathrm{sh}},\pi}`$ and $`L = L_{n_{\mathrm{sh}}}`$. On the complement of the last shell, the first term gives $`T_{n_{\mathrm{sh}}}\delta_{n_{\mathrm{sh}}}`$, the second gives at most as much through the term $`L\omega^{2q}(N_\pi/t)^{2q}`$ of $`\delta_{n_{\mathrm{sh}}}`$ and Lemma 5.1(a), and the third gives $`T_{n_{\mathrm{sh}}}e_b^{(\vartheta + 1)(\vartheta + 2)/2}/L^{\vartheta}`$ by Lemma 5.1(b) at $`\vartheta + 1`$. This gives the mass off the last shell, $`(1 + \eta)\left((1 + \mu + 2T_{n_{\mathrm{sh}}})\delta_{n_{\mathrm{sh}}} + T_{n_{\mathrm{sh}}}\ e_b^{(\vartheta + 1)(\vartheta + 2)/2}/L_{n_{\mathrm{sh}}}^{\vartheta}\right)`$ at $`\vartheta = \vartheta_{n_{\mathrm{sh}}}`$, to which the caps add theirs. $`\square`$

Combining these bounds, a block costs about $`\binom{a}{2}(\alpha_1 + \alpha_2 + \alpha_3)(\alpha_1 + \alpha_3)`$. At Moulin's numbers, $`\alpha_1`$ is near $`\chi`$ and $`\alpha_2`$ is near $`1.6\chi`$. The value is $`2^{-63.3}`$, while $`\binom{a}{2}\chi^2`$ on its own would be $`2^{-64.7}`$. The weight $`\alpha_2`$ holds down the term of the test's errors that is charged to each use.

## 6. Many blocks, and the Rényi step

**Lemma 6.1 (interleaving).** Suppose every block has $`\Psi`$ and $`\varepsilon_{\mathrm{b}}`$ as in Lemma 5.3. Then for any environment with at most $`N_u`$ uses over $`n`$ blocks, and any event $`\mathcal{E}`$,

```math
\Pr\nolimits_{\mathrm{real}}[\mathcal{E}] \le \left(c_{\mathrm{b}}^{\min(n, N_u)}c_{\mathrm{u}}^{N_u}\right)^{1/a}\Pr\nolimits_{\mathrm{ideal}}[\mathcal{E}]^{(a-1)/a} + \min(n, N_u)\ \varepsilon_{\mathrm{b}} .
```

<sup>[Lean](../lean/Moulin/Proof/Renyi/AdInterM.lean#L19 "Moulin.Proof.Renyi.Ad.specInterM")</sup>

*Proof.* Against the base process, the real view of all blocks has the density $`\prod_b R_{\mathrm{real}}(s_b)`$ and the simulated view $`\prod_b Q(s_b)`$, since blocks have independent nonces. Write $`R'_b = R_{\mathrm{good}}\mathbb{1}_{C_{n_{\mathrm{sh}}}}`$ at a touched block $`b`$, and $`R'_b = 1`$ at an untouched one. Since $`R'_b \le R_{\mathrm{real},b}`$, the product $`\prod_b R_{\mathrm{real},b}`$ exceeds $`\prod_b R'_b`$ by at most $`\sum_b (R_{\mathrm{real},b} - R'_b)\prod_{b' \ne b} R_{\mathrm{real},b'}`$, whose mean under the base process is at most the sum of the potentials $`\varepsilon_{\mathrm{b}}`$ of the touched blocks. A step touches one block, so a product over blocks of nonnegative functions, each a supermartingale up to its own growth, grows by the product of the growths. Hölder's inequality then gives

```math
\int_{\mathcal{E}}\prod_b R'_b\ d\mathrm{base} = \int_{\mathcal{E}}\prod_b Q_b \prod_b\frac{R'_b}{Q_b}\ d\mathrm{base} \le \Pr\nolimits_{\mathrm{ideal}}[\mathcal{E}]^{(a-1)/a}\left(\int\prod_b\frac{R'^{\ a}_b}{Q_b^{a-1}}\ d\mathrm{base}\right)^{1/a} ,
```

and the last integral is at most the mean of the product of the $`\Psi`$'s at the end, which is at most $`c_{\mathrm{b}}`$ for each touched block and $`c_{\mathrm{u}}`$ for each use. An untouched block contributes 1, so at most $`\min(n, N_u)`$ blocks pay. The cut is taken once, at the end of the run, so no union over stopping times is needed. $`\square`$

## 7. Several outcomes, and a family for each block

*Several outcomes.* In the three-round form of unaided Moulin a pass also shows which of two tests accepted. So an action has, for each outcome $`o`$ of a finite set, a public chance $`g_o \ge 0`$ and a chance $`p_o(\mathbf{x}) \ge 0`$, with $`\sum_o g_o \gt 0`$, $`\sum_o p_o \le 1`$, and $`p_o = 0`$ wherever $`g_o = 0`$. Fairness asks the window and the upper bound of the upper region outcome by outcome, and the lower bound of the upper region, $`g_{\max}`$ and $`c_{\max}`$ for the sums. Put $`g = \sum_o g_o`$, and label each outcome as a separate action of the one-outcome model, drawn with its share $`g_o/g`$. The labelled action keeps the shift, has the public chance $`g`$ and passes with the weight $`g p_o/g_o`$. Its weight for a failure is $`1 - g p_o/g_o`$ inside the window and $`1 - \sum_o p_o`$ outside it. The mean over the label gives back the real weights. The real density with labels, on the nonces within the caps at every use, is bounded by the one-outcome majorant $`R`$ of the labelled action, which is where the window's relative error per outcome is needed. The shells, $`\Psi`$ and the caps' potential then carry over with the base step averaged over the label, and Lemma 6.1 holds with the same constants for every number of outcomes. The lower bound is asked only for the sum, since the clip is charged to the sum. This form needs $`c_{\max}(1 + \rho_0) \le 1`$. It follows from A.3's first line when $`n_s \ge 1`$: there $`\eta_1 \le \eta \le 1/2`$, since $`\rho_0 \ge 0`$ and $`m_c \ge 0`$, so $`\rho_0 c_{\max} \le \eta_1(1 - c_{\max}) \le 1 - c_{\max}`$. Lean proves this form.

*A family for each block.* Lemmas 4.1 to 5.3 speak of one block, and Lemma 6.1 multiplies supermartingales of different blocks. So each block may use its own family of actions, provided that all meet the one-attempt facts with the same constants. For Moulin these constants (section 9.3) are proved once for every $`B \le 0.06273`$, so one closing check serves every block, whatever its own $`B_b`$. A key that signs with both parameter sets therefore pays the theorem once. Lean proves this form too.

## 8. From the model to Moulin's nonce

In the model of sections 2 to 7, nonces come from a real source, the shift is in real units and shown values are not rounded. The model is related to the nonce of the specification, and to any fair family of tests, through three facts. In Lean this step is the last part of the theorem `Moulin.rejection`, carried out on the definitions of the statement file.

- The nonce of a block, as defined in the specification (14 signs, 7 bits, the weights of its section 4.1, Paley's and Sylvester's matrices, a last sign), is the model's source at $`H = 11{,}264`$ with the mixer $`U`$, divided by $`\kappa`$. Each coordinate has mean 0 and variance exactly $`\sigma_x^2`$, which Lean computes by summing over the source.
- Attempt $`j`$ uses the coordinates $`2816j`$ to $`2816j + 2815`$, the first 1,280 for $`\mathbf{y}`$ and the rest for $`\mathbf{y}'`$. Its log-ratio $`\theta`$ at the integer nonce equals $`S_{\mathbf{v}}`$ at the scaled nonce, and a fair family of tests is a family of fair actions.
- What the model shows, $`\kappa\mathbf{x} + \mathbf{v} + \sqrt{1 - \rho^2}\ \mathbf{g}`$ on the slot, is a function of what the real game of Theorem R shows in [the signing layer's proof](moulin-signing.md), $`\mathbf{x} + \pmb{\nu}/(1 - 1/P) + \pmb{\epsilon}`$, and conversely. The rounding of the response and its reduction modulo $`q`$ are functions of the shown value and of the rest of the dither, which [Lemma 5 of the signing layer's proof](moulin-signing.md#5-the-commitment-and-the-test-games-3-and-4) draws apart.

## 9. The numbers

This section sets down each constant of Moulin's instance, with its role in the proof and how it is checked. *Kernel* marks a check in which the Lean kernel evaluates the inequality on exact rationals or on fixed-point bounds rounded toward the safe side. *Lean* marks a lemma proved from a formula. With the weights as its only input, the script [rejection_numbers.py](../code/calc/moulin/rejection_numbers.py) derives the law of the entry, its coefficients and the norms of the single-entry pieces, and checks them against Lean's bounds. The script does not derive the inputs of the three closing inequalities. It accepts the certificate's norms, the one-attempt constants and the closing numbers from Lean as given rationals and checks the inequalities on those ([Spec.lean](../lean/Moulin/Proof/Nonce/Spec.lean), [Close2Chk.lean](../lean/Moulin/Proof/Nonce/Close2Chk.lean)).

### 9.1 The entry and its coefficients

Each coordinate of a block starts as an entry $`t`$: half of one weighted sum of 14 uniform signs, plus half of another weighted sum of the same signs times the number of ones among 7 uniform bits. It takes 34,819 values, the largest 33,843, and has variance $`167{,}767{,}695/4`$, so that a coordinate of the mixed block has variance $`\sigma_x^2 = 472{,}433{,}829{,}120`$ (Lean). After smoothing at $`\rho^2 = 160/161`$ the Hermite coefficients $`d_k`$ of the entry vanish for odd $`k`$ and for $`k = 2`$, and the weights make the next three tiny:

| $`k`$ | 4 | 6 | 8 | 10 | 12 | 14 | 16 |
|-|-|-|-|-|-|-|-|
| $`\log_2\lvert d_k\rvert`$ | −33.6 | −31.1 | −30.4 | −22.8 | −18.6 | −15.5 | −14.0 |

Lean proves upper bounds on $`d_{2j}^2`$ for $`2 \le j \le 40`$ and on $`X(z) = \sum_k d_k^2z^k`$ at 14 points from the exact moments of the entry and Mehler's sum (kernel). At $`z = 1`$ the bound is $`2^{-17.3}`$, the squared $`L^2`$ distance of one smoothed entry from the normal.

### 9.2 The certificate

| Piece | Terms | Norm | Bound |
|-|-|-|-|
| $`G_1`$ | one source coordinate, degree up to 18 | $`L^{20}`$ | $`2^{-20}`$ |
| $`G_2`$ | two or more source coordinates up to degree 32, and one from 19 to 32 | $`L^{12}`$ | $`2^{-22}`$ |
| $`G_3`$ | degrees 33 to 63 | $`L^{6}`$ | $`2^{-42}`$ |
| $`G_4`$ | degrees from 64 | $`L^2`$ | $`2^{-111}`$ |
| rest for section 5.3 | all but $`F_{1,k}`$, $`k = 4, 6, \dots, 24`$ | $`L^2`$ | $`2^{-58}`$ |

These are proved for every flat mixer of order 11,264 and every entry whose coefficients meet the tables (Lean). The single-entry pieces have exact norms $`\lVert F_{1,k}\rVert_2^2 = H^2 d_k^2 m_k(H)/H^k`$, where $`m_k(H)`$ is the $`k`$-th moment of a sum of $`H`$ uniform signs. Lean's bounds lie 0.15 bit above them, from $`2^{-32.7}`$ at $`k = 4`$ to $`2^{-59.7}`$ at $`k = 24`$.

### 9.3 One attempt

Lean proves these bounds for every action that is fair at some $`B \le 0.06273`$, from the gate and Gaussian tail bounds, without reading the entry or $`H`$. The closing check takes the looser column, so any attempt within it serves.

| Constant | Proved | Allowed | Meaning |
|-|-|-|-|
| $`b_2`$ | $`99/25000`$ | $`99/25000`$ | $`\lVert\tilde{\mathbf{v}}\rVert^2`$ |
| $`\zeta`$ | $`141/50`$ | $`141/50`$ | $`g/(1 - g)`$ |
| $`\omega_1`$ | 1.0045 | 1.0049 | $`L^2`$ norm of the failure weight |
| $`\psi_1`$ | $`2^{-35}`$ | $`2^{-33}`$ | $`L^2`$ norm of the clip's part of that weight |
| $`\mu_1`$ | $`2^{-66}`$ | $`2^{-66}`$ | excess of its mean over 1 |
| $`m_{1c}, m_{2c}`$ | $`0.66\cdot 2^{-69}`$, $`2^{-37}`$ | $`3\cdot 2^{-71}`$, $`2^{-35}`$ | the clip's test function |
| $`m_{1r}, m_{2r}`$ | $`16/5`$, 4 | $`16/5`$, 4 | the test function of the relative error |
| $`m_{1t}, m_{2t}`$ | $`2^{-204}`$, $`0.7\cdot 2^{-101}`$ | $`2^{-204}`$, $`3\cdot 2^{-103}`$ | the test function of $`\lvert\theta\rvert \gt 16.8B`$ |

### 9.4 Closing

With four slots and $`a = 512`$ the kernel checks the inequalities of A.3 at these values. The relative errors have $`\eta_1 = 99\cdot 2^{-41}`$, which meets $`\rho_0 c_{\max} \le \eta_1(1 - c_{\max})`$ with equality at $`c_{\max} = 0.99`$ (a family that is fair at 0.989 meets the gate at 0.99), and $`\eta = 25952257\cdot 2^{-57} \approx 2^{-32.37}`$. Then $`\mu = 2^{-60}`$, $`\omega = 17108475\cdot 2^{-24} \approx 1.019745 \ge \omega_1^4`$, $`e_b = 1.01597 \ge e^{4b_2}`$, and $`m_c = 2^{-69.4}`$ for the clip's growth per use. The thresholds of the clip's and the caps' potentials are $`t_c = 2^{-14}`$ for each piece and $`t_t = (2^{-5}, 2^{-5}, 2^{-8}, 2^{-8})`$. There are seven shells. Their thresholds sum to between $`2.5\cdot 10^{-5}`$ and 0.042, their levels on $`\ell`$ run from 4 to 9, their exponents $`\vartheta_i`$ from 87 to 138, and the potentials of leaving them are $`2^{-67}, 2^{-95}, 2^{-122}, 2^{-150}, 2^{-175}, 2^{-192}`$ and $`2^{-200}`$. The degree-four piece leads the gradient terms, with $`\xi_4 = 2^{-41.2}`$ and $`\sum_k\xi_k = 2^{-40.9}`$, and the rest adds $`2^{-56.4}`$, so $`\chi = 2^{-40.86}`$. The weights are $`\alpha_1 = 2^{-40.86}`$, $`\alpha_2 = 2^{-40.16}`$ and $`\alpha_3 = 2^{-67.4}`$, and the potential is at least $`\Psi_{\min} = 0.9746`$ on the first shell.

Then:

- $`c_{\mathrm{b}} = 1 + 2^{-63.2}`$ for each block. Almost all of it is the second-order term $`\binom{512}{2}(\alpha_1 + \alpha_2 + \alpha_3)(\alpha_1 + \alpha_3)(1 + D_0)^{510} = 2^{-63.3}`$, with the spread $`D_0 = 5\cdot 10^{-5}`$ on the first shell. The first shell's potential adds $`2^{-67}`$, the shells' terms $`2^{-74.4}`$, the clip's potential $`2^{-85.8}`$, the test's errors $`2^{-107.5}`$ and the last shell $`2^{-190.9}`$.
- $`c_{\mathrm{u}} = 1 + 2^{-60.1}`$ for each use: the clip, $`512\ m_c = 2^{-60.4}`$, and the test's errors, $`s_r = 2^{-62.6}`$.
- $`\varepsilon_{\mathrm{b}} = 2^{-199.56}`$ for each block: the mass off the last shell, $`2^{-199.9}`$, the cut on $`\ell`$, $`2^{-219.7}`$, and the caps, $`2^{-201.8}`$.

Hence $`(c_{\mathrm{b}}^{\min(n, N_u)}c_{\mathrm{u}}^{N_u})^{1/512}`$ is at most 1.0021 at $`N_u = 2^{60}`$ and 1.034 at $`2^{64}`$, and $`\min(n, N_u)\varepsilon_{\mathrm{b}}`$ is bounded by $`2^{-139}`$ and $`2^{-135}`$ (Lean). As computed after Lemma 5.3, a block costs about $`2.6\binom{a}{2}\chi^2`$, where $`\chi`$ is governed by the degree-four term of a single entry. The charge for a use is the mass that the window cuts off above $`9B`$.

## 10. What is checked where

The Lean development proves Theorem R° and its instance with no open hypothesis, from Mathlib and the three standard axioms, over the model of section 2: uniform signs and bits, an exactly normal $`\pmb{\epsilon}`$, real shown values, and a classical environment of unbounded power that names its shifts without sight of the nonce. The public statements are `Moulin.Rejection.Claim` and `Moulin.Rejection.Moments`, and the theorems `Moulin.rejection` and `Moulin.nonce_moments` prove them. The finite computations of section 9 (Hermite coefficients, norms of the certificate, the closing inequalities) are checked by the Lean kernel, in exact rationals or in fixed-point bounds rounded to the safe side.

The lemmas in this file agree with the Lean statements unless section 3 says otherwise. Their proofs reproduce the steps that Lean takes, condensed where a step is routine measure theory, with the exceptions named in section 3. The bounds on norms in section 3 and the closing inequalities in section 9 are finite computations, which this file describes without redoing.

The Lean proof asks the lower clause of the gate for each opened value, charges the clip and the test's errors at each use, and takes one bound on the shift for all slots of a block.

## Appendix A. The hypotheses of Theorem R°

Fix the gate's parameters $`(B, \theta_{\max}, \theta_{\mathrm{cap}}, g_{\max}, c_{\max}, \rho_0)`$ with $`g_{\max} \lt 1`$, $`c_{\max} \lt 1`$ and $`\rho_0 \ge 0`$, and write $`\mathsf{w}`$ as in section 4.2, $`\psi = (\mathsf{w} - e^{\theta_{\max}})_+`$, $`u_1 = 1 - g\mathsf{w} + g_{\max}\psi`$ and $`W_1 = u_1/(1 - g)`$, for each action with shift $`\tilde{\mathbf{v}}`$ and public chance $`g`$. A *test function* of a slot with constants $`(m_1, m_2)`$ is a measurable $`\Phi \ge 0`$ of that slot's coordinates alone, of at most exponential growth, with $`\int\Phi\ d\gamma \le m_1`$ and $`\int\Phi^2\ d\gamma \le m_2^2`$.

**A.1 One-attempt facts.** For every action: $`\lVert\tilde{\mathbf{v}}\rVert^2 \le b_2`$; $`g/(1 - g) \le \zeta`$; $`1 \le \omega_1`$ and $`\int W_1^2\ d\gamma \le \omega_1^2`$; $`\int (g_{\max}\psi/(1 - g))^2\ d\gamma \le \psi_1^2`$; $`\int W_1\ d\gamma \le 1 + \mu_1`$. And there are test functions with

- $`(m_{1c}, m_{2c})`$ such that $`g_{\max}\ \mathrm{sm}\ \psi + \mathbb{1}[\theta \gt \theta_{\max}]\ \rho_0(g e^{\theta} + g e^{\theta_{\max}}) \le \mathrm{sm}\ \Phi`$,
- $`(m_{1r}, m_{2r})`$ such that $`g e^{\theta} + \min(g e^{\theta}, g e^{\theta_{\max}})^2/(1 - \min(g e^{\theta}, g e^{\theta_{\max}})) \le \mathrm{sm}\ \Phi`$,
- $`(m_{1t}, m_{2t})`$ such that $`\mathbb{1}[\lvert\theta\rvert \gt \theta_{\mathrm{cap}}] \le \mathrm{sm}\ \Phi`$,

each as a function of the nonce.

**A.2 Norm certificate.** The density $`F`$ of the smoothed block is $`1 + \sum_\pi G_\pi`$ for finitely many measurable $`G_\pi`$ of at most exponential growth with $`\int G_\pi^{2q_\pi}\ d\gamma \le N_\pi^{2q_\pi}`$ and $`q_\pi \ge 1`$. For a flat $`U`$ and coefficients $`d_k`$, the single-entry pieces $`F_{1,k}`$ of Lemma 3.10 have $`\lVert F_{1,k}\rVert_2 \le n_k`$ for $`k \in K_1`$, and $`\lVert F - 1 - \sum_{k \in K_1}F_{1,k}\rVert_2 \le N_A`$.

**A.3 Closing inequalities.** Write $`\tau_c = \sum_\pi t_{c,\pi}`$ and $`\tau_t = \sum_\pi t_{t,\pi}`$ for two families of positive thresholds with $`\tau_c \lt 1`$, $`T_i = \sum_\pi t_{i,\pi}`$ for the shells' thresholds, rising in $`i`$ with $`T_{n_{\mathrm{sh}}} \lt 1/2`$, $`z(t) = \sum_\pi (\omega N_\pi)^{q_\pi}(1 + e_b)/2/t_\pi^{q_\pi - 1}`$, and $`D(\tau, \mu, \eta) = (1 + (2\tau + \mu)/(1 - \tau))(1 + \eta) - 1`$. The numbers $`\eta_1, \eta, \mu, \omega, e_b, m_c, s_W, \chi, \alpha_1, \alpha_2, \alpha_3, \Psi_{\min}, s_r`$, levels $`1 \le L_0 \le L_1 \le \dots`$, integers $`\vartheta_i`$, potentials $`\delta_i`$, and for each $`k \in K_1`$ numbers $`\mathrm{ch}_k, \lambda_k, \lambda_{2,k}, \xi_k`$ meet:

- $`\rho_0 \le \eta_1`$, $`\rho_0 c_{\max} \le \eta_1(1 - c_{\max})`$, $`(1 + \eta_1)^{n_s} \le 1 + \eta`$, and $`\eta + n_s m_c \le 1/2`$;
- $`(1 + \mu_1)^{n_s} \le 1 + \mu`$, $`\omega_1^{n_s} \le \omega`$, $`e^{n_s b_2} \le e_b`$, and $`m_{1c}(1 + \eta)(1 + \tau_c) \le m_c(1 - \eta)(1 - \tau_c)`$;
- for each shell, $`e_b^{\vartheta_i(\vartheta_i + 1)/2}/L_i^{\vartheta_i} + \sum_\pi (L_i\omega^{2q_\pi} + 1)(N_\pi/t_{i,\pi})^{2q_\pi} \le \delta_i`$, and $`L_0 \le s_W^2`$;
- for each $`k \in K_1`$, the conditions of Lemma 5.2 and $`\xi_k^2`$ at least its formula there, with $`n_k`$ for $`\lVert F_{1,k}\rVert_2`$;
- $`\mu + \sum_k\xi_k + (\omega s_W + 1)N_A \le \chi`$, $`\chi^2 \le \alpha_1^2(1 - T_0)`$, and $`(n_s m_c(1 + \eta)(1 + \mu + T_0))^2 \le \alpha_3^2(1 - T_0)`$;
- with $`D^{\ast} = D(T_0, \mu, \eta + n_s m_c)`$: $`D^{\ast} \le 1`$ and $`\Psi_{\min} \le (1 - T_0)(1 - D^{\ast})^{a}`$;
- $`\binom{a}{2}(1 + D^{\ast})^{a-2}\frac{\alpha_1 + \alpha_2 + \alpha_3}{\alpha_2}(1 + D(T_0, \mu, 0))\left((1 + \eta)^2\rho_0^2 m_{1r} + 4\eta m_{1c}\right)(1 + \mu + \tau_c) \le s_r\Psi_{\min}`$;
- $`c_{\mathrm{b}} \ge 1 + \delta_0 + a\left(n_s((1 + \eta)m_{2c} + m_c)z(t_c) + (1 + 2T_{n_{\mathrm{sh}}})\delta_{n_{\mathrm{sh}}}\right) + \binom{a}{2}\Bigl[\bigl((\alpha_1 + \alpha_2 + \alpha_3)(\alpha_1 + \alpha_3) + \tfrac{\alpha_1 + \alpha_2 + \alpha_3}{\alpha_2}(1 + D(T_0, \mu, 0))\ n_s((1 + \eta)^2\rho_0^2 m_{2r} + 4\eta m_{2c})z(t_c)\bigr)(1 + D^{\ast})^{a-2} + \sum_{i \lt n_{\mathrm{sh}}}\delta_i(1 + T_{i+1})D_{i+1}^2(1 + D_{i+1})^{a-2}\Bigr]`$, with $`D_{i+1} = D(T_{i+1}, \mu, \eta + n_s m_c)`$;
- $`c_{\mathrm{u}} \ge (1 + m_c)^{a}(1 + s_r)`$;
- $`\varepsilon_{\mathrm{b}} \ge (1 + \eta)\left((1 + \mu + 2T_{n_{\mathrm{sh}}})\delta_{n_{\mathrm{sh}}} + T_{n_{\mathrm{sh}}}\ e_b^{(\vartheta + 1)(\vartheta + 2)/2}/L_{n_{\mathrm{sh}}}^{\vartheta}\right) + n_s(1 + \eta)\left(m_{1t}(1 + \mu + \tau_t) + m_{2t}z(t_t)\right)`$ at $`\vartheta = \vartheta_{n_{\mathrm{sh}}}`$.

The numbers are positive where they divide or weigh ($`\mu`$, $`s_W`$, $`N_A`$, $`\alpha_1, \alpha_2, \alpha_3`$, $`\Psi_{\min}`$, $`\xi_k`$, each $`N_\pi`$, all thresholds). The numbers $`s_r`$, $`m_c`$, $`b_2`$, $`\zeta`$, $`\mu_1`$, $`g_{\max}`$ and all six constants of the test functions are at least 0. The order $`a`$ and each $`q_\pi`$ are integers, and each threshold $`t_{i,\pi}`$ rises in $`i`$. These are the closing conditions of the Lean proof.

## References

- S. Bai, T. Lepoint, A. Roux-Langlois, A. Sakzad, D. Stehlé and R. Steinfeld. [Improved security proofs in lattice-based cryptography: using the Rényi divergence rather than the statistical distance](https://eprint.iacr.org/2015/483). J. Cryptology, 2018.
- T. Prest. [Sharper bounds in lattice-based cryptography using the Rényi divergence](https://eprint.iacr.org/2017/480). ASIACRYPT 2017.
- J. Devevey, O. Fawzi, A. Passelègue and D. Stehlé. [On rejection sampling in Lyubashevsky's signature scheme](https://eprint.iacr.org/2022/1249). ASIACRYPT 2022.
- N. Ailon and B. Chazelle. [Approximate nearest neighbors and the fast Johnson–Lindenstrauss transform](https://doi.org/10.1145/1132516.1132597). STOC 2006.
