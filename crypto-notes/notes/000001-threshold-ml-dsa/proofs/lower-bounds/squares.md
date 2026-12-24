# The price of a nonce that is hidden by opened squares

Below is the proof of the bound from [How many opened squares a nonce needs](../../ideas/walls/opened-squares.md). With it come the model, the theorems, the price in bytes, quadratic generators and what each condition does.

Opening a square is a way for an MPC engine to draw a secret sign. The square becomes public, but which of its two roots the engine holds does not. For a nonce built from such signs, we prove that about $`\frac12\log_2(1+\Gamma)`$ signs are needed for each coordinate a signature shows, with $`\Gamma`$ being the nonce's variance divided by the variance of the honest noise. For $`\Gamma = 160`$ this comes to 3.665 signs per shown coordinate.

The bound restricts proofs in which the engine is ideal, the simulator's output on the opened list, the passes and the responses does not depend on the public key, and the key is hidden statistically. It sets a floor under the number of signs that such a proof must pay for. It does not attack or break any scheme. The chain of results closes with a corollary, proved in Lean, at the sizes of ML-DSA-65: an engine opens at least $`\frac12\log_2(1+\Gamma) - 0.002`$ squares per shown coordinate.

The Lean files live in [one folder](../../lean/LowerBounds/Squares). [One script](../../code/calc/bounds/squares.py) works out the prices, [another](../../code/calc/bounds/squares-checks.py) tests the inequalities on small cases, and [a third](../../code/calc/bounds/squares-quadratic.py) chooses sizes for the generators of section 7. The results come next, each with the evidence behind it.

| Result | Says | Evidence |
|-|-|-|
| Theorem 1 | $`m`$ opened squares leave at most $`2^m`$ nonces | Lean |
| Theorem 1, towers | roots of higher degree, over earlier roots, multiply their degrees | Lean |
| Lemma 3.2 | the last piece keeps its share | Lean |
| Theorem 2 | the leak of one pass | Lean |
| Theorem 3 | many attempts, a test that is exact on short shifts | Lean |
| Theorem 4 | the same for a clipped test and a bound on events | Lean |
| Corollary | the price at ML-DSA-65's sizes, to within 0.002 sign | Lean |
| Proposition 5 | a simulator that shows Gaussian responses, any test that does not read the noise, any one key | Lean |
| Section 6 | a model of Moulin's own test: 0.195 MB per party and signature | estimated, on a fitted pass chance; [a proof](squares-bytes.md#2-the-theorem) gives 0.12 MB for proofs that serve all shifts in a ball that holds those of 76% of stock keys, with a test that is exact near shift zero |
| Lemmas 7.1 to 7.3 | quadratic nonces keep Hermite mass, and mass on a pass shows in the joint divergence | proof; [a further proof](squares-quadratic.md#1-the-theorem) bounds the joint divergence of one pass, and a simulator's loss over many attempts where each attempt has edges of its own, also on a shared seed; for an edge that feeds several attempts the step to a simulator's loss is open, except for the term in which all attempts of a seed pass, when their rows are jointly orthonormal |

## 1. The model

**The engine.** Its secrets are *cells*, values in a field $`\mathbb{F}`$. A run fixes the cells and a list $`O`$ of opened values. Once $`O`$ is known, each entry of the list and each coordinate of the nonce is a fixed polynomial in the cells, and a fixed map reads the nonce as a real vector. The cells whose squares are opened are the *roots*, at most $`m`$ of them. The list is *triangular*: in some order, which need not be that of opening, each entry is one of the following.

1. The square of a root.
2. A masked value $`a\mathsf{u} + g`$, with a constant $`a \ne 0`$ and a *mask* $`\mathsf{u}`$, a cell that is no root and occurs neither in the polynomial $`g`$ nor in an earlier entry.
3. A value that the roots fix: two solutions of the earlier entries over the algebraic closure $`\bar{\mathbb{F}}`$ that have the same roots give it the same value. Public coins and repeated squares are of this kind.

The list *pins* the nonce if its solutions over $`\bar{\mathbb{F}}`$ give finitely many nonces. This is an assumption of the class: algebra alone ties the nonce to the roots. It leaves out cells that a dealer or the parties restrict by other means, such as private signs or short values that a party inputs and proves in range. Theorem 1 needs it, and so does each price in squares. Theorems 2 to 4 take as given a bound $`M`$ on the nonces that fit $`O`$, whatever its source. An adversary sees more, such as the public key and the commitment $`\mathbf{w}`$. We drop these, since a smaller view only lowers a divergence.

**An attempt.** The nonce $`\mathbf{x}`$ has $`K`$ real coordinates: 1,280 in an ML-DSA-65 signature, and 2,816 in designs that open $`\mathbf{w}`$ and publish $`\mathbf{t}`$. The key enters as a *shift* $`\pmb{\nu}`$, which stands for $`c\mathbf{s}`$. The honest noise $`\pmb{\zeta}`$ is Gaussian. We scale so that nonce and noise have variances $`\alpha = \Gamma/(1+\Gamma)`$ and $`\bar\alpha = 1 - \alpha`$, and write $`\varphi_x`$ for the density of $`\mathcal{N}(0, xI)`$, with $`\varphi = \varphi_1`$. The conditions are these.

- **Independence.** The run, the shift and the noise are independent.
- **Exact test.** The attempt passes with chance $`p_0e^\theta`$ for one constant $`p_0`$, where $`\theta = -(2\langle\mathbf{x}, \pmb{\nu}\rangle + \lVert\pmb{\nu}\rVert^2)/2\alpha`$. A pass shows $`\mathbf{z} = \mathbf{x} + \pmb{\nu} + \pmb{\zeta}`$.
- **Full variance.** $`\mathbb{E}\lVert\mathbf{x}\rVert^2 \ge \alpha K`$ over all runs, before the test.

**The proof.** The engine is ideal, so for one that encrypts its cells the bound binds the statistical step that follows. A real simulator reads the public key, which fixes the key. We ask that its output on the list, the passes and the responses does not: it is one distribution $`\Omega`$, whatever the shift. Its *loss* is the relative entropy $`\mathrm{KL}`$ of the real view from $`\Omega`$, in nats. A bound on a Rényi divergence of order above 1 bounds it too.

## 2. Counting nonces

**Theorem 1.** If a triangular list with $`m`$ roots pins the nonce, at most $`2^m`$ nonces fit it.<sup>[Lean](../../lean/LowerBounds/Squares/Statement/Count.lean)</sup>

*Proof.* Fix values for all roots in $`\bar{\mathbb{F}}`$, and let $`V_i`$ be the solutions of the first $`i`$ entries with these roots. We claim that $`V_i`$ is empty or the image of a polynomial map on all of $`\bar{\mathbb{F}}^{\text{cells}}`$. This holds for $`V_0`$. An entry of the first or third kind is constant on $`V_{i-1}`$, so it keeps all of it or none. For a masked entry with opened value $`o`$, replace the mask by $`(o - g)/a`$. The mask occurs in no earlier entry and is no root, so this polynomial map sends $`V_{i-1}`$ into itself, its image solves the new entry, and it fixes each point that already does. So $`V_i`$ is the image of $`V_{i-1}`$.

Each coordinate of the nonce is thus a polynomial $`G`$ on an affine space with finitely many values $`o_1, o_2, \dots`$ The product of the $`G - o_j`$ vanishes everywhere, so over an infinite field it is the zero polynomial, and one factor is zero. So the roots fix the nonce. In a field each root has at most two values, given its square. $`\square`$

In odd characteristic the bound is met by $`m`$ nonzero cells whose squares are opened and which are the nonce.

**Towers.** Let the roots be ordered, and let root $`j`$ have an opened value that is a monic polynomial in it of degree $`d_j \ge 1`$, with coefficients that are polynomials in the earlier roots. Such an entry is of the third kind, so the roots still fix the nonce. Given the earlier roots, root $`j`$ has at most $`d_j`$ values, so at most $`\prod_jd_j`$ nonces fit the list.<sup>[Lean](../../lean/LowerBounds/Squares/Statement/Tower.lean)</sup> An opened cube hides $`\log_23`$ bits at most, and a square of a square hides two bits with two opened values of degree two.

## 3. One pass

Draw the shift from $`\pi = \mathcal{N}(0, \alpha^2\chi I)`$ for some $`\chi \gt 0`$. In units of the nonce's variance the shift has variance $`\epsilon^2 = \alpha\chi`$, so $`\chi = \epsilon^2(1 + 1/\Gamma)`$. The Lean files write $`h`$ for $`\chi`$.

**Theorem 2.** Let at most $`M`$ nonces fit each list $`O`$, and let $`Q`$ be the distribution of $`(\pmb{\nu}, O, \mathbf{z})`$ on a pass. For every distribution $`\Omega`$ of $`(O, \mathbf{z})`$,<sup>[Lean](../../lean/LowerBounds/Squares/Statement/Leak.lean)</sup>

```math
\mathrm{KL}(Q \Vert \pi \otimes \Omega) \ge \kappa\left(\frac K2\ln(1+\Gamma) - \ln M\right), \qquad \kappa = \frac{\chi}{1+\chi}.
```

With Theorem 1, $`\ln M = m\ln 2`$. If coordinate $`i`$ has its own ratio $`\Gamma_i`$ and full variance, and is scaled as above, the capacity becomes $`\sum_i\frac12\ln(1+\Gamma_i)`$. The left side includes the change that a pass makes to the distribution of the shift, which no view of one pass shows. So it does not bound the simulator's own loss at a shift, and Theorem 3 does. The proof has four steps.

**Lemma 3.1 (a tilt is a shift).** Put $`\mathbf{u} = -\pmb{\nu}/\alpha`$, which has density $`\varphi_\chi`$, and call $`\mathbf{g} = \mathbf{z} + \mathbf{u}`$ the *total*. Then

```math
e^{\theta}\varphi_{\bar\alpha}(\mathbf{z} - \mathbf{x} - \pmb{\nu}) = \varphi(\mathbf{z})\frac{\varphi_{\bar\alpha}(\mathbf{g} - \mathbf{x})}{\varphi(\mathbf{g})}.
```

*Proof.* Write $`\mathbf{z} - \mathbf{x} - \pmb{\nu} = (\mathbf{g} - \mathbf{x}) - \bar\alpha\mathbf{u}`$, expand the square, and use $`\alpha + \bar\alpha = 1`$. $`\square`$

So against independent $`\mathbf{z} \sim \varphi`$ and $`\mathbf{u} \sim \varphi_\chi`$, a pass has a density $`F(O, \mathbf{z} + \mathbf{u})`$ that reads only the list and the total. It is proportional to the sum of $`\Pr[\text{run}]\varphi_{\bar\alpha}(\mathbf{g} - \mathbf{x})/\varphi(\mathbf{g})`$ over the runs that open $`O`$. Each rejection theorem of the Moulin family starts from [the same identity](../../ideas/test-hidden/signs-on-lines.md).

**Lemma 3.2 (the last piece keeps its share).** Let $`\mathcal{N}_x`$, $`x \ge 0`$, be distributions on an abelian group, a standard Borel space with measurable addition, with $`\mathcal{N}_x \ast \mathcal{N}_y = \mathcal{N}_{x+y}`$ and $`\mathcal{N}_0`$ the point at zero. Let $`Q`$ have a density $`F(O, \mathbf{z} + \mathbf{u})`$ against a finite measure on labels $`O`$ times $`\mathcal{N}_1 \otimes \mathcal{N}_\chi`$. Then for every $`\Omega`$,<sup>[Lean](../../lean/LowerBounds/Squares/Proof/Piece.lean)</sup>

```math
\mathrm{KL}(Q_{O,\mathbf{g}} \Vert Q_O \otimes \mathcal{N}_{1+\chi}) \le (1 + 1/\chi)\ \mathrm{KL}(Q_{O,\mathbf{z},\mathbf{u}} \Vert \Omega \otimes \mathcal{N}_\chi).
```

*Proof.* Cut the total into independent pieces of any sizes that sum to $`1 + \chi`$, and reweight them by $`F(O, \text{their sum})`$. Let $`D(x)`$ be the divergence of a partial sum of size $`x`$ from $`\mathcal{N}_x`$, given $`O`$. Let $`I(x, y)`$ be the divergence of a next piece of size $`y`$ from $`\mathcal{N}_y`$, given $`O`$ and the partial sum of size $`x`$.

1. $`D(x + y) = D(x) + I(x, y)`$. This is the chain rule, since the density of the pair reads only its sum.
2. $`I(x, y) \le I(x', y)`$ for $`x \le x'`$. Condition also on a further piece of size $`x' - x`$. Forgetting it can only lower the divergence, and the densities read it only through the sum of size $`x'`$.
3. Take $`y = \chi/l`$ for a whole number $`l`$. From 0, at most $`1/y + 1`$ steps of size $`y`$ pass 1 and each starts at or below it, so $`D(1) \le (1/y + 1)I(1, y)`$. From 1, exactly $`l`$ steps reach $`1 + \chi`$, so $`l \cdot I(1, y) \le I(1, \chi)`$. (The case $`l = 1`$ shows that $`D(1)`$ is finite if $`I(1, \chi)`$ is.) As $`l`$ grows, $`D(1) \le I(1, \chi)/\chi`$.
4. So $`D(1 + \chi) \le (1 + 1/\chi)I(1, \chi)`$, and by the chain rule $`I(1, \chi)`$ is the least divergence over $`\Omega`$. $`\square`$

For equal pieces this is Han's inequality for relative entropy ([Madiman and Tetali, 2010](https://arxiv.org/abs/0901.0044), section IX, treat such inequalities in general). The classical form is the tensorization of relative entropy against a product measure ([Raginsky and Sason, 2014](https://arxiv.org/abs/1212.4663), Proposition 3.1.2), and a continuous one follows from Lemma 11 of [Lehec (2013)](https://arxiv.org/abs/1006.3028), where the optimal drift is a martingale. For Gaussians it says that added noise contracts the divergence from the standard normal, which also follows from the entropy power inequality.

**Lemma 3.3 (the decoder).** Put $`X = 1 + \alpha\chi`$. On a pass a nonce $`\mathbf{x}`$ is reweighted by $`e^{\mathsf{gain}(\mathbf{x})}`$ with $`\mathsf{gain}(\mathbf{x}) = \chi\lVert\mathbf{x}\rVert^2/2X - \frac K2\ln X`$, and given $`\mathbf{x}`$ the total is normal with mean $`(1+\chi)\mathbf{x}/X`$ and variance $`(1+\chi)\bar\alpha/X`$. The left side of Lemma 3.2 is at least $`\mathbb{E}_Q\mathsf{score}(\mathbf{x}) - \ln M`$, where

```math
\mathsf{score}(\mathbf{x}) = \frac K2\left(\ln\frac{X}{\bar\alpha} - 1 + \frac{\bar\alpha}{X}\right) + \frac{(1+\chi)\lVert\mathbf{x}\rVert^2}{2X^2} \ge 0.
```

*Proof.* The first claims complete the square in $`\varphi_{\bar\alpha}(\mathbf{g} - \mathbf{x})\varphi_{1+\chi}(\mathbf{g})/\varphi(\mathbf{g})`$. For any test function $`\Psi`$, Gibbs' inequality gives $`\mathrm{KL}(\mu_1 \Vert \mu_0) \ge \mathbb{E}_{\mu_1}\Psi + 1 - \mathbb{E}_{\mu_0}e^\Psi`$. Let $`e^{\Psi(O, \mathbf{g})}`$ be $`1/M`$ times the sum, over the nonces that fit $`O`$, of the density of their normal distribution against $`\varphi_{1+\chi}`$. Its mean under $`\varphi_{1+\chi}`$ is at most 1. Keeping only the true nonce's term, $`\Psi`$ is at least the logarithm of that density less $`\ln M`$, and the mean of that logarithm is the score. $`\square`$

*Proof of Theorem 2.* The weight $`e^{\mathsf{gain}}`$ grows with $`\lVert\mathbf{x}\rVert^2`$, so $`\mathbb{E}_Q\lVert\mathbf{x}\rVert^2 \ge \mathbb{E}\lVert\mathbf{x}\rVert^2 \ge \alpha K`$. As $`1 + \chi \ge X`$, the mean score is at least $`\frac K2(\ln(1+\Gamma) + \ln X - 1 + 1/X)`$, and $`\ln X \ge 1 - 1/X`$. Lemmas 3.1 and 3.2 finish the proof. With a ratio for each coordinate, the gain and the lower bound on the score from $`1 + \chi \ge X_i`$ read the same form $`\sum_i x_i^2/X_i`$, and nothing else changes. $`\square`$

## 4. Many attempts and short shifts

No working test is exact at every shift: the shift $`-\mathbf{x}`$ forces $`p_0 \le e^{-K/2}`$, about $`2^{-2031}`$. So let the test be exact on *short* shifts, of length at most $`B\sqrt\alpha`$. Let $`J`$ attempts share one run, with at most $`M`$ tuples of nonces for each list $`O`$. Each nonce has full variance and length at most $`Y\sqrt\alpha`$. Given the run and the shifts, the tests and noises are independent. The run fixes all nonces before any test, so an engine that reuses signs after a failure lies outside Theorems 3 and 4. Proposition 5 covers it for simulators that show Gaussian responses, with the coins of the tests in the run and the passes in the list. The view is $`O`$, the set $`\Lambda`$ of passes and their responses. At shift zero, $`Jp_0`$ attempts pass on average. For $`\chi \gt 0`$ put

```math
\mathsf{tail} = e^{-B^2/4\chi + (K/2)\ln 2 + \chi Y^2}, \qquad \mathsf{base} = \frac K2\ln(1 + \chi\Gamma), \qquad \mathsf{cap} = \frac{B^2}{2\alpha\chi} + \mathsf{base},
```

```math
\mathsf{slack} = J\mathsf{tail}\left(1 + (1+\mathsf{tail})^J(J\mathsf{cap} + K + 2\chi Y^2 + \mathsf{base})\right).
```

**Theorem 3.** Let one $`\Omega`$ be within $`L`$ nats of the view for every list of short shifts, and let $`\mathsf{tail} \le 1`$. Then<sup>[Lean](../../lean/LowerBounds/Squares/Statement/Many.lean)</sup>

```math
\kappa\left((1 - J\mathsf{tail})e^{-K\chi^2/2}\cdot Jp_0\cdot\frac K2\ln(1+\Gamma) - (1+\mathsf{tail})^J\ln M\right) \le L + \mathsf{slack}.
```

Set $`\chi = B^2/4K`$. Putting in the values of unaided Moulin's shift bound ($`B = 0.05226`$, $`Y = 67`$, $`\Gamma = 160`$, $`J = 2^{64}`$, $`2^{59}`$ passes), one finds that $`\kappa`$ is $`2^{-22}`$, $`\mathsf{tail}`$ is $`2^{-2655}`$ and the slack is $`2^{-2514}`$. These values oblige a proof with $`L = 1`$ to use $`\frac12\log_2(1+\Gamma)`$ signs per shown coordinate, less $`10^{-9}`$.<sup>[computed](../../code/calc/bounds/squares.py)</sup> An exact test already caps the nonce's length: $`B`$ times the length of the longest nonce, in deviations, is at most $`\ln(1/p_0) + B^2/2`$. Up to this value of $`B`$, the test seldom passes, which accounts for the large number of attempts, and the nonces it admits are shorter than 67 deviations. Moulin's nonce stretches to 555, and the clipped test it uses satisfies the theorem at the shorter shifts of the next subsection.

*Proof.* The idea is to extend the experiment to long shifts as a measure, apply section 3 there, and compare by one test function.

1. *Tails.* On long shifts $`1 \le e^{\lVert\mathbf{u}\rVert^2/4\chi - B^2/4\chi}`$, and $`e^{\langle\mathbf{x}, \mathbf{u}\rangle + \lVert\mathbf{u}\rVert^2/4\chi}\varphi_\chi(\mathbf{u})`$ is $`2^{K/2}e^{\chi\lVert\mathbf{x}\rVert^2}`$ times the density of $`\mathcal{N}(2\chi\mathbf{x}, 2\chi I)`$. As $`\theta \le \langle\mathbf{x}, \mathbf{u}\rangle`$, each $`G \ge 0`$ has $`\int_{\text{long}}e^\theta G d\pi \le \mathsf{tail}\mathbb{E}G`$ under that normal distribution. The same lines with $`\mathbf{x} = 0`$ give $`\pi(\text{long}) \le \mathsf{tail}`$.
2. *The extended measure.* For a run and an attempt $`j`$, let $`\mathsf{pass}_j = p_0e^{\mathsf{gain}(\mathbf{x}_j)}`$ be the integral of $`p_0e^\theta`$ over all shifts, and $`\mathsf{fail}_j`$ that of $`1 - p_0e^\theta`$ over short ones. Since $`p_0 \le 1`$, their sum lies in $`[1 - \mathsf{tail}, 1 + \mathsf{tail}]`$. Let $`\tilde Q`$ have labels $`(O, \Lambda)`$ and the density $`F(O, \Lambda, \mathbf{z} + \mathbf{u})`$ that sums, over runs, $`\Pr[\text{run}]\prod_{j \notin \Lambda}\mathsf{fail}_j\prod_{j \in \Lambda}p_0\varphi_{\bar\alpha}(\mathbf{g}_j - \mathbf{x}_j)/\varphi(\mathbf{g}_j)`$. Let $`U`$ say that $`\mathbf{u}_j`$ is short for all $`j \in \Lambda`$. By Lemma 3.1, $`\tilde Q`$ on $`U`$ is the real experiment with shifts drawn from $`\pi^J`$ and kept if all are short, for functions that read only the blocks in $`\Lambda`$. Its mass there is at least $`1 - J\mathsf{tail}`$.
3. *Lower bound.* Let $`\bar F(O, \Lambda, \mathbf{z})`$ be the mean of $`F`$ over $`\mathbf{u}`$ and $`\Psi = \ln(F/\bar F)`$. Lemmas 3.2 and 3.3 hold for finite measures, so $`\int\Psi d\tilde Q`$ is at least $`\kappa`$ times $`\int\sum_{j \in \Lambda}\mathsf{score}(\mathbf{x}_j)d\tilde Q - (1+\mathsf{tail})^J\ln M`$. Summing over $`\Lambda`$, the integral is the mean of $`\sum_j\mathsf{pass}_j\mathsf{score}(\mathbf{x}_j)\prod_{i \ne j}(\mathsf{pass}_i + \mathsf{fail}_i)`$. Each product is at least $`1 - J\mathsf{tail}`$. As in Theorem 2, $`\mathbb{E}[\mathsf{pass}_j\mathsf{score}] \ge \mathbb{E}[\mathsf{pass}_j]\frac K2\ln(1+\Gamma)`$, and Jensen's inequality gives $`\mathbb{E}[\mathsf{pass}_j] \ge p_0e^{-K\chi^2/2}`$.
4. *A cap on the test function.* For one run, the ratio of its term in $`F`$ to its term in $`\bar F`$ is the density of $`\mathbf{u}`$ given nonce and response, a normal of variance $`\chi/(1 + \chi\Gamma)`$, against $`\varphi_\chi`$. That is at most $`\exp\sum_{j \in \Lambda}(\lVert\mathbf{u}_j\rVert^2/2\chi + \mathsf{base})`$, whatever the mean. So $`\Psi`$ obeys the same cap, which is at most $`J\mathsf{cap}`$ on $`U`$.
5. *On $`U`$.* Cut $`\Psi`$ below at $`-\mathsf{n}`$, which makes it bounded. Gibbs' inequality at each short list of shifts gives $`L \ge \mathbb{E}\Psi + 1 - \mathbb{E}_\Omega e^\Psi`$. Integrate over the kept shifts. For each view, $`e^\Psi`$ has integral at most $`1 + e^{-\mathsf{n}}`$ against $`\pi^J`$. So $`\int_U\Psi d\tilde Q \le L + J\mathsf{tail}`$ as $`\mathsf{n}`$ grows.
6. *Off $`U`$.* There the cap is at most the sum, over long $`j \in \Lambda`$, of $`J\mathsf{cap} + \lVert\mathbf{u}_j\rVert^2/2\chi + \mathsf{base}`$. By step 1 each term has integral at most $`(1+\mathsf{tail})^J\mathsf{tail}(J\mathsf{cap} + K + 2\chi Y^2 + \mathsf{base})`$. $`\square`$

The form with a ratio for each coordinate holds too. The capacity and $`\mathsf{base}`$ become sums, and $`\alpha`$ in the cap is the least share of any coordinate. Lengths are measured in each coordinate's own deviation of the nonce, each coordinate has full variance, and the ratios may be any positive numbers.<sup>[Lean](../../lean/LowerBounds/Squares/Statement/Many.lean)</sup>

### A clipped test and a bound on events

A working test clips its exponent and passes with chance $`p_0e^{\min(\theta, \vartheta)}`$. Without a clip, full variance would force $`p_0 \le e^{B^2/2 - B\sqrt K}`$, which is 0.063 at unaided Moulin's $`B`$. On shifts of length up to $`B' = \vartheta/Y`$ nothing is clipped, since $`\theta \le YB'`$. Proofs by Rényi divergence also end in a bound on events with an additive error.

**Theorem 4.** In Theorem 3, replace the loss by this: for all short shifts and all events, $`\Pr_{\mathrm{real}} \le C_0\Omega^\iota + \epsilon_0`$ with $`0 \lt \iota \le 1`$. Then the bound holds with $`L = C_0/\iota + \epsilon_0J\mathsf{cap}`$. The form with a ratio for each coordinate holds here too.<sup>[Lean](../../lean/LowerBounds/Squares/Statement/Many.lean)</sup>

*Proof.* Only step 5 changes. Fix short shifts and let $`Z = \mathbb{E}_\Omega e^\Psi`$. Then $`\Omega(\Psi \gt x) \le e^{-x}Z`$, so the mean of the positive part of $`\Psi`$ is at most $`\int_0^{J\mathsf{cap}}(C_0e^{-\iota x}Z^\iota + \epsilon_0)dx`$. Now $`Z^\iota \le 1 - \iota + \iota Z`$, whose integral over the kept shifts is at most 1. $`\square`$

For a clipped test, read $`B'`$ for $`B`$. The Lean statements have no clip, and need none on these shifts.

**Corollary.** Let $`K = 2816`$, $`J \le 2^{64}`$, $`Jp_0 \ge 2^{59}`$, $`1 \le \Gamma \le 2^{20}`$, $`2^{-22} \le B \le 1`$ and $`BY \le 2816`$. Let $`L \le 2`$, or $`C_0/\iota \le 1.9`$ and $`\epsilon_0 \le 2^{-100}`$. Then an engine opens at least $`\frac12\log_2(1+\Gamma) - 0.002`$ squares per shown coordinate.<sup>[Lean](../../lean/LowerBounds/Squares/Statement/Many.lean)</sup>

The hypotheses can be met at these sizes. Round each coordinate of a Gaussian nonce to a grid of step $`2^{-191}`$ and write it with 200 signs. At $`\Gamma = 1`$, $`p_0 = 1/2`$, $`J = 2^{60}`$ and $`B = 2^{-22}`$, every event then has a real chance within $`2^{-100}`$ of its chance under a Gaussian simulation.<sup>[Lean](../../lean/LowerBounds/Squares/Witness/Price.lean)</sup> The same engine meets them at $`\Gamma = 160`$.<sup>[Lean](../../lean/LowerBounds/Squares/Witness/Ratio.lean "LowerBounds.Squares.Witness.Ratio.meets")</sup> Its signs are digits of a Gaussian value and are not uniform, so no opened square draws them. The engine shows only that the corollary is not empty.

Moulin's [rejection theorem](../moulin-signing.md#3-tools) has the form of Theorem 4, with $`C_0 = 1.0022`$, $`J = 2^{60}`$, $`p_0`$ from $`1/2`$ to 0.617, $`\iota = 511/512`$, $`\epsilon_0 = 2^{-139}`$, $`\vartheta = 9B`$ and $`\Gamma = 160`$, so $`L = 1.004`$, and $`B' = 8.47 \cdot 10^{-4}`$ at $`Y = 555`$ lies in the range of the corollary, with $`\kappa = 2^{-34}`$. Any nonce from squares with a theorem of that reach needs $`\frac12\log_2 161 = 3.665\dots`$ signs per shown coordinate, less $`10^{-10}`$ if its length is capped at $`Y = 555`$ as Moulin's is, and less 0.005 if the cap is $`10^7`$.<sup>[computed](../../code/calc/bounds/squares.py)</sup> Moulin's own test is exact only to a relative $`2^{-41}`$. On an ideal engine, unaided Moulin's list in four rounds is triangular, pins the nonce and joins the view of its rejection theorem, which covers the exact test, so the bound reaches it.<sup>[proof](squares-moulin.md#2-all-short-shifts)</sup>

### Which noise counts?

In Moulin the noise is each party's [*dither*](../../ideas/test-hidden/moulin-unaided.md), the Gaussian noise under which it switches its nonce share to modulus $`q`$. Moulin's theorem credits only part of it, and the rest hides the commitment. More noise only helps a simulator, so a proof that credits the whole dither needs fewer signs. Table 1 gives that smaller figure, with one ratio for each part of the nonce, as capacities for a continuous Gaussian. For the rounded discrete dither, with Moulin's test and filter, the count is proved at 2.95 and 2.86 signs (standard key, small and large parameter set) and 3.09 and 2.86 (lopsided key), over $`2^{59}`$ passes in at most $`2^{60}`$ attempts, for nonces bounded as Moulin's are, which independent batches of at most 32 attempts fix before their tests, and for proofs that cover the key zero and one unit key in each polynomial and that lose at most 10 nats at shift zero, or 0.68 nats with any key-free simulator, or bound events as Moulin's does.<sup>[proof](squares-moulin.md#4-the-real-test-and-a-whole-dither)</sup> On the same terms, with only the share that Moulin's theorem credits, the count is 3.66 for the standard key.<sup>[proof](squares-moulin.md#4-the-real-test-and-a-whole-dither)</sup> The option of [narrower dithers](../../specs/moulin-unaided.md#12-options-and-variants) lies outside these figures. If several honest parties add noise, their sum counts.

**Table 1.** Signs per shown coordinate at unaided Moulin's widths, with one whole dither as the noise ([computed](../../code/calc/bounds/squares.py)), for the standard key and the [lopsided key](../../ideas/test-hidden/moulin-keys.md#lopsided-keys), in the [small and large parameter sets](../../specs/moulin-signing.md). Unaided Moulin spends [22 signs](../../specs/moulin-signing.md#41-a-block-of-four-nonces) per coordinate in each attempt, or 38.8 per coordinate of a signature at 17 signers, where an attempt signs with [chance 0.567](../../specs/moulin-signing.md#73-assembly).

| Key, parameter set | Ratio, first part | Ratio, second part | Signs |
|-|-|-|-|
| standard, small | 36.1 | 90.1 | 2.96 |
| standard, large | 28.5 | 86.0 | 2.87 |
| lopsided, small | 56.5 | 90.1 | 3.10 |
| lopsided, large | 58.8 | 47.6 | 2.87 |

## 5. Proofs for the key's own shifts

Theorems 3 and 4 are stated for proofs that cover all short real shifts, independently attempt by attempt. Yet a proof is obliged to cover $`c\mathbf{s}`$ for one key only, and these shifts are confined to a subspace of dimension 256. For simulators that output Gaussian responses, Proposition 5 settles the matter.

**Proposition 5.** Fix any key, and count the challenges among the opened values, so that at most $`M`$ tuples of nonce plus shift fit each list $`O`$. Let the run fix a pass chance for each attempt, of any form, and let tests and noises be independent given the run. Let $`\Omega`$ draw $`O`$ and $`\Lambda`$ in any way, and each shown response afresh from $`\varphi`$. If the loss is at most $`L`$ and $`Q_s`$ attempts pass on average, then $`\ln M \ge Q_s\frac K2\ln(1+\Gamma) - L - \sqrt{KQ_sL}`$. Neither full variance nor a cap on the nonce's length is needed.<sup>[Lean](../../lean/LowerBounds/Squares/Statement/Normal.lean)</sup>

*Proof.* Apply Gibbs' inequality to two test functions whose exponentials have mean at most 1 under $`\Omega`$. For the first, $`e^\Psi`$ is $`1/M`$ times the sum, over the tuples $`(\mathbf{y}_j)`$ that fit $`O`$, of $`\prod_{j \in \Lambda}\varphi_{\bar\alpha}(\mathbf{z}_j - \mathbf{y}_j)/\varphi(\mathbf{z}_j)`$. Keeping only the true tuple's term gives $`L \ge Q_s\frac K2(\ln(1+\Gamma) - 1) + S - \ln M`$, where $`S`$ is the mean of $`\frac12\sum_{j \in \Lambda}\lVert\mathbf{z}_j\rVert^2`$. The second is the sum over passes of $`\frac K2\ln(1+x) - \frac x2\lVert\mathbf{z}_j\rVert^2`$ for some $`x \gt 0`$, which gives $`L \ge Q_s\frac K2\ln(1+x) - xS`$. Add $`1/x`$ times the second bound to the first, and use $`\ln(1+x) \ge x - x^2/2`$. So $`\ln M \ge Q_s\frac K2\ln(1+\Gamma) - Q_sKx/4 - L(1 + 1/x)`$, which is the form in Lean, and $`x = 2\sqrt{L/KQ_s}`$ is best. $`\square`$

The simulators of the Moulin family draw their own nonce at shift zero, so they lie outside this case. The count stands for them too, within 0.002 signs, if batches are independent, $`3 \le \Gamma \le 2^{26}`$ ($`2^{17}`$ for integer noise) and the loss is at most 10 nats at one unit key in each polynomial. Take any simulator whose output on lists, challenges, passes and responses does not read the public key. For it the count stands within 0.024 signs on the same range, for passes with integer coordinates below $`2^{19}`$ in the first part and below $`\gamma_2`$ in the second (FIPS 204's low-order rounding range, $`(q-1)/32`$ for ML-DSA-65), if the loss is under 0.68 nats or a bound on events like Moulin's holds, and up to $`\Gamma = 2^{13}`$ for a loss of up to 5 nats, on typical keys and passes of typical length. These figures take $`2^{59}`$ passes in at most $`2^{63}`$ attempts, the reference widths, uniform challenges, batches of up to 1,024 attempts, an exact test and, at shift zero, a nonce free of the key. With Moulin's filter, test and widths and $`2^{60}`$ attempts, the first figure holds within 0.006 signs up to a loss of 10 nats, and within 0.003 up to 3 nats, on the standard key, for nonces bounded as Moulin's are, which independent batches of at most 32 attempts fix before their tests.<sup>[proof](squares-moulin.md#4-the-real-test-and-a-whole-dither)</sup> Filters at a typical key are open. With $`T`$ signers the figure 0.024 worsens fast at small $`\Gamma`$, and is void below about 9 at $`T = 17`$. Two keys that differ by one unit in one coefficient have shifts that differ by a rotation of $`c`$. If the view does not tell such keys apart, the nonce's blurred density is flat along each step of a fine lattice, and so is nearly Gaussian. [The key's own shifts](key-shifts.md) proves this, also for typical keys alone and for nonces that read the key, and sketches the two ways out on the lattice.<sup>[proof](key-shifts.md)</sup>

## 6. From signs to bytes

As $`\Gamma`$ goes to 0, the theorems impose nothing. The verifier makes a small $`\Gamma`$ cost passes. Each of the $`T`$ signers adds noise, and the sum is capped by the norm bound and the hints. The model is of one party in an engine like unaided Moulin's, for one signature, averaged over a full batch. One signer is honest and the rest are corrupt, and $`\Gamma`$ is accordingly measured against one party's noise. The model's figures are estimates for a test of Moulin's kind. After Table 3 come the premises behind them and a proved bound that stands in for one of those premises.<sup>estimated</sup>

| Input | Value | Source |
|-|-|-|
| bits per sign | 114 for an encrypted value, plus 46, 48, 50 or 51 for a share of a decryption at 3, 17, 67 or 128 signers | Unaided Moulin's engine: [sizes](../../specs/moulin-unaided-engine.md#8-sizes), 233,472 bytes for 16,384 slots, and [bt](../../specs/moulin-unaided-engine.md#2-parameters) |
| bits per coordinate and attempt | 158: an encrypted mask and one opened value of 44 bits, which tie the nonce to the key | [Unaided Moulin's engine](../../specs/moulin-unaided-engine.md#8-sizes) |
| shift bound | $`B^2 = \sum_jB_j^2(1 + T/\Gamma_j)`$ over the two parts | the total width of a part is fixed, and the nonce has the fraction $`\Gamma_j/(\Gamma_j + T)`$ of its variance |
| $`B_1`$, $`B_2`$ | 0.0080, 0.0424 (standard key); 0.0244, 0.0258 (lopsided key) | Unaided Moulin's $`B`$ over the total widths of its small parameter set at the most signers that it serves (40 and 32) |
| chance of a signature | $`p = 0.93e^{-9\hat B}`$ with $`\hat B^2 = \sum_jB_j^2(1 + T/\Gamma_j)(1 + 1/\Gamma_j)`$ | fitted: $`0.93e^{-9B}`$ is 0.581 at unaided Moulin's $`B`$, where an attempt signs with [chance 0.579](../../specs/moulin-signing.md#73-assembly) at 3 signers |

Only passes pay for signs, which no engine of ours achieves, and each attempt pays for its tie. For an engine that recycles the signs of failed attempts, the count is shown only in Proposition 5 and, within a batch, in [the key's own shifts](key-shifts.md). The figure holds only at this engine's prices, and the theorems carry only its part for signs. At 17 signers a sign has 162 bits, so the cost is $`81\sum_jK_j\log_2(1+\Gamma_j) + 158K/p`$ bits, with $`K_1 = 1280`$ and $`K_2 = 1536`$. Table 2 takes its least value over a ratio for each part, and unequal ratios inside a part gain nothing, by convexity. The factor $`1 + 1/\Gamma_j`$ in $`p`$ is there since a proof sees the nonce through nonce plus noise, against which the squared length of the rescaled shift is that much larger. For the standard key at 17 signers the least value lies near the ratios 1.6 and 12.6, at 1.33 signs per coordinate, which make 0.076 MB of the total. The first part holds 3% of the squared shift, so noise there is nearly free.

**Table 2.** The least MB that a party sends per signature ([computed](../../code/calc/bounds/squares.py) from the model).

| Form | 3 signers | 17 | 67 | 128 |
|-|-|-|-|-|
| standard key | 0.157 | 0.195 | 0.237 | 0.260 |
| lopsided key | 0.155 | 0.198 | 0.244 | 0.270 |
| standard key, one ratio for both parts | 0.169 | 0.214 | 0.263 | 0.289 |
| standard key, no factor $`1 + 1/\Gamma_j`$ in $`p`$ | | 0.187 | | |
| standard key, widths and factor 0.908 of 17 signers | | 0.208 | | |
| standard key, hidden values of 44 bits | | 0.109 | | |
| standard key, 44 bits per sign and 44 per coordinate of an attempt | | 0.054 | | |
| standard key, failed attempts pay their signs too | | 0.281 | | |

**Table 3.** What a party sends per signature, in MB. The model's row is computed here, the proved bound is that of [squares-bytes](squares-bytes.md#2-the-theorem), and the designs' figures come from the cost scripts of [unaided Moulin](../../code/calc/moulin/costs.py), of [helped, majority and packed Moulin](../../code/calc/moulin/majority-costs.py) and of [Graupel](../../code/calc/graupel/costs.py), beside which [the benchmarks](../../benchmarks/README.md#results) give runs. The last four rows lie outside the model.

| Design | 3 of 5 | 17 of 25 | 67 of 100 |
|-|-|-|-|
| the model, standard key | 0.16 | 0.19 | 0.24 |
| the proved bound, standard key | 0.076 | 0.12 | 0.16 |
| Unaided Moulin | 3.32 | 3.44 | 3.95 |
| Unaided Moulin, lopsided key | 3.02 | 3.13 | 3.70 |
| Helped Moulin (13 of 25 in the middle column) | 0.985 | 1.37 | |
| Majority Moulin | 0.725 | 1.30 | 1.43 |
| Packed Moulin | | 0.363 | 0.187 |
| Graupel | 0.0161 | 0.0205 | 0.0440 |

The model rests on three premises. The first is the form of $`B`$ given in the table of inputs. The second is the pass chance $`p`$, fitted to Moulin's test at one point: [the script](../../code/calc/bounds/squares.py) checks that $`0.93e^{-9B}`$ is 0.581 at unaided Moulin's $`B`$. The third is that a proof at such small ratios has the form of Theorem 4, with constants like those at 160. Table 2 and the model's row in Table 3 rest on all three. For proofs that serve all shifts up to $`B`$ at a small loss, also under a test that is exact near shift zero, on independent batches, [a proved bound on the pass chance](squares-bytes.md#2-the-theorem) takes the place of $`p`$. At 17 signers a party then sends at least 0.147 MB under the first premise, and at least 0.120 MB at the reference widths and the mean shift of a stock key. The model leaves out MACs, checks on cheaters and the fixed part of a batch, and counts only the cost of signs and ties. With them, unaided Moulin sends 0.68 MB at 17 of 25 even if the nonce is free (standard key, batches of 140 attempts; 0.65 at 3 of 5 and 0.78 at 67 of 100), 0.49 with [products by carries](../../specs/moulin-unaided-engine.md#44-multiply-by-carries-optional) and 0.43 by carries in three rounds.<sup>[computed](../../code/calc/obstacles/third_engine.py)</sup> So this engine stays 2.2 to 3.5 times above the 0.195 MB of Table 2.

## 7. Generators of degree two

A generator that stretches a few hidden signs leaves the class under an assumption: its nonces are few, but an efficient adversary should not notice. The cheapest candidate has degree two. Take a simple graph on $`m`$ hidden signs $`\varepsilon_a`$, a public sign $`\varsigma_e`$ for each edge $`e = \lbrace a, a'\rbrace`$, and a real matrix $`W`$ with $`K`$ orthonormal rows and columns $`W_e`$. The nonce is $`\mathbf{x} = \sqrt\alpha\sum_e\varsigma_e\varepsilon_a\varepsilon_{a'}W_e`$, and all signs are uniform and independent. Let $`F\varphi`$ be the density of $`\mathbf{x} + \pmb{\zeta}`$ given the public signs. Its *mass* $`\mathcal{M}_i`$ is the squared norm in $`L^2(\varphi)`$ of the part of $`F`$ of Hermite degree $`i`$. A Gaussian has none. Put $`G_e = \lVert W_e\rVert^2`$ and $`\mathsf{d} = K/m`$, and call a set of edges *even* if it meets each vertex an even number of times.

**Lemma 7.1.** $`\mathbb{E}_\varsigma \mathcal{M}_i \ge \alpha^i\sum_\Phi\prod_{e \in \Phi}G_e`$ over even sets $`\Phi`$ of $`i`$ edges, and $`\mathbb{E}_\varsigma \mathcal{M}_4`$ holds $`\alpha^4\sum_eG_e^4/6`$ more.<sup>proof</sup>

*Proof.* By Mehler's formula $`\mathcal{M}_i = \alpha^i\lVert\Theta\rVert^2/i!`$, where $`\Theta`$ is the mean over the hidden signs of the Hermite tensor of order $`i`$ at $`\mathbf{x}/\sqrt\alpha`$. As $`WW^\top = I`$, the generating function $`e^{\langle\mathbf{a}, \mathbf{y}\rangle - \lVert\mathbf{a}\rVert^2/2}`$ shows that $`\Theta`$ is the $`i`$-th tensor power of $`W\mathrm{diag}(\varsigma)`$, applied to the mean Hermite tensor of the edge products. A tuple of edges with multiplicities $`i_e`$ has the entry $`\prod_e\mathrm{He}_{i_e}(1)`$ if its edges of odd multiplicity form an even set $`\Phi`$, and 0 otherwise. It carries the character $`\prod_\Phi\varsigma_e`$, and characters are orthogonal, so squared norms add over $`\Phi`$. A set of $`i`$ edges gives $`i!`$ times the permanent of its Gram matrix. That is at least $`\prod G_e`$, since on symmetric tensors creating a vector $`\mathbf{a}`$ multiplies the squared norm by at least $`\lVert\mathbf{a}\rVert^2`$. At $`i = 4`$, $`\mathrm{He}_2(1) = 0`$ and $`\mathrm{He}_4(1) = -2`$, so the empty set gives $`4\lVert\sum_eW_e^{\otimes4}\rVert^2 \ge 4\sum_eG_e^4`$. $`\square`$

**Lemma 7.2.** For all graphs and weights, $`\mathbb{E}_\varsigma(\mathcal{M}_4 + \mathcal{M}_6) \ge \min((\alpha\mathsf{d})^6/24, (\alpha\mathsf{d})^4/72)`$.<sup>proof</sup>

*Proof.* Let $`A_4`$ sum $`\prod G_e`$ over 4-cycles, plus $`\sum G_e^4/6`$, and $`A_6`$ over 6-cycles and pairs of triangles with a common vertex. By Lemma 7.1 it is enough that $`1 \le 24A_6/\mathsf{d}^6 + 72A_4/\mathsf{d}^4`$.

1. The $`G_e`$ sum to $`m\mathsf{d}`$. Delete vertices of weighted degree under $`\mathsf{d}`$ in turn. A subgraph remains, with degrees $`\mathsf{d}_a \ge \mathsf{d}`$.
2. There $`\hat G_{aa'} = G_{aa'}/\sqrt{\mathsf{d}_a\mathsf{d}_{a'}} \le G_{aa'}/\mathsf{d}`$ is similar to a stochastic matrix. So $`\mathrm{tr}(\hat G^6) \ge 1`$ and $`X_a = (\hat G^2)_{aa} \le 1`$. The trace sums closed walks of length 6, whose odd edges form an even set of six, four or no edges.
3. *Six.* A 6-cycle has 12 walks and a pair of triangles 24.
4. *Four.* A 4-cycle has 12 walks for a doubled pendant edge, 36 for a doubled chord and 12 for a tripled edge. The extra factors sum to at most $`18\sum_{a}X_a \le 72`$ over its four vertices.
5. *None.* The walks number 6 for a doubled path of three edges, 12 for a star, 24 for a triangle, 6 for multiplicities 4 and 2, and 2 for one edge. In $`\sum_{a,a'}\hat G_{aa'}^2X_aX_{a'}`$ these shapes count 2, 0, 6, 2 and 2, and in $`\sum_aX_a^3`$ they count 0, 6, 0, 3 and 2. So the walks weigh at most four times the first sum and twice the second, and the first is at most the second. Hölder's inequality gives $`(\sum_{a'}G_{aa'}^2)^3 \le \mathsf{d}_a^2\sum_{a'}G_{aa'}^4`$, so $`6\sum_aX_a^3 \le 12\sum_eG_e^4/\mathsf{d}^4`$. $`\square`$

**Lemma 7.3 (mass leaks).** Take the exact test and the Gaussian shift of section 3, and fix the public signs. Let $`\mathcal{M}'_i`$ be the masses of the density of $`\mathbf{z}`$ on a pass, and $`\mathcal{M}' = \mathcal{M}'_1 + \dots + \mathcal{M}'_{2i}`$. For each $`i \ge 1`$ and $`\Omega`$, the joint divergence of shift and view on a pass, as in Theorem 2, is at least $`\frac{i\chi \mathcal{M}'_i}{4(1 + 3^{i-1}(1 + i\chi)\sqrt{\mathcal{M}'})}`$.<sup>proof</sup>

*Proof.* Let $`F'`$ be that density against $`\varphi`$, $`h_i`$ its part of degree $`i`$ scaled to norm 1, and $`\Psi = \langle\mathbf{u}, \nabla h_i(\mathbf{z})\rangle`$. Integration by parts in $`\mathbf{u}`$ gives $`\mathbb{E}_Q\Psi = \chi\mathbb{E}_\varphi\langle\nabla F', \nabla h_i\rangle = i\chi\sqrt{\mathcal{M}'_i}`$. The best $`\Omega`$ is the marginal of $`\mathbf{z}`$, where $`\Psi`$ has mean 0. The divergence bounds the squared Hellinger distance, so it is at least $`(\mathbb{E}_Q\Psi)^2/(2\mathbb{E}_Q\Psi^2 + 2\chi I_0)`$ with $`I_0 = \mathbb{E}_Q\lVert\nabla h_i\rVert^2`$. Under $`\varphi`$, $`\lVert\nabla h_i\rVert^2`$ has mean $`i`$ and norm at most $`3^{i-1}i`$ by hypercontractivity, so $`I_0 \le i(1 + 3^{i-1}\sqrt{\mathcal{M}'})`$. Two integrations give $`\mathbb{E}_Q\Psi^2 = \chi I_0 + \chi^2\mathbb{E}_\varphi\langle\nabla^2F', \nabla h_i^{\otimes2}\rangle`$. The adjoint of $`\nabla`$ grows norms by at most the root of the degree plus one. So the last mean pairs $`F'`$ with a polynomial of degree $`2i`$, mean 0 and norm at most $`2i \cdot 3^{i-1}i`$, and is at most $`2i^23^{i-1}\sqrt{\mathcal{M}'}`$. $`\square`$

**The open step.** Lemma 7.2 bounds the masses of $`\mathbf{x} + \pmb{\zeta}`$, and Lemma 7.3 needs those of $`\mathbf{z}`$. The step between them is open, and no bound on higher masses in $`\mathsf{d}`$ and $`\alpha`$ alone can serve it: any graph with $`K`$ edges and $`W = I`$ has $`\mathbb{E}_\varsigma\mathcal{M}_4 \ge \alpha^4K/6`$ by Lemma 7.1.<sup>[proof](squares-quadratic.md#1-the-theorem)</sup> A polynomial test of the total, with Lemma 3.2, needs no such bound: for $`\chi\sqrt K \le 1/300`$ it bounds the joint divergence of shift and view on one pass from below by $`2^{-18}\kappa\alpha^6\min(\mathsf{d}, 1)^6`$, at every $`K`$.<sup>[proof](squares-quadratic.md#3-a-polynomial-test-bounds-the-divergence)</sup> In the setting of Theorems 3 and 4, with $`N`$ attempts on a seed and $`\chi\sqrt{NK} \le 1/300`$, the step from the joint divergence to a simulator's loss is proved where each attempt has edges of its own.<sup>[proof](squares-quadratic.md#1-the-theorem)</sup> For an edge that feeds several attempts it is open, but for the term in which all attempts of a seed pass, if their rows are jointly orthonormal. At most 3.23 signs per coordinate, on average, fit under the first two rows of Table 2, which are the model's estimate for Moulin's own test.<sup>[computed](../../code/calc/bounds/squares.py), [output](../../code/calc/bounds/squares.out)</sup> If the loss is estimated at second order in the shift, such a nonce stays within one nat over $`2^{59}`$ passes only if one seed feeds over $`2^{35}`$ coordinates ($`2^{37}`$ at 17 signers).<sup>[estimated](../../code/calc/bounds/squares-quadratic.py)</sup> A test of the form of $`\Psi`$, on the public polynomial that sums 4-cycles, 6-cycles, pairs of triangles with a common vertex and fourth powers, takes 12 products of $`m`$ by $`m`$ matrices for a block of $`m`$ signs, and two maps by $`W`$. A block of $`2^{35}`$ coordinates holds at most $`m = 3.23 \cdot 2^{35}`$ signs, the most that fit. A pass has 2,816 coordinates, so $`2^{59}`$ passes fill $`2^{59} \cdot 2816/2^{35}`$ such blocks. With schoolbook products the test therefore takes under $`2^{150}`$ multiplications in all for blocks of at most $`2^{35}`$ coordinates, and under $`2^{160}`$ up to the least block of each key and number of signers.<sup>[computed](../../code/calc/bounds/squares-cycles.py), [output](../../code/calc/bounds/squares-cycles.out)</sup> On toy blocks of 8 to 32 shown coordinates with random $`W`$, also where a seed feeds up to 128 attempts and failures stay hidden, its drift is 0.77 to 1.04 of the second-order value (errors 0.05 to 0.11), and its variance falls from 13 to 2 times that value as the block grows from 8 to 32. The heuristic is that blocks this small are a guide to full ones.<sup>[estimated](../../code/calc/bounds/squares-cycles.py), [output](../../code/calc/bounds/squares-cycles.out)</sup> The test needs the shifts, so it bars only an assumption against tests that choose them: it is linear in the shift, so with fresh shifts, independent of the view, in place of the true ones its mean is zero.<sup>proof</sup> Public signs that are picked, shared or fixed, other seeds and maps over a finite field lie outside.

## 8. Why each condition is there

In the table below, each row other than the last does without one condition and comes with a case that beats the bound. The bottom row leaves the conditions of Theorem 3 in place and shows that its price depends on $`\kappa Jp_0K`$ being large. Each pair of numbers is the least joint divergence followed by the bound of Theorem 2, for one coordinate.<sup>[computed](../../code/calc/bounds/squares-checks.py)</sup>

| Condition | A case without it | What happens |
|-|-|-|
| a field | modulo 15 | 1 has four square roots |
| fresh masks | $`a + a'^2`$ and $`a' + a^2`$ opened, nonce $`a'`$ | four nonces modulo 11, no square<sup>[Lean](../../lean/LowerBounds/Squares/Witness/Count.lean)</sup> |
| a root is no mask | $`a - a'^2`$ and $`a^2`$ opened, nonce $`a'`$ | four nonces modulo 5, one square (a tower of two roots) |
| the list pins the nonce | the nonce is a free cell, near-Gaussian on 121 points | 0.0016 against 0.240 ($`\Gamma = 10`$, $`\chi = 1/4`$, $`m = 0`$) |
| the run ignores the response | a value opened after $`\mathbf{z}`$ leaves two nonces mirrored about $`\alpha\mathbf{z}`$ | 0.0020 against 0.0034 ($`\Gamma = 7`$, $`\chi = 0.01`$, $`m = 1`$) |
| the test reads only $`\theta`$ | it also reads a root, with a slope that cancels the leak | 0.00004 against 0.00028 ($`\Gamma = 15`$, $`\chi = 0.0004`$, $`m = 1`$) |
| full variance, one $`p_0`$ | the nonce is zero on passes | 0.0216 against 0.0286 ($`\Gamma = 1`$, $`\chi = 0.09`$, $`m = 0`$) |
| long life | a constant nonce, $`B^2 = 2^{-53}`$, $`2^{38}`$ passes | loss under 1 with no square ($`\Gamma \le 2816`$) |

The proofs also use two conditions that have no row: the tests are independent, and the view shows which attempts pass. These cases do not show that either is needed. There is no row for the cap on the nonce's length, since an exact test imposes it, and for a clipped test the cap fixes $`B'`$.

## 9. Ways out

- [Graupel](../../ideas/test-hidden/graupel.md) uses a generator to expand an encrypted seed, trading a statistical loss for an assumption.
- With an honest majority the count still binds, but not the prices of section 6. [Packed Moulin](../../ideas/test-hidden/moulin-packed.md) sends 0.187 MB at 67 of 100, short of the 0.24 MB in the model yet above the [proved 0.163](squares-bytes.md#2-the-theorem). The price of a sign is also changed by correlations expanded from seeds and by bits from a small field.
- Theorem 1 says nothing about private inputs. A product of $`T`$ private signs still keeps one bit hidden from $`T - 1`$ parties. Put in $`O`$ what the coalition sees of the run that draws the nonces, its own signs and the opened values, and require the run, as in section 1, to be independent of shift and noise. If $`O`$ and $`m`$ products of $`T`$ private signs fix the nonces, then $`O`$ is consistent with at most $`2^m`$ tuples, since each product takes two values. Theorems 2 to 4 take a bound $`M`$ [whatever its source](#1-the-model), so they hold with $`M = 2^m`$, at a different price.<sup>proof</sup>
- Other opened values change the count. An opened cube leaves three roots, so the count for towers becomes $`3^m`$, and Theorem 2 counts $`\ln M`$ no matter what its source is.
- A different test: [Gyre](../../ideas/test-opened/gyre.md) runs a public test on a uniform nonce, and [Rime](../../ideas/test-split/rime.md) runs its test locally.
- [Short-lived keys](../../ideas/test-skipped/short-lived-keys.md) bound the leak by how long a key lives.

## 10. What Lean covers

Formal proofs in Lean exist for Theorems 1 to 4, the count for towers, the corollary, Proposition 5 and Lemma 3.2 (a step inside the proof of Theorem 2), as stated. They are built on Mathlib's relative entropy and Gaussian measures, work over finitely many runs and lists, and assume nothing beyond the model. Lean also has the forms of Theorems 2 to 4 with a ratio for each coordinate, and the corollary uses one ratio. For [an engine](../../lean/LowerBounds/Squares/Statement/Engine.lean), Lean chains Theorems 1 and 2. It also shows that [the count is tight, and that it fails with stale masks](../../lean/LowerBounds/Squares/Witness/Count.lean). [Small instances](../../lean/LowerBounds/Squares/Witness/Leak.lean) meet the hypotheses of Theorems 2 and 3 with bounds that are not empty, and the zero nonce, which breaks only the condition on the mean square, leaks less than the bound of Theorem 2. [A finely rounded Gaussian nonce](../../lean/LowerBounds/Squares/Witness/Price.lean), whose signs are not uniform, meets those of the corollary. Lean has no proof of the model in bytes or of the quadratic lemmas. The same goes for the reading of a real protocol as an engine of this class, and for unaided Moulin that reading is [proved on paper](squares-moulin.md). Nonce, noise and shifts are treated as real numbers, but a real signer rounds.
