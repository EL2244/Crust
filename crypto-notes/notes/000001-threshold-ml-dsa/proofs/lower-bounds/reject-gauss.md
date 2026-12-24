# Key-free proofs on local Gaussian nonces cost about $`\exp(0.15 \cdot T^{1.5})`$ attempts

This page treats exactly $`T`$ signers together with a simulation that may err by a small amount. It generalizes [the case of no error](reject.md), which should be read first.

There are $`T`$ signing parties, and $`T - 1`$ of them may be corrupt. Each party draws its piece of the nonce, and the commitment $`\mathbf{w}`$ is opened. The lone honest party's response then shows on both blocks of the key, $`\mathbf{s}_1`$ and $`\mathbf{s}_2`$, and a security proof has to produce that response without the party's key. We show that once $`T`$ reaches three, such a proof forces most attempts to be rejected, no matter which test the parties run. This holds under the seven conditions below, for hard key parts, at the reference deviations and with an error of $`2^{-64}`$. For ML-DSA-65 at these reference deviations, with an error of $`2^{-64}`$ per accepted response, getting one response accepted takes at least 66 attempts when $`T = 9`$ and 60,000 when $`T = 17`$. The counts hold on the premise that each party's key part is too wide for key recovery, a premise obtained from a lattice estimate ([below](#from-hard-key-parts-to-b_0)). The model fixes the corrupt parties in advance (static corruption) and takes the key parts to be independent Gaussians. The bound is statistical and so holds even for a computationally unbounded simulator. It bounds the probability that one attempt passes.

The argument comes in three parts. For a fixed response, the logarithm of its density varies over the possible keys like a normal variable, and its deviation equals the length of the shift $`c\mathbf{u}`$ in units of the piece's deviation. A proof with error $`2^{-64}`$ can ignore only keys lying more than some 8 deviations out, so a party is left accepting about $`e^{-8 \cdot \text{length}}`$ of its responses. The variance of the nonce is divided among the pieces: each is narrower than the nonce by a factor of $`\sqrt{T}`$, and the length grows in proportion to $`\sqrt{T}`$. Corrupt parties can hand the test whichever states are most favourable to a pass, and in this way the $`T`$ losses multiply.

## The model

A vector is a list of polynomials with $`n`$ real coefficients. For ML-DSA-65 with an opened commitment there are eleven: five mask $`c\mathbf{s}_1`$ and six mask $`c\mathbf{s}_2`$. The index $`m`$ runs over polynomials and $`j`$ over parties.

1. **Public data.** A value $`\mathsf{pub}`$ is drawn from any distribution on a countable set. It holds the challenge and whatever else the test and the simulation read, but neither the commitment nor $`\mathbf{t}`$, which depend on the states. The challenge acts on each polynomial by a matrix $`\mathbf{C}`$ whose squared entries sum to at least $`n\tau`$ and which stretches no vector by more than $`\tau`$. Every ML-DSA challenge meets both, since each row and column of $`\mathbf{C}`$ has $`\tau`$ entries $`\pm 1`$.
2. **States.** Party $`j`$ holds a *key part* $`\mathbf{u}^{(j)}`$ and a nonce piece $`\mathbf{y}^{(j)}`$, together its *state*. All coefficients are independent centred Gaussians, and independent of $`\mathsf{pub}`$. On polynomial $`m`$ the key part has deviation $`\rho_{jm}`$ and the piece has variance $`\alpha_{jm}\sigma_m^2`$.
3. **Local pieces.** The nonce's deviations $`\sigma_m`$ are fixed, and the fractions of the variance satisfy $`\alpha_{jm} \gt 0`$ and $`\sum_j \alpha_{jm} \le 1`$.
4. **Test.** After the challenge, any protocol passes or rejects the attempt, with a chance in $`[0, 1]`$ that depends on $`\mathsf{pub}`$ and the states fed to it. A pass shows $`\mathbf{z}^{(j)} = \mathbf{y}^{(j)} + c\mathbf{u}^{(j)}`$. With all parties honest, an attempt passes with chance $`p`$.
5. **Free inputs.** A corrupt party may look at $`\mathsf{pub}`$ and redraw its honest state until it falls in a set of its choice, of positive chance. A *play* fixes this set for each party, and an honest party keeps its first draw.
6. **Key-free proof.** Fix an honest $`j`$, the data and the others' states. Let $`F_\mathbf{u}(\mathbf{z})`$ be the density of $`j`$'s response on a pass when its key part is $`\mathbf{u}`$; its mass is the chance of a pass. A simulation is a density $`G(\mathbf{z})`$ chosen from the data and the others' states alone. Its error is the mean of $`\int (\sqrt{F_\mathbf{u}} - \sqrt{G})^2`$ over everything. The proof has *error $`\varepsilon`$ per accepted response* if, for each $`j`$ and each play of the others, some simulation errs by at most $`\varepsilon`$ times the chance of a pass, counted for honest play or for the play at hand, whichever is larger.
7. **Wide key parts.** On polynomial $`m`$ the shift $`c\mathbf{u}^{(j)}`$ has mean squared length $`n\tau\rho_{jm}^2/\sigma_m^2`$ in deviations of the whole nonce. For some weights $`w_m \ge 0`$ that sum to 1, with $`2\tau w_m \lt n`$, each party satisfies

```math
b_0^2 \le \prod_m \Big(\frac{n\tau\rho_{jm}^2}{\sigma_m^2 w_m}\Big)^{w_m}.
```

The right-hand side is a weighted geometric mean. It never exceeds the total squared length $`\sum_m n\tau\rho_{jm}^2/\sigma_m^2`$, with equality when each $`w_m`$ is the share of that sum coming from polynomial $`m`$. This makes $`b_0`$ the length of the shortest permissible shift. [A later section](#from-hard-key-parts-to-b_0) derives this condition from the hardness of key recovery.

The simulator in common use draws $`\mathbf{z}^{(j)}`$ without the key and only afterwards solves for the commitment, and is key-free for that reason. Pointwise, the squared Hellinger distance in condition 6 is dominated by $`\lvert F - G\rvert`$, by the integrand of relative entropy, and by $`(F^aG^{1-a} - aF + (a-1)G)/(a-1)`$ for any order $`a \ge 1/2`$.<sup>[Lean](../../lean/LowerBounds/Reject/Gauss/Statement.lean)</sup> This last expression is the integrand of the Hellinger divergence of order $`a`$, and for two probability densities that divergence equals $`(e^{(a-1)D_a} - 1)/(a - 1)`$, where $`D_a`$ is their Rényi divergence. For such densities (here the densities of an attempt as a whole, with rejection included as an outcome), our error is also at most $`D_{1/2} \le D_a`$. The bound therefore holds for proofs stated in any of these measures, with a statistical distance of $`\varepsilon/2`$ counting as an error of $`\varepsilon`$: $`\lvert F - G\rvert`$ integrates to twice that distance. By step 1 below, in the bounds for free and for checked inputs, coins and dealt material that do not depend on the states average out.

## The bound

Let $`\varphi`$ be the standard normal density, of a number or of a vector. For a cut-off $`K \gt 0`$ put

```math
L = K + \frac{K}{K^2 + 2}, \qquad V = \frac{K + 1/K}{\varphi(K)}, \qquad x = \sqrt{\varepsilon}\big(1 + \sqrt{V}\big), \qquad \Gamma = \prod_m \Big(1 - \frac{2\tau w_m}{n}\Big)^{w_m}.
```

Here $`1/V`$ approximates the probability of a standard normal variable exceeding $`K`$, $`L`$ approximates that variable's mean conditioned on exceeding $`K`$, $`x`$ is the term for the simulation error, and $`\Gamma`$ is a small discount.

**Theorem.** Let conditions 1 to 7 hold. If $`x \lt 1`$ and $`0 \le \kappa \le \min(2, L\sqrt{\Gamma T}b_0)`$, then $`p \le \big(e^{-\kappa}/(1 - x)^2\big)^T`$.<sup>[Lean](../../lean/LowerBounds/Reject/Gauss/Main.lean)</sup>

While $`b_0\sqrt{T}`$ stays under about $`1/4`$, the largest $`\kappa`$ gives $`1/p \ge (1 - x)^{2T}\exp(L\sqrt{\Gamma} \cdot T^{1.5}b_0)`$. Two consequences hold at $`\varepsilon = 2^{-64}`$, $`n = 256`$ and $`\tau = 49`$.

- If no weight exceeds 0.11 and $`0.02 \le b_0\sqrt{T} \le 0.26`$, then $`1/p \ge \exp(7.37 \cdot T^{1.5}b_0)`$.<sup>[Lean](../../lean/LowerBounds/Reject/Gauss/Main.lean#L11 "LowerBounds.Reject.Gauss.oneConstant")</sup> Take $`K = 7.65`$, where $`L = 7.776`$, $`x \le 0.00233`$ and $`\sqrt{\Gamma} \ge 0.9787`$.
- At reference deviations 124,000 and 24,500 and for hard key parts, $`b_0 = 0.02028`$ and $`\sqrt{\Gamma} = 0.982`$. With $`K = 8`$, where $`L = 8.121`$ and $`x \le 0.00934`$, one accepted attempt takes at least 66 attempts at $`T = 9`$, 1,500 at $`T = 13`$ and 60,000 at $`T = 17`$.<sup>[Lean](../../lean/LowerBounds/Reject/Gauss/Main.lean#L17 "LowerBounds.Reject.Gauss.attemptsMldsa65")</sup>

| $`T`$ | 2 | 3 | 5 | 7 | 9 | 13 | 17 | 25 |
|-|-|-|-|-|-|-|-|-|
| least attempts | 1.5 | 2.2 | 5.6 | 17 | 66 | 1,500 | 60,000 | $`3.8 \cdot 10^8`$ |

*The bound at the best cut-off $`K`$ for each $`T`$, rounded down; [computed](../../code/calc/bounds/reject-gauss.py), and in Lean at 9, 13 and 17.*

At this $`b_0`$ the range of the first consequence covers $`T`$ from 1 to 164, where the exponent is $`0.149 \cdot T^{1.5}`$. For a statistical distance of $`2^{-64}`$, that is an error of $`2^{-63}`$, the counts are 63, 1,400 and 54,000.<sup>[computed](../../code/calc/bounds/reject-gauss.py)</sup> Over $`2^{64}`$ signatures such distances add up to 1, which leaves nothing to a proof by statistical distance. Distances that add up to $`2^{-64}`$ mean an error of $`2^{-127}`$, and the counts are then 660, 81,000 and $`2.2 \cdot 10^7`$.<sup>[computed](../../code/calc/terms/recursion_fiat.py)</sup> The theorem limits a style of proof; a scheme that passes more often is not thereby broken.

## The proof

Divide party $`j`$'s response by its piece's deviations. Given the key part, the response then has density $`\varphi(\mathbf{z} - \mathbf{v})`$, a standard normal shifted by a Gaussian vector $`\mathbf{v}`$. Write $`\vartheta_{jm} = \rho_{jm}^2/(\alpha_{jm}\sigma_m^2)`$. At a fixed $`\mathbf{z}`$, the inner product $`\langle\mathbf{z}, \mathbf{v}\rangle`$ is a centred normal over key parts, of variance

```math
\chi(\mathbf{z})^2 = \sum_m \vartheta_{jm}\lVert\mathbf{C}^\top\mathbf{z}_m\rVert^2.
```

### Step 1: average over the other parties

Fix the data and a play in which $`j`$ is honest. Average $`F_\mathbf{u}(\mathbf{z})`$, $`G(\mathbf{z})`$ and the error's integrand $`e_\mathbf{u}(\mathbf{z})`$ over the others' states, and keep the names. Minkowski's inequality gives $`\lvert\sqrt{F_\mathbf{u}} - \sqrt{G}\rvert \le \sqrt{e_\mathbf{u}}`$ for the averages. Let $`M`$ be the largest chance of a pass given $`j`$'s state alone, up to null sets. Then

```math
F_\mathbf{u}(\mathbf{z}) \le M\varphi(\mathbf{z} - \mathbf{v}) \le M\varphi(\mathbf{z})e^{-\chi Y}, \qquad Y = -\langle\mathbf{z}, \mathbf{v}\rangle/\chi,
```

and $`Y`$ is standard normal over key parts. Key parts with a large $`Y`$ make this response unlikely.

### Step 2: weigh the key parts that make the response unlikely

Put $`W = Y/\varphi(K)`$ where $`Y \gt K`$, and $`W = 0`$ elsewhere. Three tail integrals have explicit antiderivatives of the form $`-h\varphi`$, whose derivative is $`(yh - h')\varphi`$. The choices $`h = 1`$, $`h = y + 1/y`$ and $`h = (y^2 + 2)/(y^3 + 3y)`$ give $`yh - h' = y`$, $`y^2 + y^{-2}`$ and $`1 + 6/(y^3 + 3y)^2`$. Hence

```math
\mathbb{E}W = 1, \qquad \mathbb{E}W^2 \le V, \qquad \mathbb{E}[W/Y] \le 1/L.
```

The simulation cannot tell the weighted key parts from the rest. With $`\bar{e}`$ the mean of $`e_\mathbf{u}(\mathbf{z})`$ over key parts, Cauchy and Schwarz give $`\sqrt{G} = \mathbb{E}[W\sqrt{G}] \le \mathbb{E}[W\sqrt{F_\mathbf{u}}] + \sqrt{V\bar{e}}`$, and Minkowski gives $`(\mathbb{E}F_\mathbf{u})^{1/2} \le \sqrt{G} + \sqrt{\bar{e}}`$. Together,

```math
(\mathbb{E}F_\mathbf{u})^{1/2} \le \sqrt{M\varphi(\mathbf{z})}\mathbb{E}\big[We^{-\chi Y/2}\big] + (1 + \sqrt{V})\sqrt{\bar{e}}.
```

### Step 3: trade the exponential for a power

For $`a, a_0 \gt 0`$ we have $`e^{-a} \le e^{-a_0}(a_0/a)^{a_0}`$, with equality at $`a = a_0`$, since $`\ln(a/a_0) \le a/a_0 - 1`$. Take $`a = \chi Y/2`$ and $`a_0 = \kappa/2 \le 1`$. The map $`a \mapsto a^{\kappa/2}`$ is concave, so $`\mathbb{E}[WY^{-\kappa/2}] \le (\mathbb{E}[W/Y])^{\kappa/2} \le L^{-\kappa/2}`$. Square the result and take the mean over a standard normal $`\mathbf{z}`$, with concavity once more:

```math
\mathbb{E}_\mathbf{z}\big(\mathbb{E}[We^{-\chi Y/2}]\big)^2 \le e^{-\kappa}(\kappa/L)^\kappa\mathbb{E}\chi^{-\kappa} \le e^{-\kappa}\big(\kappa^2I_j/L^2\big)^{\kappa/2}, \qquad I_j = \mathbb{E}\chi^{-2}.
```

Call the right side $`U_j`$, the fraction that party $`j`$ keeps. The power is the point of this step: a product of powers is linear in logarithms, which settles all splits of the nonce at once in step 6.

### Step 4: the mean of $`1/\chi^2`$

Write $`1/\chi^2 = \int_0^\infty e^{-t\chi^2}dt`$. The eigenvalues $`\iota`$ of $`\mathbf{C}\mathbf{C}^\top`$ lie in $`[0, \tau^2]`$ and sum to at least $`n\tau`$. In an eigenbasis, one polynomial contributes $`\prod_\iota(1 + 2t\vartheta\iota)^{-1/2}`$. Bernoulli's inequality $`(1 + a)^{\iota/\tau^2} \le 1 + a\iota/\tau^2`$ bounds this by $`(1 + 2t\vartheta\tau^2)^{-n/2\tau}`$. Hölder's inequality with exponents $`1/w_m`$ then splits the integral over $`t`$, and $`\int_0^\infty(1 + at)^{-h}dt = 1/(a(h - 1))`$ gives

```math
I_j \le \prod_m\Big(\frac{w_m}{\vartheta_{jm}\tau(n - 2\tau w_m)}\Big)^{w_m} = \frac{1}{\Gamma}\prod_m\Big(\frac{\sigma_m^2w_m}{n\tau\rho_{jm}^2}\Big)^{w_m}\prod_m\alpha_{jm}^{w_m} \le \frac{1}{\Gamma b_0^2}\sum_mw_m\alpha_{jm}.
```

The last step uses condition 7 and the inequality of means. The bound holds for every challenge.

### Step 5: the losses multiply

Square the inequality of step 2 with $`(a + a')^2 \le a^2/(1 - x) + a'^2/x`$, integrate over $`\mathbf{z}`$ and average over the data. If $`p'`$ is the chance of a pass in the play at hand and $`p' \ge p`$, the error is at most $`\varepsilon p'`$. As $`(1 + \sqrt{V})^2\varepsilon = x^2`$, we get $`p' \le U_j\mathbb{E}M/(1 - x) + xp'`$, that is

```math
p' \le \frac{U_j}{(1 - x)^2}\mathbb{E}M.
```

Now corrupt the parties one after another. Let $`p_j`$ be the chance of a pass when parties $`1, \dots, j - 1`$ are corrupt and the rest are honest, so $`p_1 = p`$. At step $`j`$, party $`j`$ redraws its state until its chance of a pass is within a small amount of $`M`$, or stays honest if that passes more often. Then $`p_{j+1}`$ is at least $`p_j`$ and nearly $`\mathbb{E}M`$. Chaining the $`T`$ inequalities, with $`p_{T+1} \le 1`$, gives $`p \le \prod_jU_j/(1 - x)^{2T}`$.

### Step 6: no split does better than the equal one

By step 4 and $`\kappa^2/L^2 \le \Gamma Tb_0^2`$, we have $`\kappa^2I_j/L^2 \le a_j`$ for $`a_j = T\sum_mw_m\alpha_{jm}`$. These numbers sum to at most $`T`$, so their product is at most 1. Hence $`\prod_jU_j \le e^{-\kappa T}`$. $`\square`$

### Local tests need no free inputs

Let each party keep or drop its state alone, by independent coins and with no shared dealt secret, and let the attempt pass when all keep theirs, with no further check on the sum. Let the proof cover honest play only, as it would against passive corruption. At fixed data the chance of a pass is a product $`\prod_jm_j`$, and $`M \le \prod_{i \ne j}m_i`$. A product exceeds another by at most what each factor adds, so $`\prod_jm_j \le \prod_ja_j + \sum_j(m_j - a_j)_+\prod_{i \ne j}m_i`$. With $`a_j = U_j/(1 - x)`$, step 5 bounds each term of the sum by $`(1 + \sqrt{V})^2/x`$ times party $`j`$'s error. Averaging gives $`p \le (e^{-\kappa}/(1 - x))^T/(1 - Tx)`$ for $`Tx \lt 1`$, and the counts 66, 1,500 and 60,000 stand.<sup>[Lean](../../lean/LowerBounds/Reject/Gauss/Main.lean#L20 "LowerBounds.Reject.Gauss.localTests"), [Lean](../../lean/LowerBounds/Reject/Gauss/Main.lean#L23 "LowerBounds.Reject.Gauss.attemptsLocal")</sup> [A further file](reject-talk.md) proves the same bound for protocols that only send messages, if the proof simulates them statistically, hashes are ideal boxes or [a random oracle](reject-oracle.md), and the messages read $`\mathbf{w}`$ and $`\mathbf{t}`$ only through the challenge.<sup>[Lean](../../lean/LowerBounds/Reject/Talk/Main.lean) for messages alone; proof for the boxes, and for the random oracle up to an added term</sup> A last check that reads only the responses and the data leaves the bound as it is.<sup>[Lean](../../lean/LowerBounds/Reject/Talk/Check/Main.lean)</sup>

With such a secret the test is a mixture of products, and the counts fail in honest play. Let a dealer that reads nothing give a secret token to at most one party, which alone keeps the tail that the plain cut drops. A pass then takes about 49, 660 and 12,600 attempts at $`T = 9`$, 13 and 17, for two levels that meet the error $`2^{-64}`$ on each of 200 sampled challenges (47, 620 and 11,600 for shifts of one length),<sup>[computed](../../code/calc/bounds/dealt-tokens.py)</sup> and only the bound for checked inputs is proved. If corrupt parties may always keep, the theorem holds again. Let $`q_j`$ be the chance that parties $`j`$ to $`T`$ keep. Then $`p = q_1 \le q_j`$, the mean of $`M`$ is at most $`q_{j+1}`$, step 5 gives $`q_j \le U_j q_{j+1}/(1 - x)^2`$, and $`q_{T+1} = 1`$.<sup>proof</sup>

## From hard key parts to $`b_0`$

A key part that is too narrow gives the key away: the corrupt parties know all of $`\mathbf{s}`$ but $`\mathbf{u}^{(j)}`$, so they face MLWE with $`\mathbf{u}^{(j)}`$ as the secret. Call a pair $`(\rho_2, \rho_1)`$ of deviations on the $`\mathbf{s}_2`$ and $`\mathbf{s}_1`$ polynomials *hard* if it lies on or above the broken line through

```math
(1, 11.2), \quad (1.41, 6.3), \quad (2, 3.7), \quad (2.58, 2.57), \quad (4, 1.63), \quad (8, 0.83), \quad (16, 0.455),
```

drawn straight in logarithms and extended at both ends. This line runs just under the curve on which the primal estimate of [Alkim, Ducas, Pöppelmann and Schwabe, 2016](https://eprint.iacr.org/2015/1092) (section 6.3) asks for block size 624, as it does for an ML-DSA-65 key. Both blocks are scaled to one deviation, and coordinates of either block may be dropped at will. The line stays within 2% of that curve for $`1 \le \rho_2 \le 16`$.<sup>[estimated](../../code/calc/bounds/reject-gauss.py)</sup> [The file on leakage](leak.md) explains that curve. The [lattice estimator](https://github.com/malb/lattice-estimator) (commit 53da5982) gives primal block sizes of 624 to 627 at seven points of it. Its dual hybrid attack is cheaper where one block is narrow, by about 3 bits of core-SVP at $`\rho_2 = 1`$ and 1.41, 5 bits at 8 and 11 bits at 16. So hard key parts are a little wider still, and the counts below can only rise.<sup>[estimated](../../code/calc/margins/curve.py)</sup> We take as a premise that, for each party, the geometric means of $`\rho_{jm}`$ over the two blocks form a hard pair. This reads the curve, drawn for equal deviations within a block, by their geometric mean.<sup>estimated</sup>

Fix deviations $`\sigma_1`$ and $`\sigma_2`$ for the two blocks, and let $`b_0^2`$ be the least value of $`\tau(1280\rho_1^2/\sigma_1^2 + 1536\rho_2^2/\sigma_2^2)`$ over hard pairs. In logarithms the hard pairs form a convex region, since the slopes rise from $`-1.67`$ to $`-0.87`$, and the pairs with a shorter shift form another. A line separates them. Its normal gives block weights $`W_1 + W_2 = 1`$, and condition 7 holds with $`w_m = W_1/5`$ on the first block and $`W_2/6`$ on the second. The slopes keep every $`w_m`$ under 0.11. So the constant 7.37 holds for all deviations, with this $`b_0`$.<sup>[Lean](../../lean/LowerBounds/Reject/Gauss/Main.lean#L14 "LowerBounds.Reject.Gauss.anyWidths")</sup>

The deviations 124,000 and 24,500 are reference values and a premise of the counts. The first passes the verifier's norm check 97% of the time.<sup>[computed](../../code/calc/bounds/reject-gauss.py)</sup> The second is generous: it passes the verifier's limit on hints [about 4% of the time](leak.md#the-counts-for-ml-dsa-65) unless a design steers. [Other widths](reject-counts.md#1-free-widths), [also under steering](reject-counts.md#free-widths-under-steering), give lower counts. At these values the least point is $`(\rho_2, \rho_1) = (1.41, 6.3)`$, with $`b_0 = 0.02028`$ (0.0204 on the curve itself), and the weights $`11/28`$ and $`17/28`$ can be used. The counts are sensitive to $`b_0`$; at nine tenths of this value they are 43, 720 and 19,000.<sup>[computed](../../code/calc/bounds/reject-gauss.py)</sup> Key parts at block sizes 614, 607 and 590, which lie 3, 5 and 10 bits of core-SVP under 624, give roughly 22,000, 11,000 and 2,600 at $`T = 17`$, a factor of 1.4 per bit.<sup>[estimated](../../code/calc/bounds/reject-gauss.py)</sup> Since by the dual hybrid attack the least point already lies two to three bits under a stock key, the first bits given up against the best attack lower the count by less.<sup>[estimated](../../code/calc/margins/curve.py)</sup> Narrower nonces raise $`b_0`$ and the counts. Wider ones lower them, and fail the verifier's tests more often.

## How tight is it?

A simple local test comes near the bound. Let party $`j`$ keep its state with chance $`\min(1, g\Lambda)`$, where $`\Lambda = \varphi(\mathbf{z})/\varphi(\mathbf{z} - \mathbf{v})`$ and $`g \lt 1`$ is fixed. This *cut* makes the density on a pass the smaller of the true density and $`g\varphi`$, and the simulation outputs $`g\varphi`$. For an integer $`s \ge 1`$ we have $`(\sqrt{a} - 1)^2 \le a^{s+1}/(es)^2`$ and $`a - 1 \le a^{s+1}`$ when $`a \ge 1`$. So with $`\zeta = g^s\mathbb{E}\Lambda^{s+1}`$, a party passes with chance at least $`g(1 - \zeta)`$ and the error per accepted response is at most $`\zeta/((es)^2(1 - \zeta))`$. The moment is a Gaussian integral, $`\prod_m\prod_\iota(1 - (s^2 + s)\vartheta_{jm}\iota)^{-1/2}`$.

| Attempts at | $`T = 9`$ | $`T = 13`$ | $`T = 17`$ | Evidence |
|-|-|-|-|-|
| lower bound, any test | 66 | 1,500 | 60,000 | Lean |
| cut, if $`\chi`$ were constant | 75 | 1,900 | 84,000 | [computed](../../code/calc/bounds/reject-gauss.py) |
| cut, worst of 100 random challenges | 92 | 2,700 | 142,000 | [computed](../../code/calc/bounds/reject-gauss.py) |
| cut, proved for every challenge | 250 | 15,200 | 1,950,000 | [Lean](../../lean/LowerBounds/Reject/Gauss/Witness/Mldsa.lean) |

*Equal pieces, key parts at $`(1.41, 6.3)`$, reference deviations, error $`2^{-64}`$.*

In this range $`T^{1.5}`$ is thus the actual power, and for typical challenges the constant in the exponent is within a tenth of the one the cut attains. The cut here is the rejection rule from [Lyubashevsky, 2012](https://eprint.iacr.org/2011/537). This power has turned up before, as a cost of particular schemes. [*Mithril*](https://eprint.iacr.org/2026/013) reports it for its scheme at $`N = T`$ (USENIX version, section 3.5), and in [*DOTT*](https://eprint.iacr.org/2020/1110) (Damgård, Orlandi, Takahashi and Tibouchi, 2021) keeping the pass rate fixed makes the bound on the sum grow as $`N^{3/2}`$ (section 3.2). By the theorem above, every key-free proof under conditions 1 through 7 is subject to this cost while $`b_0\sqrt{T}`$ stays below roughly $`1/4`$.

## Why each condition?

Each of the examples below dispenses with one condition and passes more often than the bound would allow.

- **Free inputs.** Let a joint test multiply all parties' ratios and pass with chance $`\min(1, g\prod_j\Lambda_j)`$, so that one party's luck covers another's. With equal pieces and key parts at $`(1.41, 6.3)`$, it is key-free under honest play with error $`2^{-64}`$, and it passes once in 5, 11 and 22 attempts at $`T = 9`$, 13 and 17.<sup>[Lean](../../lean/LowerBounds/Reject/Gauss/Witness/Mldsa.lean)</sup> Its simulation holds only if the parties' inputs are checked. [A second bound](reject-checked.md) covers that case.
- **Wide key parts.** With key parts of deviation 0, the test that always passes has no error.<sup>[Lean](../../lean/LowerBounds/Reject/Gauss/Witness/Mldsa.lean#L190 "LowerBounds.Reject.Gauss.control_narrow")</sup> With equal pieces and the shortest shift, its error is at most $`b_0^2T/4`$, which is under $`2^{-64}`$ when $`b_0\sqrt{T} \le 2^{-31}`$. So the constant needs a lower end to its range.
- **Shares of the widths, an open commitment, the error and hard key parts.** At $`T = 17`$, for which the bound is 60,000, a local test that is key-free on free inputs has a pass rate of at least one in 28 attempts if each piece has all the variance of the nonce, one in 58 if the five polynomials on $`\mathbf{s}_1`$ are the only ones that show (key deviation 2.58), one in 37,200 when the error is $`2^{-44}`$, and one in 45,300 with key parts at three quarters of $`(1.41, 6.3)`$.<sup>[Lean](../../lean/LowerBounds/Reject/Gauss/Witness/Controls.lean)</sup>
- **Data independent of the states.** If $`\mathsf{pub}`$ held the responses, the simulation would copy them.
- **Piece independent of key part.** Fix a challenge $`c_0`$, put $`\mathbf{y}^{(j)} = \mathbf{y}_0 - c_0\mathbf{u}^{(j)}`$ with $`\mathbf{y}_0`$ independent of the key part, and pass only $`c = c_0`$. The reference deviations leave room for this at $`T = 128`$ and far beyond.<sup>[computed](../../code/calc/bounds/reject-gauss.py)</sup> The response is $`\mathbf{y}_0`$ and the error is 0. The price is $`\ln(1/p) = 156.2`$, the logarithm of the number of challenges, which the bound exceeds from $`T = 103`$ with the constant 7.37, and from $`T = 98`$ at the best cut-off.<sup>[computed](../../code/calc/bounds/reject-gauss.py)</sup> The condition is needed for small groups too: a piece that is [widened along the multiples of the key part](reject-gap.md#1-a-piece-shaped-along-the-key-part) keeps a key-free simulation and lies under the bound by 0.1% at $`T = 2`$ and 5% at 17.
- **Independent coefficients.** The challenge $`c_0 = 1 + X + \dots + X^{48}`$ is a unit of the ring. Take $`\mathbf{u}^{(j)} = \mathbf{u}'/c_0`$ with $`\mathbf{u}'`$ at $`(1.41, 6.3)`$, pass only the 512 signed rotations of $`c_0`$, and cut. The shift is then $`\tau`$ times smaller in variance, and $`\ln(1/p) \lt 185`$ against 216 at $`T = 128`$.<sup>[computed](../../code/calc/bounds/reject-gauss.py)</sup> That such a key part is still hard is a heuristic reading of the curve.
- **Challenge independent of piece and key part together.** At $`T = 1`$, tilt the joint density of the scaled piece $`\mathbf{y}`$ and the key part by $`1 - \tanh\langle\mathbf{y}, \mathbf{v}\rangle`$. All pairs among piece, key part and challenge stay independent. The response then has density $`\varphi(\mathbf{z})e^{\lVert\mathbf{v}\rVert^2/2}/\cosh\langle\mathbf{y}, \mathbf{v}\rangle`$, and a cut at $`\varphi/\cosh 0.45`$ gives $`\ln(1/p) \lt 0.0981`$ against 0.149.<sup>[computed](../../code/calc/bounds/reject-gauss.py)</sup>

The two examples that pick challenges call for some 100 parties or more. The shaped piece shows that condition 2 is needed in small groups, and we do not know whether such groups need independent coefficients. The proof further uses three properties whose necessity no example above shows: independence of key parts across parties, Gaussian key parts, and a simulation that does not read $`\mathbf{t}`$. The model excludes Shamir shares, as any $`T - 1`$ of them leave the same unknown.

## The ways out

Schemes get around the bound by stepping outside the model. One way is to keep $`\mathbf{w}`$ hidden: only the five polynomials on $`\mathbf{s}_1`$ are then exposed, and the shift is far shorter. Inputs can be checked, or bound before the challenge, as described below. The nonce can be given a jointly secret part that no $`T - 1`$ parties know, so that the honest party's response is masked by more than that party's narrow piece. A nonce can be offered to several challenges, with the choice among them made in secret. Another option is to let more than $`T`$ parties sign, so that several are honest. Finally, the proof can price each leak and cap the number of signatures under the key. With a Rényi budget it stays key-free at a larger error, and with hints it is not key-free. [The file on the gap](reject-gap.md#2-proofs-that-price-the-leak) bounds both, and [the file on caps](reject-capped.md) bounds proofs that keep the level. The bound counts attempts on fresh states, and it translates into a bound on bytes only if no untested piece [is kept](reject-talk.md#talk-across-attempts) for a later attempt.

### Inputs bound before the challenge

Let corrupt parties choose their states freely but before a uniform challenge is drawn, and let nothing else that acts on the states be drawn after they are bound. Only [the bound for checked inputs](reject-checked.md) is proved there, and the true price is open. Conjecture: the power $`T^{1.5}`$ stays, with a smaller constant. The coalition guesses 7 of the challenge's 49 signed positions, and is right once in $`e^{16.8}`$ attempts, far more often than the error allows the proof to ignore. For some guess the test passes on the matching challenges at least as often as on average. There the chain runs with the guessed part as the challenge, so the shift is $`\sqrt{7/49}`$ as long and the error is $`e^{16.8}`$ times larger, which leaves a cut-off near 5.5. In step 5, $`M`$ becomes the chance of a pass averaged over the other 42 positions. These move the weight a little, and Hölder's inequality with a smooth weight should absorb that, at a price of about 5% of the exponent at $`T = 9`$ and under 20% at $`T = 50`$, which the count below includes. A rough count for equal pieces, an estimate under the step that the other 42 positions move the weight little, gives $`\exp(1.8 \cdot T^{1.5}b_0)`$ at $`T = 9`$, with a constant that falls to 1.6 at $`T = 50`$, when the error is counted against honest play, which passes the bound for checked inputs from about $`T = 21`$.<sup>[estimated](../../code/calc/bounds/reject-gauss.py)</sup>

A public coin that turns each bound piece, as in [section 5 of the proofs](reject.md#5-checked-inputs), falls outside this argument. A bound party would have to guess its own turn as well, at a factor 512 each, and the argument then covers only a handful of signers. Its price under a secret test is open.

## What Lean covers

[The statement](../../lean/LowerBounds/Reject/Gauss/Statement.lean) formalizes conditions 1 to 7 as written, using Lebesgue measure and Mathlib's Gaussian distribution. The Lean development proves the theorem, the constant 7.37 in both forms, the three counts, the case of local tests, the pointwise comparison of error measures, the cut test, and the examples above that are marked Lean. The bounds are proved for any split of the variance among parties and polynomials, and the cut's counts and the examples are proved at equal pieces. With no verifier in the model, the curve and the deviations come in as hypotheses. Nonces on balls or boxes, keys screened during key generation and steered challenges form other classes, which the statement does not cover.

Four points stay outside the Lean development: the step from the integrands to Rényi divergences; the restriction to a simulation that is a measurable density, where a part singular with respect to Lebesgue measure simply adds its mass to the error; the exclusion of a fraction $`\alpha_{jm} = 0`$; and the countability of the public data. Here is the justification for the exclusion. If $`\alpha_{jm} = 0`$ and $`\rho_{jm} \gt 0`$, the response shows $`c\mathbf{u}^{(j)}`$ on that polynomial, densities for different key parts have disjoint supports, and $`p \le \varepsilon p`$ forces $`p = 0`$. If $`\alpha_{jm} = 0`$ and $`\rho_{jm} = 0`$, the polynomial can be omitted. [A further statement](../../lean/LowerBounds/Reject/Dealt/Statement.lean) averages coins and dealt material into the test, and [another](../../lean/LowerBounds/Reject/Many/Gauss/Statement.lean) lets one nonce face many challenges. [A further file](reject-discrete.md) deals with distributions on the integers.
