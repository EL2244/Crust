# With checked inputs, local nonces still cost attempts exponential in T

Besides proving a lower bound on the number of attempts needed under [local nonces](../../ideas/walls/local-nonces.md) when each party's input to the rejection test is checked, this file analyses a test that approaches it. The model and the first steps follow [the bound for free inputs](reject-gauss.md).

When corrupt parties are allowed to pick their inputs to the rejection test, a [*key-free*](../../ideas/ground/proof-recipe.md) proof, one that simulates accepted responses without the key, needs about $`\exp(8 T^{1.5} b_0)`$ attempts. The parameter $`b_0`$, defined further down, measures how far the key shifts a response. If, instead, a proof or a secure computation forces each party to input an honest draw, a joint test can accept when the draws of some parties offset the shift at another. For the sizes computed here, checking the inputs cuts the exponent $`T^{1.5}`$ down to $`T`$. The joint cut test below reaches this exponent, and the theorem shows that it can be lowered no further.

The argument treats the $`T`$ parties as a unit. On a pass, the joint density of all responses depends only weakly on any one key part, and by extension only weakly on all of them together. Each party's shift is about $`b_0\sqrt{T}`$ deviations of its piece in length. Since the $`T`$ shifts live in separate coordinates, their combined length is $`\sqrt{T}`$ times that of one shift, or $`T b_0`$. A party with a shift of $`b`$ deviations to hide keeps about $`e^{-8b}`$ of its responses, and the $`T`$ parties as a group have a shift of $`T b_0`$ to hide.

## The model

Vectors have several polynomials of $`n`$ real coefficients, eleven of 256 for ML-DSA-65. Public data $`\mathsf{pub}`$ hold the challenge, which acts on each polynomial as a matrix $`\mathbf{C}`$ with $`\lVert \mathbf{C} \rVert_F^2 \ge n\tau`$ and $`\lVert \mathbf{C}^\top v \rVert \le \tau \lVert v \rVert`$. Party $`j`$ holds a key part $`\mathbf{u}^{(j)}`$ and a nonce piece $`\bar{\mathbf{y}}^{(j)}`$ with independent centred Gaussian coefficients, of variances $`\rho_{jm}^2`$ and $`\alpha_{jm}\sigma_m^2`$ on polynomial $`m`$. All of them are independent of each other and of $`\mathsf{pub}`$. The fractions of the variance satisfy $`\alpha_{jm} \gt 0`$ and $`\sum_j \alpha_{jm} \le 1`$. A test of any kind passes with a chance $`\mathsf{acc} \in [0, 1]`$ that depends on $`\mathsf{pub}`$ and on all key parts and pieces. A pass shows the responses $`\bar{\mathbf{z}}^{(j)} = \bar{\mathbf{y}}^{(j)} + \mathbf{C}\mathbf{u}^{(j)}`$, and $`p`$ is its chance.

- **Key parts are wide.** There are weights $`w_m \ge 0`$ with sum 1 such that each party has $`\prod_m (n\tau\rho_{jm}^2 / (\sigma_m^2 w_m))^{w_m} \ge b_0^2`$. So $`b_0`$ bounds the root mean square length of the shift $`\mathbf{C}\mathbf{u}^{(j)}`$ from below, in units of the whole nonce's deviations.
- **The proof is key-free, on checked inputs.** Fix $`\mathsf{pub}`$ and the states of all parties but $`j`$, drawn honestly. Let $`F_{\mathbf{u}}`$ be the density of $`j`$'s response on a pass, given its key part $`\mathbf{u}`$. A simulation $`G_j`$ reads $`\mathsf{pub}`$ and the other states, and not $`\mathbf{u}`$. Its error is the mean of $`\int (\sqrt{F_{\mathbf{u}}} - \sqrt{G_j})^2`$ over $`\mathsf{pub}`$, the other states and $`\mathbf{u}`$, and it is at most $`\varepsilon p`$ for each $`j`$.

Relative to the model for free inputs, the second condition is all that changes. In that model it must hold for every behaviour of the corrupt parties; in this one, for honest behaviour only. The error is measured in squared Hellinger distance. In the sense explained in [the model for free inputs](reject-gauss.md#the-model), it is dominated by the $`L^1`$ distance (twice the statistical distance), by relative entropy, and by the Rényi divergences of order $`1/2`$ and higher.

## The theorem

Let $`\varphi`$ be the standard normal density. For a cut $`K \gt 0`$ and an integer $`J \ge 2`$ with $`2J\tau w_m \lt nT`$ for all $`m`$, put

```math
x = \sqrt{T\varepsilon}\,\Bigl(1 + \sqrt{(K + 1/K)/\varphi(K)}\Bigr), \qquad
L = K\Bigl(1 + \frac{J}{K^2 + J}\Bigr)^{1/J}, \qquad
\Gamma = \prod_m \Bigl(1 - \frac{2 J \tau w_m}{nT}\Bigr)^{w_m}.
```

**Theorem.** If $`x \lt 1`$ and $`0 \le \kappa \le \min(2J, L\sqrt{\Gamma} \cdot T b_0)`$, then $`p \le e^{-\kappa} / (1 - x)^2`$.<sup>[Lean](../../lean/LowerBounds/Reject/Checked/Statement.lean)</sup>

In this statement, $`x`$ is the share of $`p`$ that a simulation gains by spending its error on key parts beyond $`K`$ deviations, and $`L \approx K + 1/K`$ is the depth to which the proof goes. In the cases below, $`\Gamma`$ equals 1 to within 1%. For ML-DSA-65, the instantiation takes as given:

- the commitment is opened;
- reference deviations of 124,000 on the block $`\mathbf{y}`$ and 24,500 on the block $`\mathbf{y}'`$;
- the key parts are hard to recover.

From these assumptions, $`b_0 \approx 0.02028`$, as in the bound for free inputs. The deviations are posited, and the hardness of the key parts rests on an estimate and a heuristic. The limits below list both.

| $`T`$ | $`J`$ | attempts, at least | at least, in Lean | joint cut test | at most, in Lean | free inputs, at least |
|-|-|-|-|-|-|-|
| 9 | 2 | 4.13 | 4 | 4.92 | 5 | 66 |
| 13 | 2 | 7.89 | 7.5 | 10.1 | 11 | 1,500 |
| 17 | 2 | 15.1 | 15 | 21.0 | 22 | 60,000 |
| 67 | 6 | 51,100 | 50,000 | 434,000 | | |

**Table 1.** Attempts for one pass at $`\varepsilon = 2^{-64}`$ and $`K = 8`$, for every distribution of challenges, on the premises above. Columns 3 and 5 are [computed](../../code/calc/bounds/reject-checked.py). At the best $`K`$ the bound is $`\exp(7.8 \cdot T b_0)`$ at $`T = 9`$ and $`\exp(8.0 \cdot T b_0)`$ at $`T = 67`$. The joint test takes $`\exp(8.7 \cdot T b_0)`$ and $`\exp(9.6 \cdot T b_0)`$.

## The proof

Fix $`\mathsf{pub}`$. Write $`z`$ for all responses, $`u`$ for all key parts, and $`\phi_j`$ for the density of $`j`$'s piece. The joint density on a pass is $`\Phi_u(z) = \mathsf{acc} \cdot \prod_j \phi_j(z_j - \mathbf{C}u_j)`$, and $`p`$ is the mean over $`\mathsf{pub}`$ and $`u`$ of $`\int \Phi_u`$.

### Step 1: each simulation gives a function that ignores one key part

Put $`\tilde G_j(z, u) = G_j(z_j) \prod_{i \ne j} \phi_i(z_i - \mathbf{C}u_i)`$, where $`G_j`$ reads the states $`(u_i, z_i - \mathbf{C}u_i)`$ of the others. This function does not read $`u_j`$. Both $`\Phi_u`$ and $`\tilde G_j`$ carry the factor $`\prod_{i \ne j}\phi_i`$, which is the density of the others' pieces. So $`\mathbb{E}_u \int (\sqrt{\Phi_u} - \sqrt{\tilde G_j})^2 dz`$ is exactly the error of $`G_j`$. If the simulation uses coins, we fix a value that does no worse than the mean.

### Step 2: the errors add up

At a fixed $`z`$, the function $`\Psi(u) = \sqrt{\Phi_u(z)}`$ of independent key parts is close to $`\sqrt{\tilde G_j}`$, which ignores $`u_j`$, for each $`j`$. The inequality of [Efron and Stein, 1981](https://doi.org/10.1214/aos/1176345462), in the form of [Steele, 1986](https://doi.org/10.1214/aos/1176349952) for functions that are not symmetric, then gives a constant $`\Psi_0 \ge 0`$ with

```math
\mathcal{E}(z) := \mathbb{E}_u (\Psi - \Psi_0)^2 \le \sum_j \mathbb{E}_u \bigl(\Psi - \sqrt{\tilde G_j}\bigr)^2 .
```

It follows by induction on $`T`$. Fix $`u_1`$ and let $`\bar \Psi(u_1)`$ be the mean of $`\Psi`$ over the rest. Take for $`\Psi_0`$ the mean of $`\sqrt{\tilde G_1}`$. Then the mean of $`(\Psi - \Psi_0)^2`$ over the rest splits into the variance of $`\Psi`$ and $`(\bar \Psi - \Psi_0)^2`$. The first is bounded by the terms $`j \ge 2`$, and the second by the term $`j = 1`$, by Jensen's inequality. Integrating over $`z`$ and $`\mathsf{pub}`$, the total error is at most $`T\varepsilon p`$.

### Step 3: rare key parts bound the density

Let $`\phi(z) = \prod_j \phi_j(z_j)`$. A shift raises a Gaussian density by at most the exponential of a linear form, so $`\Phi_u(z) \le \phi(z) e^{X(u)}`$, where $`X`$ is linear in $`u`$. It is a centred Gaussian of variance

```math
Q(z) = \sum_{j,m} \vartheta_{jm} \lVert \mathbf{C}^\top z'_{jm} \rVert^2, \qquad \vartheta_{jm} = \frac{\rho_{jm}^2}{\alpha_{jm}\sigma_m^2},
```

where $`z'`$ is $`z`$ divided by the pieces' deviations. Put $`\chi = \sqrt{Q}`$ and $`Y = -X/\chi`$, which is standard normal. Weigh the key parts by $`W = Y/\varphi(K)`$ where $`Y \gt K`$, and by 0 elsewhere. Then $`\mathbb{E} W = 1`$ and $`\mathbb{E} W^2 \le B^2 = (K + 1/K)/\varphi(K)`$.

By Cauchy-Schwarz, $`\Psi_0 = \mathbb{E}[W\Psi_0] \le \mathbb{E}[W\Psi] + B\sqrt{\mathcal{E}}`$, and $`\sqrt{\mathbb{E} \Psi^2} \le \Psi_0 + \sqrt{\mathcal{E}}`$. So for each $`\zeta \gt 0`$,

```math
\mathbb{E}_u \Phi_u(z) \le (1 + \zeta)\,\bigl(\mathbb{E}[W\Psi]\bigr)^2 + (1 + 1/\zeta)(1 + B)^2\, \mathcal{E}(z).
```

It remains to bound $`\mathbb{E}[W\Psi] \le \sqrt{\phi(z)} \cdot \mathbb{E}[We^{-\chi Y/2}]`$. For $`a, a_0 \gt 0`$ we have $`e^{-a} \le e^{-a_0}(a_0/a)^{a_0}`$, since $`\ln(a/a_0) \le a/a_0 - 1`$. With $`a = \chi Y/2`$ and $`a_0 = \kappa/2`$ this leaves the mean of $`W Y^{-\kappa/2}`$. As $`\kappa \le 2J`$, Jensen's inequality bounds it by $`(\mathbb{E}[W Y^{-J}])^{\kappa/(2J)}`$.

We claim $`\mathbb{E}[W Y^{-J}] \le L^{-J}`$. Take $`\iota = JK^2/(K^2 + J)`$ and $`h(y) = y^{2-J}/(y^2 + \iota)`$, so that $`h(K) = L^{-J}`$. The derivative of $`-h\varphi`$ is $`(yh - h')\varphi`$, and $`yh - h' - y^{1-J}`$ has the sign of $`(J - \iota)y^2 + (J - 2)\iota - \iota^2`$, which is not negative for $`y \ge K`$. Integrating from $`K`$ gives the claim. Hence $`(\mathbb{E}[W\Psi])^2 \le \phi(z) \cdot e^{-\kappa} (\kappa/L)^{\kappa} Q(z)^{-\kappa/2}`$.

### Step 4: inverse moments of the variance

Under $`\phi`$ the vector $`z'`$ is standard normal, and $`\mathbb{E} Q^{-\kappa/2} \le (\mathbb{E} Q^{-J})^{\kappa/(2J)}`$. Write $`(J-1)! \cdot Q^{-J} = \int_0^\infty t^{J-1} e^{-tQ} dt`$. The eigenvalues of $`\mathbf{C}\mathbf{C}^\top`$ lie in $`[0, \tau^2]`$ and sum to at least $`n\tau`$, so $`\mathbb{E} e^{-tQ} \le \prod_{j,m} (1 + A_{jm}t)^{-n'}`$ with $`A_{jm} = 2\vartheta_{jm}\tau^2`$ and $`n' = n/(2\tau)`$. Give the pair $`(j, m)`$ the weight $`w' = w_m/T`$. Hölder's inequality splits the integral into the factors $`\int t^{J-1}(1 + At)^{-n'/w'} dt`$, each to the power $`w'`$. Integration by parts, $`J - 1`$ times, bounds such a factor by $`(J-1)! / (A(n'/w' - J))^J`$. So $`\mathbb{E} Q^{-J} \le I^J`$ with

```math
\frac{1}{I} = \prod_{j,m} \Bigl(\frac{n\tau\vartheta_{jm}}{w'}\Bigl(1 - \frac{2J\tau w'}{n}\Bigr)\Bigr)^{w'}
= \Gamma \prod_{j,m} \Bigl(\frac{n\tau\rho_{jm}^2}{\sigma_m^2 w_m}\Bigr)^{w_m/T} \prod_{j,m} \Bigl(\frac{T}{\alpha_{jm}}\Bigr)^{w_m/T}.
```

The first product is at least $`b_0^2`$, since key parts are wide. For the second, the inequality of means gives $`\prod (\alpha_{jm}/T)^{w_m/T} \le \sum (w_m/T)(\alpha_{jm}/T) \le 1/T^2`$. So $`1/I \ge \Gamma T^2 b_0^2 \ge (\kappa/L)^2`$, for every split of the nonce's variance.

### Step 5: the end

Steps 2 to 4 give $`p \le (1 + \zeta)e^{-\kappa} + (1 + 1/\zeta)(1 + B)^2 T\varepsilon p`$. Take $`\zeta = x/(1 - x)`$. Then $`1 + \zeta = 1/(1 - x)`$ and the second term is $`xp`$, which proves the theorem. $`\square`$

## A joint test comes close

Let $`R_j = \phi_j(z_j)/\phi_j(z_j - \mathbf{C}u_j)`$, the ratio of the key-free density to the true one at party $`j`$'s response. The *joint cut test* at level $`g`$ passes with chance $`\min(1, U)`$ for $`U = g\prod_j R_j`$. The simulation for $`j`$ is $`g \cdot \phi_j(z_j)\prod_{i \ne j} R_i`$, which is exact unless $`U \gt 1`$.

Each $`R_j`$ has mean 1. For an integer $`s \ge 1`$ with $`(s^2 + s)\vartheta_{jm}\tau^2 \lt 1`$, its moment of order $`s + 1`$ is at most $`\nu = \prod_m (1 - (s^2 + s)\vartheta_{jm}\tau^2)^{-n/(2\tau)}`$, when $`\lVert \mathbf{C} \rVert_F^2 \le n\tau`$. Put $`\varepsilon' = g^s \nu^T`$, with the largest $`\nu`$ over the parties. For $`U \gt 1`$ we have $`U - 1 \le U^{s+1}`$ and $`(\sqrt{U} - 1)^2 \le U^{s+1}/(es)^2`$. So $`p \ge g(1 - \varepsilon')`$, and the error is at most $`g\varepsilon'/(es)^2`$. Table 1 takes an equal split, key parts of deviations 6.3 and 1.41, and the largest $`g`$ that keeps the error under $`2^{-64}p`$. Lean checks one fixed $`g`$ at each of $`T = 9`$, 13 and 17.<sup>[Lean](../../lean/LowerBounds/Reject/Gauss/Witness/Mldsa.lean)</sup>

The joint cut test complies with every condition of the theorem, and its attempt counts undercut the bound for free inputs. A corrupt party with the freedom to redraw its state can choose one whose $`R_i`$ is large. That pushes $`U`$ above 1, and the honest response then reveals its key part. Glaze forces its draws by a toss that takes a secret of each co-signer. If [each party hashes its own list instead](joint-rounds.md#3-the-chain-of-forced-latents), then at 20 of 20 the 19 corrupt parties, each keeping the best of 128 lists, switch off the joint test, and the honest response carries all of its shift. With forced draws no shift shows.<sup>[computed](../../code/calc/security/attacks-bounds-glaze-chain.py)</sup>

## What the bound leaves open

- The bound is stated in attempts; bytes do not enter it. In a joint test, a secret comparison is part of each attempt. Moreover, each party must prove that its piece is an honest draw from the specified distribution, which a range proof does not establish.
- [Local tests](reject-gauss.md#local-tests-need-no-free-inputs) on independent coins incur $`T^{1.5}`$ even with checked inputs. This cost is shared by [tests that only send messages](reject-talk.md) under the conditions of that file, the main one being that the proof simulates the messages statistically. No higher cost than the present bound is proved for [inputs bound before the challenge](reject-gauss.md#inputs-bound-before-the-challenge).
- More than $`T`$ signers, and [a proof that prices each leak](reject-gap.md#2-proofs-that-price-the-leak), lie outside the model. If some term is jointly secret, the bound still holds on the polynomials that stay local. If one nonce is used with $`K`$ challenges, the bound holds for $`p/K`$ at error $`K\varepsilon`$ ([section 4 of the first file](reject.md#4-an-error-and-free-inputs)).
- The numbers in Table 1 presuppose the reference deviations, an estimated list of hard key deviations, and the heuristic that each party's key part must be hard to recover. Each of the three is given in [the bound for free inputs](reject-gauss.md). None of them enters the closed form of the theorem.
- The model is a continuous one, in which key parts and pieces are real Gaussians with independent coefficients.

## What Lean covers

[`LowerBounds/Reject/Checked`](../../lean/LowerBounds/Reject/Checked/Main.lean) proves the theorem as stated, for public data with any discrete distribution and for simulations given by measurable densities. The four counts in column 4 are also proved there. A part of a simulation without a density is concentrated on a null set, on which $`F_{\mathbf{u}}`$ has no mass, so the error grows by that part's mass and nothing more. This step is argued by hand rather than in Lean. The joint cut test has proofs for $`T = 9`$, 13 and 17, whose results make up column 6, and a computation for $`T = 67`$. The step that sums the errors uses the Efron–Stein inequality, in Steele's formulation for functions that are not symmetric.
