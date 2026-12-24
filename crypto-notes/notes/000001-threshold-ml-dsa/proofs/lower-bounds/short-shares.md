# Shamir shares are blind, and short shares are many or wide

This file holds the proofs for [short shares](../../ideas/walls/short-shares.md), and [a companion file](local-nonce-sharing.md) takes up short local pieces. Section 3 reuses, for shares, the no-wrap step of [the file on nonces](joint.md). The statements of the claims are written in [Lean](../../lean/LowerBounds/Joint/Statement/Shares.lean), and [a script](../../code/calc/bounds/joint.py) generates the tables of sections 4 to 6 and the bulk of the other numbers.

## 1. Results

FROST ([Komlo and Goldberg, 2020](https://eprint.iacr.org/2020/852)) forms its responses from Shamir shares: party $`h`$ sends $`\mathbf{y}^{(h)} + c\lambda_h\mathbf{s}^{(h)}`$. Section 2 demonstrates why this fails for ML-DSA. A Shamir share is independent of the key, so no holder can test its response against the key, and the other signers see the whole key behind one party's nonce. Sharings whose shares and weights are short escape this, and sections 3 to 7 bound what they cost: short shares leak unless they are wide, sharings into whole pieces need a large number of pieces, and giving each party one short share inflates the variance by a factor. Section 8 switches from sharings to proofs, bounding proofs whose simulator draws local nonce pieces and the response with neither the key nor $`\mathbf{t}`$. No hardness assumption enters any of the results.

| | Class | Bound | Lean |
|-|-|-|-|
| Propositions 1 to 4 | Shamir shares, with or without masks | a share cannot test against the key, and the other signers see $`\mathbf{y}^{(h)} + c\mathbf{s}`$ | `openCommitment`, `shamirBlind`, `insider`, `masks` |
| Theorems 5, 6 | any sharing whose contributions do not wrap | privacy $`\varepsilon`$ costs width $`1/\varepsilon`$, or deviation $`1/\sqrt\varepsilon`$ | `slackTest`, `slackVar` |
| Theorem 7 | the key is a sum of whole pieces | $`\binom{N}{f}/\binom{T-1}{f}`$ pieces | `pieces` |
| Theorem 8 | linear, one real or complex share each | a factor $`T(N-T+1)/N`$ in variance | `oneShare` |
| Theorem 9 | linear over $`\mathbb{Z}[X]/(X^n+1)`$, one share each | slack in $`(1-X)`$, or a leak modulo it | `ringOneShare`, `ringOntoF2` |
| Theorem 10 | local nonce pieces, $`\mathbf{w}`$ open, any rule of release, a simulator that reads neither key nor $`\mathbf{t}`$ (for a hidden $`\mathbf{w}`$, the form with an error only, by a proof on paper in [summed pieces](summed-pieces.md#4-key-free-proofs-with-a-hidden-commitment)) | if exact, the pass rate is at most the box's share of the group | `noKeyFree`, `noKeyFreeExact` |

## 2. Responses on Shamir shares

The share at a point $`x \ne 0`$ of $`\mathbb{Z}_q`$ is $`\mathbf{s} + \sum_{k=1}^{T-1}\mathbf{b}_kx^k`$ with uniform $`\mathbf{b}_k`$.

**Proposition 1** (an opened commitment gives the share). If $`\mathbf{L}\mathbf{A} = \mathbf{I}`$ and $`u`$ is a unit, then $`u^{-1}(\mathbf{z} - \mathbf{L}\mathbf{w}) = \mathbf{s}'`$ for $`\mathbf{w} = \mathbf{A}\mathbf{y}`$ and $`\mathbf{z} = \mathbf{y} + u\mathbf{s}'`$.

The proof is a line of algebra. A uniform $`6 \times 5`$ matrix over $`R_q`$ has no left inverse with probability $`2^{-38}`$, and $`u = c\lambda_h`$ is not a unit with probability $`2^{-15}`$ ([linear votes](linear-votes.md), section 2). A party that opens $`\mathbf{A}\mathbf{y}^{(h)}`$, the way FROST opens $`y^{(h)}G`$, therefore discloses its share in one response. The commitment in the remainder of this file includes a second nonce, $`\mathbf{w} = \mathbf{A}\mathbf{y} + \mathbf{y}'`$.

**Proposition 2** (blind shares). The shares of at most $`T - 1`$ parties are uniform and independent of $`\mathbf{s}`$.

*Proof.* For $`m \le T-1`$ distinct nonzero points, the first $`m`$ columns of the matrix $`(x_i^k)`$ form a diagonal matrix times a Vandermonde matrix, which is invertible. So the map from coefficients to shares is onto, and all its fibres have one size. ∎

Therefore, when the public data depend on $`\mathbf{s}`$ but not on the $`\mathbf{b}_k`$, a party's share can be swapped for a uniform value that the party draws itself, and a test on the share tells keys apart no better than one run by an outsider.

**Proposition 3** (what the other signers see). For $`T`$ signers, let $`\sum_i\lambda_i\mathbf{s}^{(i)} = \mathbf{s}`$, and let $`h`$ add the mask $`\sum_j(r_{jh} - r_{hj})`$, where $`i`$ and $`j`$ know $`r_{ij}`$. The other $`T-1`$ signers remove the mask, add $`c\sum_{j \ne h}\lambda_j\mathbf{s}^{(j)}`$, and hold $`\mathbf{y}^{(h)} + c\mathbf{s}`$.

**Proposition 4** (masks show the sum alone). Let masks be uniform among those that sum to zero. Masked parts add up to the sum of the parts, and two lists $`v, v'`$ with one sum have the same masked distribution, by the shift $`r \mapsto r + v - v'`$ of the masks.

### Why masks alone give a key of short life

When no masks are used, an attacker varies the signer set, gathers $`\lambda\mathbf{A}\mathbf{s}^{(i)} + \mathbf{e}^{(i)}`$ for $`\lambda`$ of its choice, and solves for the share ([threshold Raccoon](https://eprint.iacr.org/2024/184), section 2.2). The masks from its section 2.3 defeat this. The values $`r_{ij}`$ of honest pairs are taken to be fresh in each session, uniform, and independent of one another and of everything else. Each $`r_{ij}`$ transfers a value from $`i`$ to $`j`$: the map from these values to the masks of the honest parts is a homomorphism onto the lists with sum zero, and its output on them is uniform. Values shared with corrupt parties add a known shift, which makes the masks uniform among those with a known sum.<sup>proof</sup> Lean does not cover this step. Proposition 4 limits what a session discloses to the sum of the honest parts, which the masks do not hide. Proposition 3 shows that this sum can be the key itself under one party's nonce, and the sum comes out whether or not it would pass a rejection test. Threshold Raccoon buries it in wide noise, in a 49-bit modulus and with a verifier made for the scheme. The stock verifier demands $`\lVert\mathbf{z}\rVert_\infty \lt \gamma_1 - \beta`$, which keeps the noise narrow and lets [the leaks add up](../../ideas/walls/leaks-and-counts.md). Unless the group tests the sum before it is disclosed, the key must be retired early, as in [Flurry](../../ideas/test-skipped/flurry.md). By Proposition 2, no individual holder of a share can run that test.

### What a blind test can do (sketch)

Even a party whose share is blind can reject. Hold its weighted share $`\mathbf{u}`$ fixed while the other signers average $`c^\ast(\mathbf{y} + c\mathbf{s})`$ over its accepted responses. The average tends to $`G(\mathbf{s} - \mathbf{g})`$, where $`G = \mathbb{E}[c^\ast c]`$ and $`\mathbf{g} = -G^{-1}\mathbb{E}[c^\ast\mathbf{y}]`$, with both expectations over accepted responses. As $`\mathbf{g}`$ depends only on $`\mathbf{u}`$, the other signers learn the key plus independent noise. That noise is no wider than what the party can hide by rejecting.

The limit can be reached. Within each signer set, each member masks its weighted share, samples a short $`\mathbf{r}^{(i)}`$, publishes the difference, and bases its rejection on $`c\mathbf{r}^{(i)}`$. The published differences of a set add up to $`\mathbf{s}`$ minus the sum of its $`\mathbf{r}^{(i)}`$, so that each signer set furnishes a fresh estimate of $`\mathbf{s}`$ whose noise is the sum of the honest $`\mathbf{r}^{(i)}`$. When $`T-1`$ parties are corrupt, there are $`\binom{T-1}{T-m}\binom{N-T+1}{m}`$ sets with $`m`$ honest signers, and the estimate from each has noise of $`m`$ parts, so any set that can be called counts with weight $`1/m`$. The weights add up to 2.5 at 2 of 3 and to 6.33 at 3 of 5, and the variance of $`\mathbf{r}^{(i)}`$ must be larger than that of a hard secret by this factor. The identity $`\binom{N-T+1}{m}/m = (N-T+1)\binom{N-T}{m-1}/m^2`$ shows that the sum is $`N-T+1`$ times the factor of replicated sharing with each piece [split evenly among its holders](../../ideas/test-split/rime-shorter.md), that factor being 1.25 and 2.11. In sum, the construction brings no gain unless few signer sets are ever called. A proof that simulates without the key gets no help from a joint test either, as section 8 shows.

## 3. Short shares leak

A signer set is divided into parts of at most $`f`$ parties, so that all members of a part may be corrupt, and the sum of a part's weighted shares is its *contribution*. The statements below use two parts, $`A`$ and $`B`$, which is adequate for $`T \le 2f`$. If there are more parts, each statement sums over them, as the Lean version does. SEC (section 7), private against 6 with signer sets of 46, calls for eight parts. We argue in one coordinate. Following the file on nonces, a value has *width* $`W`$ if it is confined to an interval of length $`W`$.

**Theorem 5.** Let contributions $`g_A, g_B`$ have widths $`W_A, W_B`$, and let $`g_A + g_B`$ be congruent modulo $`q`$ to the key, which is $`s`$ under a distribution $`\pi`$ and $`s'`$ under $`\pi'`$. Let $`W_A + W_B + \lvert s - s'\rvert \lt q`$. If tests on $`g_A`$ and on $`g_B`$ tell $`\pi`$ from $`\pi'`$ with advantage at most $`\varepsilon_A`$ and $`\varepsilon_B`$, then $`\lvert s - s'\rvert \le \varepsilon_AW_A + \varepsilon_BW_B`$.

*Proof.* Over both distributions, $`g_A + g_B`$ less the key is a multiple of $`q`$ that moves by less than $`q`$, so it is one constant. Take means: $`s - s' = (\mathbb{E}g_A - \mathbb{E}'g_A) + (\mathbb{E}g_B - \mathbb{E}'g_B)`$. The test that accepts with chance $`(g_A - \min)/W_A`$ bounds the first bracket by $`\varepsilon_AW_A`$, and likewise the second. ∎

The proof uses two efficient tests. Provided $`W_A + W_B + 1 \lt q`$, one of them detects a shift of the key by 1 with advantage greater than $`2^{-23}`$. This rules out privacy in the sense of Shamir's scheme for any sharing with short shares, and the security proof of such a sharing must show that the unknown part is still a hard MLWE secret.

**Theorem 6.** Let $`s = g_A + g_B`$. If no estimate of $`s`$ that is linear in one contribution has mean squared error below $`(1-\varepsilon)\mathrm{Var}(s)`$, then $`\mathrm{sd}(g_A) + \mathrm{sd}(g_B) \ge \mathrm{sd}(s)/\sqrt\varepsilon`$.

*Proof.* For each real $`\alpha`$, $`\mathbb{E}s + \alpha(g_A - \mathbb{E}g_A)`$ is an estimate from the view of $`A`$, so its mean squared error is at least $`(1-\varepsilon)\mathrm{Var}(s)`$. The best $`\alpha`$ gives $`\mathrm{Cov}(s, g_A)^2 \le \varepsilon\mathrm{Var}(s)\mathrm{Var}(g_A)`$. Add the two bounds to $`\mathrm{Var}(s) = \mathrm{Cov}(s, g_A) + \mathrm{Cov}(s, g_B)`$. ∎

The premise is limited to linear estimates that use only one contribution. A view that includes $`\mathbf{t}`$ determines the key, and for such a view $`\varepsilon = 1`$. The impossibility of perfect privacy for short shares is known informally ([Hermine](https://eprint.iacr.org/2026/419); [Arzaki et al., 2026](https://eprint.iacr.org/2026/2841), section 1.2), and Theorems 5 and 6 put numbers on the cost. Two independent halves attain the bound at $`\varepsilon = 1/2`$, and Gaussian contributions $`s/2 \pm r`$ attain it at any $`\varepsilon`$, where $`\varepsilon = \mathrm{Var}(s)/(4\mathrm{Var}(g_A))`$. Shares that wrap are exempt: uniform shares modulo $`q`$ have $`\varepsilon = 0`$.

## 4. Whole pieces

The key is a sum of pieces. Piece $`p`$ is known whole to a set $`\mathcal{H}_p`$ of holders and to nobody else.

**Theorem 7.** Let every $`T`$ parties together hold every piece, and let every $`f`$ parties miss one. Then there are at least $`\binom{N}{f}/\binom{T-1}{f}`$ pieces. At $`f = T-1`$ there are at least $`\binom{N}{T-1}`$, and each party holds at least $`\binom{N-1}{T-1}`$.

*Proof.* The complement of $`\mathcal{H}_p`$ contains no $`T`$ parties, so it has at most $`T-1`$ and contains at most $`\binom{T-1}{f}`$ sets of size $`f`$. Each set of size $`f`$ lies in some such complement. At $`f = T-1`$ a set $`J`$ that misses $`p`$ is the complement of $`\mathcal{H}_p`$, so distinct $`J`$ give distinct pieces, and a party outside $`J`$ holds that piece. ∎

| $`T`$ of $`N`$ (computed) | 2 of 3 | 3 of 5 | 7 of 10 | 17 of 25 | 67 of 100 |
|-|-|-|-|-|-|
| pieces at $`f = T-1`$ | 3 | 10 | 210 | 2,042,975 | $`5.8 \cdot 10^{26}`$ |
| for each party | 2 | 6 | 84 | 735,471 | $`2.0 \cdot 10^{26}`$ |

Replicated sharing, introduced by [Ito, Saito and Nishizeki, 1987](../../references.md#isn87), achieves these counts. At $`f = T-1`$ the count is that of Simmons, Jackson and Martin (1991), in the form stated by [Iwamoto, Yamamoto and Ogawa](https://arxiv.org/abs/cs/0506064) (Theorem 3). When there is a gap, the count is the covering bound, which [Micali and Sidney, 1995](../../references.md#ms95) prove with the same counting and attribute to Schönheim (Theorem 1). In the gapped case $`T = 2f+1`$ of $`N = 3f+1`$, the bound is 2, 4, 11 and 85 at $`f = 1, 2, 4, 8`$ and $`4.1 \cdot 10^7`$ at $`f = 33`$. The ratio of the bound at consecutive values of $`f`$ tends to $`27/16`$. The smallest possible count is a covering number (5 at $`f = 2`$, by [a search](../../code/calc/bounds/joint.py)). A greedy choice exceeds it by a factor of at most $`1 + \ln\binom{T-1}{f}`$, since each new set covers at least the average fraction of what is still uncovered. At 17 of 25 with $`f = 8`$, 880 pieces are sufficient.

Theorem 7 admits a variant for parties that lose their pieces. There, the requirement that any $`T`$ parties can sign is dropped, $`f = T-1`$ is kept, and no piece may be lost when any $`e \le N - T`$ parties forget theirs. This forces $`\lvert \mathcal{H}_p\rvert \gt e`$. Single out $`e+1`$ holders of each piece. Each $`J`$ has one of these sets in its complement, which bounds the number of pieces from below by the Turán number, the size of the smallest family of $`(e+1)`$-sets such that each $`(N-T+1)`$-set contains one ([Lean](../../lean/LowerBounds/Copies/Main.lean), `LowerBounds.Copies.Main.pieces`). Conversely, a key of this kind can be built from such a family: assign each of its sets one piece, held by exactly its members. When $`e`$ parties forget, one holder survives, and outside any $`T - 1`$ parties the other $`N - T + 1`$ contain a set of the family, whose piece those $`T - 1`$ lack.<sup>proof</sup> This is relevant to a group that must survive the loss of $`e`$ memories and can call on all remaining parties: between them they still hold every piece, but a set of $`T`$ need not. At $`e = 1`$ the count, by Turán's theorem, is the number of edges of $`N-T`$ cliques of nearly equal size, which is 4 at 3 of 5, 27 at 17 of 25 and 102 at 67 of 100.

## 5. One share each

We treat the key $`s`$ and the shares $`m_1, \dots, m_N`$ as centred real random variables, i.e. as vectors whose squared length is the variance. The model is that of [Dibert and Csirmaz, 2014](https://eprint.iacr.org/2012/411) (section 7). They also compute what $`T-1`$ shares of Shamir's scheme over the reals leave (section 4.1).

**Theorem 8.** Let every set $`S`$ of $`T`$ parties rebuild $`s = \sum_{i \in S}\lambda_{S,i}m_i`$ with real weights. Then there are a set $`J`$ of $`T-1`$ parties, a party $`h \notin J`$ and a linear estimate $`e`$ of $`s`$ from the shares of $`J`$ with

```math
\mathrm{Var}(\lambda_{S,h}m_h) \ge \frac{T(N-T+1)}{N}\,\lVert s - e\rVert^2, \qquad S = J \cup \lbrace h\rbrace.
```

In other words, the term to be masked by $`h`$ has at least that factor times the variance of what remains hidden from $`J`$.

*Proof.* If some $`\lambda_{S,h}m_h`$ is zero, take $`e = s`$. Otherwise fix any set $`J_0`$ of $`T-1`$ parties: each share lies in the span of $`s`$ and the shares of $`J_0`$, so all lie in $`T`$ dimensions. Scale the shares to unit vectors $`u_i`$.

1. *One step.* For vectors $`p_i`$ in $`d`$ dimensions with $`\Lambda = \sum_i\lVert p_i\rVert^2`$, Welch's inequality gives $`\sum_{i,j}\langle p_i, p_j\rangle^2 \ge \Lambda^2/d`$ (it is $`\mathrm{tr}F^2 \ge (\mathrm{tr}F)^2/d`$ for $`F = \sum_ip_ip_i^\top`$). So some $`p_j \ne 0`$ has $`\sum_i\langle p_i, p_j\rangle^2/\lVert p_j\rVert^2 \ge \Lambda/d`$. Projecting $`p_j`$ away leaves $`d-1`$ dimensions and at most $`\Lambda(d-1)/d`$.
2. After $`T-1`$ steps from $`\Lambda = N`$, $`d = T`$, the squared distances of the $`u_i`$ from the span of the chosen set $`J`$ sum to at most $`N/T`$. One of the $`N-T+1`$ parties outside $`J`$ has squared distance at most $`N/(T(N-T+1))`$.
3. Now $`s - \lambda_{S,h}m_h`$ lies in the span of $`J`$, so $`s`$ is as far from it as $`\lambda_{S,h}m_h`$. ∎

The regular simplex meets the bound at $`N = T+1`$. The proof works unchanged over $`\mathbb{C}`$, as the Lean version does, and hence the bound holds at each embedding of a ring, with a set $`J`$ that may depend on the embedding. It does not hold for weights that act slot by slot with variances summed over the slots ([Lean](../../lean/LowerBounds/Joint/Witness/Limits.lean)). Lean states the failure. The counterexample in its proof has three slots at 2 of 3, and there each pair has the factor $`1.5/1.2 = 1.25`$. Such a case is realised by ring weights with slack. If the shares are rounded to coefficients in $`\frac{1}{64}\mathbb{Z}`$ and the weights are kept exact, with their denominators cleared by a large slack, the worst pair reaches 1.27, under the theorem's 1.33.<sup>[computed](../../code/calc/bounds/local-nonce-sharing.py)</sup> For short integral weights the question remains unresolved. When $`N = T + 1`$, Shamir's sharing at the $`N`$-th roots of unity coincides with the regular simplex, which means it attains the bound at 2 of 3 and 3 of 4. In the remaining cells of the table below it lies well above the bound. Away from the unit circle there are better points: at 2 of 4, the vertices of a regular tetrahedron on the Riemann sphere achieve the bound of 1.5.<sup>[computed](../../code/calc/bounds/shamir-points.py)</sup> How close the best points get is not known. In the ring of ML-DSA the only roots of unity have order $`2^i`$, and at the ring's own points the factor is even larger:

| Variance factor (computed) | 2 of 3 | 3 of 5 | 7 of 10 | 17 of 25 | 67 of 100 |
|-|-|-|-|-|-|
| Theorem 8 | 1.33 | 1.80 | 2.80 | 6.12 | 22.78 |
| Shamir at the $`N`$-th roots of unity, at least | $`2^{0.4}`$ | $`2^{1.9}`$ | $`2^{6.6}`$ | $`2^{27.9}`$ | $`2^{141.3}`$ |
| Shamir at consecutive $`2^i`$-th roots | $`2^{1.0}`$ | $`2^{5.1}`$ | $`2^{17.2}`$ | $`2^{42.8}`$ | $`2^{201.1}`$ |
| Shamir at $`1, X, X^2, \dots`$, worst embedding | $`2^{14.7}`$ | $`2^{29.6}`$ | $`2^{78.5}`$ | $`2^{175.2}`$ | $`2^{480.5}`$ |

The Shamir rows take independent coefficients of one variance, and for $`J`$ the arc round $`h`$.

Theorem 8 averages in its last step, and when $`N - T`$ is large a packing argument does better. Let $`T \ge 2`$ and $`M = N - T + 2`$. Then Theorem 8 also holds with the factor $`TM^3/(2\pi^2N)`$ for real weights and $`TM^2/(8N)`$ for complex ones.<sup>proof</sup> Stop step 2 after $`T - 2`$ steps. The $`M`$ parties not yet chosen leave vectors $`p_h`$ in two dimensions, of lengths $`a_h`$ with $`\sum_ha_h^2 \le 2N/T`$. If some $`p_h`$ is zero, take $`e = s`$. Otherwise adding a party $`i`$ to the chosen set leaves $`u_h`$ at distance $`a_h\sin\theta`$, for the angle $`\theta`$ between the lines of $`p_h`$ and $`p_i`$. Let $`\delta`$ be the least such distance. Over $`\mathbb{R}`$, the angles $`\theta_h`$ from each line to the next sum to $`\pi`$, and $`\delta \le a_h\theta_h`$, so Hölder's inequality gives $`M\delta^{2/3} \le (2N/T)^{1/3}\pi^{2/3}`$. Over $`\mathbb{C}`$, the lines are points of the Riemann sphere, at twice their angle apart. For the angle $`\theta_h`$ to the nearest other line, the caps of radius $`\theta_h`$ do not overlap, so their areas $`2\pi(1 - \cos\theta_h)`$ sum to at most $`4\pi`$. Hence $`\sum_h\sin^2\theta_h \le 2\sum_h(1 - \cos\theta_h) \le 4`$, and the Cauchy-Schwarz inequality gives $`M\delta \le 2\sqrt{2N/T}`$. Step 3 is unchanged, and the factor is $`1/\delta^2`$ at the pair that attains $`\delta`$.

For real weights this passes Theorem 8 in the last four cells of the table, with 1.94, 4.43, 34.4 and 1,455, rounded down. For complex weights it does so in the last two, with 8.5 and 102.<sup>[computed](../../code/calc/terms/short_shares.py)</sup><sup>[computed](../../code/calc/terms/serac_robust.py)</sup> Both bounds concern the worst signer and are polynomial. At 17 of 25 and 67 of 100 they lie far under the Shamir rows.

## 6. One share each, over the ring

Party $`i`$ holds $`\langle\mathbf{a}_i, \rho\rangle`$, where $`\rho_0`$ is the secret and the rest of $`\rho`$ is random. Any $`T`$ parties rebuild $`\varsigma\rho_0`$ with weights in the ring, and $`\varsigma`$ is the *slack*. At slack 1, and with the condition that follows, this is the span program over a ring of [Cramer and Fehr, 2002](https://eprint.iacr.org/2002/036) (Definition 6). For any $`T-1`$ parties we ask for some $`\kappa`$ with $`\kappa_0 = 1`$ that is orthogonal to their rows: this says that their shares allow every secret, which is perfect privacy when the rest of $`\rho`$ is uniform in a finite module. In general their shares fix $`\rho_0`$ modulo the ideal of all such $`\kappa_0`$, and the proof below shows that the slack or one of these ideals lies in the kernel of $`\varphi`$. The second case can be cheap: the shares $`\rho_1`$, $`\rho_0 + \rho_1`$ and $`\rho_0 + (1-X)\rho_1`$ have slack 1 at 2 of 3 (the last pair has weights $`1 + X^{n-1}`$ and $`-X^{n-1}`$), and the third shows one bit of each polynomial, $`\rho_0 \bmod (1-X)`$.

**Theorem 9.** Let $`\varphi`$ map the ring onto $`\mathbb{F}_2`$, and let $`1 \lt T \lt N`$. Then $`\varphi(\varsigma) = 0`$. For $`\mathbb{Z}[X]/(X^n+1)`$ and $`X \mapsto 1`$ the kernel is $`(2, 1-X)`$, which is $`(1-X)`$ since $`2 = 1 - X^n`$.

*Proof.* Suppose $`\varphi(\varsigma) = 1`$, and work in $`\mathbb{F}_2`$. For a set $`S`$ of size $`T`$ and any $`\kappa`$ with $`\kappa_0 = 1`$, $`\sum_{i \in S}\lambda_i\langle\mathbf{a}_i, \kappa\rangle = 1`$. The vector $`\kappa`$ of $`S \setminus \lbrace i\rbrace`$ shows $`\lambda_i = 1`$. So $`\sum_{i \in S}\langle\mathbf{a}_i, \kappa\rangle = 1`$ for all $`S`$. Compare the $`T`$-subsets of a set $`U`$ of size $`T+1`$: $`\langle\mathbf{a}_i, \kappa\rangle`$ is the same for all $`i \in U`$. Take $`\kappa`$ for $`T-1 \ge 1`$ parties of $`U`$. The common value is 0, and the sum is not 1. ∎

Theorem 9 is, via $`\varphi`$, the known fact that $`\mathbb{F}_2`$ has too few points for such a threshold. Cramer and Fehr prove their Proposition 2 by reducing modulo 2, following Karchmer and Wigderson. Comparing $`T`$-subsets is the argument of [Ball et al.](https://doi.org/10.4230/LIPIcs.ITC.2021.12) for their bound $`2N - 1`$. Cramer and Fehr also show that with perfect privacy and slack 1, parties need on average order $`\log N`$ shares, and that $`\lfloor\log_2 N\rfloor + 2`$ are enough (Corollary 1).

[Albrecht and Lai, 2021](https://eprint.iacr.org/2021/202) obtain further results for Shamir sharing. A set of points is $`(\varsigma, T)`$-subtractive if every product of $`T-1`$ differences divides the slack $`\varsigma`$ (Definition 6), which makes $`\varsigma`$ times each Lagrange weight a ring element. For such points the slack lies in $`(1-X)^e`$ with $`e \ge \sum_{i \ge 1}\min(\lceil N/2^i\rceil - 1, T-1)`$ (Proposition 12, Lemma 2). The points $`0, 1, X, \dots, X^{2^i - 1}`$ can be used by up to $`2^i + 1`$ parties (Theorem 1). The point 0 can be used only if the secret is in the leading coefficient, in which case $`T-1`$ shares remain consistent with every secret. If the secret is the constant term, 0 has to be removed. The second row of the table below is then the one that applies, and their theorem yields 2 and 8 in the first two cells. Points that need little slack are clustered at one embedding, and that is where the variance factor of section 5 is largest.

| Exponent $`e`$ at $`n = 256`$ (computed) | 2 of 3 | 3 of 5 | 7 of 10 | 17 of 25 | 67 of 100 |
|-|-|-|-|-|-|
| needed by any $`(\varsigma, T)`$-subtractive set | 1 | 3 | 7 | 22 | 95 |
| needed by $`1, X, \dots, X^{N-1}`$ | 2 | 6 | 18 | 60 | 339 |
| needed by $`0, 1, X, \dots, X^{N-2}`$ | 1 | 3 | 18 | 53 | 339 |
| given by their Theorem 1 | 1 | 4 | 24 | 80 | 448 |

The slack this requires is small. $`1 - X^{2^k}`$ generates $`(1-X)^{2^k}`$, and 2 generates $`(1-X)^{256}`$. Hence $`1 - X^{64}`$ is enough at 17 of 25 and $`2(1 - X^{128})`$ at 67 of 100. Slack 2 covers 129 parties (128 if the point 0 is excluded) for thresholds up to $`T = 16`$. Because such a $`\varsigma`$ is a unit modulo $`q`$, the key $`\varsigma\mathbf{s}`$ with $`\mathbf{t} = \varsigma(\mathbf{A}\mathbf{s}_1 + \mathbf{s}_2)`$ is the same MLWE instance. Its coefficients are up to two or four times as large, which puts it outside the standard's key distribution, though the verifier does not see this. The signer does. With the worst-case margin raised to $`2\beta`$ or $`4\beta`$ in the standard's tests on $`\mathbf{z}`$ and on the low bits, and the verifier's bound $`\gamma_1 - \beta`$ kept, one attempt in about 26 or 680 passes them at ML-DSA-65, against one in 5.1. A test that reads only the length of the shift sees its mean square grow by 2 or 8.<sup>[computed](../../code/calc/terms/serac_robust.py)</sup> The weights and shares, by contrast, grow quickly in size, as seen in section 5.

## 7. Published sharings against the bounds

| Sharing | Shares for each party | Which class it leaves |
|-|-|-|
| replicated | $`\binom{N-1}{T-1}`$ | none: it meets Theorem 7 |
| Vandermonde, in [Hermine](https://eprint.iacr.org/2026/419) ($`N \le 64`$), which adapts [Desmedt, Di Crescenzo and Burmester, 1994](https://doi.org/10.1007/BFb0000421) as SEC reads it | $`O\left(\binom{T-1+\lceil\log_2N\rceil}{T-1}\right)`$ | Theorem 7: pieces depend on each other, and a signer set uses some of them |
| random ramp ([del Pino et al., 2025](https://eprint.iacr.org/2025/871), withdrawn for Hermine) | typically the security parameter | all exact thresholds, by a gap |
| SEC, from expanders ([Arzaki et al., 2026](https://eprint.iacr.org/2026/2841)) | 1 | Theorems 8 and 9, by a gap: private against 6 of 60; a random set of 46 rebuilds with chance 0.99, and every set of 56 |
| black-box sharing ([Cramer and Fehr, 2002](https://eprint.iacr.org/2002/036), Corollary 1) | $`\lfloor\log_2 N\rfloor + 2`$ | Theorems 8 and 9 by several shares; slack 1, with long weights |
| weights in $`\lbrace 0, \pm1\rbrace`$ from monotone formulas ([Benaloh and Leichter, 1988](https://doi.org/10.1007/0-387-34799-2_3), with Boppana's formulas) | $`O(\min(T, N-T)^{4.3}\log N)`$ on average | shares are uniform modulo $`q`$, so not short; with short pieces they become short and privacy computational (SEC, note b), a short sharing with an exact threshold and polynomially many shares |
| Shamir with denominators cleared ([Boneh et al., 2018](https://eprint.iacr.org/2017/956), among others) | 1 | the modulus grows with $`N!^2`$ |

Apart from black-box sharing, the counts come from SEC, Table 1. The last row is taken from threshold Raccoon, section 2.2. Theorems 5 and 6 apply to all of the short sharings, and the privacy of each is proved computationally. [Ball, Çakan and Malkin, 2021](https://doi.org/10.4230/LIPIcs.ITC.2021.12) prove that a perfectly private linear threshold sharing with weights 0 and 1 needs a total of at least $`2N-1`$ field elements for $`1 \lt T \lt N`$, and order $`N\log N`$ for $`2 \lt T \lt N`$ when unauthorized shares are uniform.

Two problems are still unsolved. The first is a short sharing with an exact threshold that gives each party one share or a few, which SEC calls for in its conclusion. The second is whether, at a fixed ratio of $`T`$ to $`N`$, one share per party forces a factor that grows faster than any polynomial, as the Shamir rows of section 5 do. The bounds there are polynomial.

## 8. Local pieces under any test

We retain Shamir's sharing and local nonce pieces, and allow an arbitrary protocol, with an arbitrary ideal functionality, to decide whether the response is released. The shares of $`T-1`$ parties reveal no information about the key. The proofs under consideration simulate those parties' view of an accepted attempt without the key. We fix the challenge and all common data, the latter containing every public term of the response but not $`\mathbf{t}`$. In the same way as [local nonces](../../ideas/walls/local-nonces.md), the simulator samples the pieces and the response without using $`\mathbf{t}`$.

Two signers have pieces $`x, y`$ in a finite abelian group $`G`$, independent given the other pieces $`r`$. The key $`a`$ shifts the response by $`v_a = c\mathbf{s}_1`$, and $`F_a(x, y, r)`$ weighs the outcomes that pass, all with the response $`u`$, the sum of the pieces and the shift, in the box $`B`$. A simulator for the coalition that sees $`x`$ gives weights $`S_1(x, r, u)`$, and its *error* is the mean over $`a`$ of $`\sum(\sqrt{F_a} - \sqrt{S_1})^2`$. Likewise $`S_2(y, r, u)`$.

**Theorem 10** ([Lean](../../lean/LowerBounds/Joint/Statement/KeyFree.lean)). If both errors are at most $`\mathcal{E}`$, then for every $`m`$ the pass rate is at most $`18m\mathcal{E} + \lvert B\rvert\,\mathrm{col}_m`$, where $`\mathrm{col}_m`$ is the chance that two sums of $`m`$ independent shifts are equal. If both errors are zero, it is at most $`\lvert B\rvert/\lvert\Gamma\rvert`$ for the group $`\Gamma`$ that the differences of shifts generate.

*Proof.* Put $`\psi_a = \sqrt{F_a}`$, and let $`V_d`$ move $`d`$ from $`x`$ to $`y`$.

1. $`S_1`$ reads the key through $`u`$ alone, so it joins $`\psi_a`$ to $`\psi_{a'}`$ with $`y`$ shifted by $`v_a - v_{a'}`$, at two errors. $`S_2`$ does so with $`x`$. Walk from $`a`$ to $`a_2`$ by $`S_1`$, to $`a_1`$ by $`S_2`$, and back to $`a`$ by $`S_1`$. The shifts add up to $`V_d`$ with $`d = v_{a_1} - v_{a_2}`$, so $`\lVert\psi_a - V_d\psi_a\rVert^2`$ has mean at most $`36\mathcal{E}`$.
2. Let $`P`$ average $`V_{v_a}`$ over keys, and put $`A_k = \lVert P^k\psi\rVert^2`$. Step 1 says that $`A_0 - A_1`$ has mean at most $`18\mathcal{E}`$. $`P`$ commutes with its adjoint, so $`2A_{k+1} = 2\langle P^k\psi, P^\ast P^{k+1}\psi\rangle \le A_k + A_{k+2}`$. Hence $`A_0 - A_m \le m(A_0 - A_1)`$.
3. $`V_d`$ keeps $`x + y`$. On a line of fixed sum, $`P^m`$ is a convolution, so the squared norm there is at most $`\mathrm{col}_m`$ times the square of the sum of $`\psi`$. That sum is zero off the box. On it, $`\psi`$ lies under the root of a product of two distributions, and so sums to at most the root of the weight of $`r`$. So $`A_m \le \lvert B\rvert\,\mathrm{col}_m`$, and the mean of $`A_0`$ is the pass rate.

For exact simulators $`\psi_a`$ is fixed by all of $`\Gamma`$; apply step 3 to the uniform average over $`\Gamma`$. ∎

Uniform pieces attain the exact bound when $`\Gamma = G`$. If the challenge is a unit, $`\Gamma`$ is $`R_q^5`$ itself, and the box occupies a fraction $`2^{-3838.9}`$ of it. For the standard's key and any challenge, at most 31 of the 256 roots are zeros of $`c`$, since $`q^{32}`$ is bigger than $`\tau^{128}`$, the bound on the norm of $`c`$. As a result, 1,125 coordinates collide independently. At $`m = 2^{41}`$ the second term is under $`2^{-273}`$, and an error of $`2^{-47}`$ times the pass rate $`p`$ entails $`p \lt 2^{-272}`$. An absolute error of $`2^{-47}`$ gives only $`p \le 0.29`$ at that value of $`m`$. A unit challenge needs only $`m = 2^{35}`$, and there the box term is $`2^{-889}`$.<sup>[computed](../../code/calc/bounds/joint.py)</sup> Derived from 1,125 coordinates, the bound on the box term drops below 1 only from about $`m = 2^{39.2}`$ on, and the box term of a unit challenge, the smallest of all, does so only from about $`2^{33.6}`$ on.<sup>[computed](../../code/calc/bounds/joint.py)</sup> For the first term to be below $`p`$, the relative error must be under $`1/(18m)`$. All told, the count on 1,125 coordinates is uninformative for relative errors of more than about $`2^{-43}`$, and for no challenge does the theorem say anything once relative errors go above roughly $`2^{-38}`$.

The bound is sensitive to the contents of the common data. The public key determines $`\mathbf{s}_1`$, so putting $`\mathbf{t}`$ in the data leaves a single key. In that case $`\mathrm{col}_m = 1`$ and the bound is vacuous. If $`\mathbf{w}`$ is revealed, $`\mathbf{A}`$ may be fixed. This is because $`\mathbf{t}`$ appears only in the commitment and in the public checks after release, and the challenge is independent of the pieces.

If instead $`\mathbf{w}`$ is hidden, consider the standard's $`\mathbf{s}_1`$, a uniform $`\mathbf{A}`$, and pieces whose sampling uses neither $`\mathbf{A}`$ nor $`\mathbf{t}`$. The simulator is allowed one draw that ignores $`\mathbf{A}`$ and $`\mathbf{t}`$. This draw is followed by a filter on $`\mathbf{A}\mathbf{z} - c\mathbf{t}`$, $`\mathbf{t}`$ and that draw. On average over $`\mathbf{A}`$, the filter reduces to one function of the draw, except when $`\mathbf{s}_1`$ is a multiple of $`\mathbf{z}`$ at some root. That event has probability less than $`2^{-83.99}`$. An error of $`2^{-47}`$ times $`p`$ then implies $`p \lt 2^{-36}`$. It implies $`p \lt 2^{-272}`$ if the mass of the draw is at most $`17p`$, for instance with a filter that keeps one draw in 16 or more.<sup>[proof](summed-pieces.md#4-key-free-proofs-with-a-hidden-commitment); [computed](../../code/calc/bounds/summed-pieces.py)</sup> The version for exact simulators does not extend to this setting.

Theorem 10 is a bound on proofs of this kind. It does not bound schemes. A proof can get around it in five ways: by using a jointly secret term, which makes the two pieces dependent; by using short key parts, which the proof hands to the coalition; by relying on a cap on the number of signatures; by using a simulator whose draw uses $`\mathbf{A}`$ and $`\mathbf{t}`$ (open); or by using a simulator that is close only under a hardness assumption, since the error above is a distance between distributions. Short pieces are treated in [the companion file](local-nonce-sharing.md). It bounds the error at every pass rate for simulators that do not filter on $`\mathbf{A}\mathbf{z} - c\mathbf{t}`$, with no independence assumption. It also identifies the short sharing that the pieces induce.

## 9. What Lean covers

Propositions 1–4 and Theorems 5–10 are proved in Lean as stated, in a model that departs from the text as follows:

- shares lie in any finite vector space;
- distributions are finite;
- the scalars in Theorem 8 are real or complex;
- in Theorem 9 the kernel is taken as $`(2, 1-X)`$.

The [witnesses](../../lean/LowerBounds/Joint/Witness/Shares.lean) are replicated sharing, two independent signs, wrapping shares, uniform pieces, a 2-of-3 sharing over $`\mathbb{Z}`$ with slack 2, and three shares over $`\mathbb{Z}`$ with slack 1 that leak modulo 2 (the case $`n = 1`$).

The Lean formalization omits the two subsections that follow Proposition 4 (among them the step on pairwise masks), the greedy remark in section 4, the converse on Turán families, the packing bounds at the end of section 5, the figures after Theorem 10, and the cited results.

Our results draw on work that we admire: FROST, by [Komlo and Goldberg, 2020](https://eprint.iacr.org/2020/852); the masks, together with the attack they prevent, taken from [threshold Raccoon](https://eprint.iacr.org/2024/184); span programs over rings, due to [Cramer and Fehr, 2002](https://eprint.iacr.org/2002/036); subtractive sets of points, by [Albrecht and Lai, 2021](https://eprint.iacr.org/2021/202); the geometric model used in section 5, from [Dibert and Csirmaz, 2014](https://eprint.iacr.org/2012/411); the comparison of subsets, which comes from [Ball, Çakan and Malkin, 2021](https://doi.org/10.4230/LIPIcs.ITC.2021.12); and replicated sharing, originating with [Ito, Saito and Nishizeki, 1987](../../references.md#isn87).
