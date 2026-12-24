# The ranked pick: mass identity and caps

One nonce is paired with $`J`$ challenges, and a hidden rank selects one of those that pass a common test. We prove that challenge $`k`$ is picked with probability proportional to $`e^{\theta_k}`$ and that the response follows the nonce's distribution, provided the $`i`$-th largest score stays below the $`i`$-th cap. We also bound the caps. The statements concern a single attempt in ideal arithmetic on a Gaussian nonce, with all values drawn as the rule prescribes. They give no bound on a forger's success probability. They are used by [Fewer attempts](../ideas/test-hidden/fewer-attempts.md) and [the ranked pick on Glaze](../ideas/test-hidden/glaze-ranked-pick.md). Notation follows [the signing layer](../specs/moulin-signing.md), with two changes: $`J`$ denotes the number of challenges, and scores, caps, masks and $`P`$ are measured in units of $`6\sigma_x^2`$.

## Rule

The public caps $`\tau_1 \ge \dots \ge \tau_J`$ define $`Z = \sum_i e^{\tau_i}`$ and $`M = Z/J`$. An attempt consists of a nonce and $`J`$ challenges, and challenge $`k`$ has score $`\theta_k`$. The attempt draws three things: a rank $`i`$ with probability $`e^{\tau_i}/Z`$, one standard exponential $`E_0`$, and $`J`$ masks $`r_k`$ uniform modulo $`P`$. It then sets $`E = E_0 - \tau_i`$ using the cap of that rank. The draws are mutually independent and independent of the nonce and the challenges. They are used for this attempt only.

The opened values are $`v_k = \theta_k + E + r_k`$ modulo $`P`$. A public rule assigns to each $`v`$ a measurable set $`\mathcal{V}(v) \subseteq [0, \infty)`$. The bit $`b_k`$ equals 1 if and only if $`\theta_k + E`$ lies in $`\mathcal{V}(v_k)`$. A place lacking a challenge or a mask is assigned the empty set, which makes $`b_k = 0`$. It opens no $`v_k`$ and sends nothing later. Define $`F_k = \sum_{j \le k} b_j - i + 2J(1 - b_k)`$. It vanishes if and only if $`k`$ is the $`i`$-th place with $`b = 1`$, and this still holds modulo any integer that is at least $`3J`$. Hence at most one $`F_k`$ is zero. The outcome is this $`k`$ together with its response $`\bar{\mathbf{z}}`$, or no pick when no such $`k`$ exists. The view contains the $`v_k`$ and the outcome, and no further information about $`i`$, $`E`$, the $`b_k`$ or the $`F_k`$.

In the signing layer, [the sum of the admitted cell bits](../specs/moulin-signing.md#72-the-accept-bit) is a bit of this kind for a value that does not wrap modulo $`P`$, with $`\mathcal{V}(v)`$ contained in the window. That layer's noise is exponential only between $`2^{33}`$ (0.003 in our units) and $`\Omega`$. Because $`E_0 = (\theta_k + E) - \theta_k + \tau_i`$, a window for the pick starts at that lower end and ends at or below $`\Omega - \tau_1 - 16.8B`$, for scores of $`-16.8B`$ or more. The window of [a parameter set](../specs/moulin-signing.md#2-parameters) ends near $`\Omega - 16.8B`$, by condition 2 in that section, and is unsuitable for the pick.

## Theorem

**Theorem** (mass identity of the ranked pick; ideal arithmetic, Gaussian nonce). Fix key and challenges, and let $`g(v) = \int_{\mathcal{V}(v)} e^{-x} dx`$. In the ideal view the $`v_k`$ are uniform, $`k`$ is picked with chance $`g(v_k)/Z`$, and the response has the nonce's own distribution. Let $`\theta_{(i)}`$ be the $`i`$-th largest score and $`\delta_0 = Z^{-1}\sum_i \mathbb{E}(e^{\theta_{(i)}} - e^{\tau_i})_+`$. Then the real mass of each outcome $`(k, \bar{\mathbf{z}})`$ is at most the ideal one, the missing mass is at most $`\delta_0`$, and it goes to the outcome with no pick.<sup>proof; [Lean](../lean/Pick/Statement.lean) for a nonce on a countable group, at fixed $`v_k`$</sup>

*Proof.* The masks are uniform and independent, so the $`v_k`$ are too, and only the bits $`b_k`$ read them later. Fix them and the nonce, and put $`V = e^{-E}`$. Given rank $`i`$, $`V`$ is uniform on $`(0, e^{\tau_i}]`$, so the pair $`(i, V)`$ has density $`1/Z`$ there. Let $`A(V)`$ be the set of $`j`$ with $`\theta_j - \ln V \in \mathcal{V}(v_j)`$. For $`k \in A(V)`$ exactly one rank picks $`k`$, its place $`j_k`$ in $`A(V)`$. Hence $`\Pr[k] = Z^{-1}\int 1[k \in A(V)] \cdot 1[V \le e^{\tau_{j_k}}]\, dV`$. Without the second factor the integral is $`e^{\theta_k}g(v_k)`$, and the nonce's density times $`e^{\theta_k}`$ is its density at the shifted point. A height is lost at place $`j`$ only if $`e^{\tau_j} \lt V \le e^{\theta_{(j)}}`$, and each place is held by one $`k`$ at most. $`\square`$

## The caps

At rank 1 the bound concerns the maximum of $`J`$ normal scores whose standard deviations are each at most $`B`$. For $`i \ge 2`$, Chernoff's bound on the sum of the scores of $`i`$ challenges is combined with a union bound over sets of $`i`$ challenges. The bound is valid for a Gaussian nonce, for any key that passes the key test, and for *fresh* challenges: answers of a random oracle on distinct new inputs, kept if they pass the challenge filter. Its derivation has four steps.

1. *Challenges.* The random part of a score is $`-2\langle c, u\rangle/\sigma_x^2`$, with $`u`$ the product of nonce and key. Conditional on $`u`$, fresh challenges are independent, and $`\mathbb{E}_c e^{\lambda\langle c, u\rangle} \le \exp(1.179\,\lambda^2 \cdot 49\lVert u\rVert^2/512)`$. The inequality follows in two steps. Averaging over the signs gives the product of $`\cosh(\lambda u_j)`$ over the 49 places. Since the places are negatively associated, the mean over them is at most $`\prod_j \bigl(1 + \frac{49}{256}(\cosh(\lambda u_j) - 1)\bigr)`$. For every $`x`$ we also have $`\ln\bigl(1 + \frac{49}{256}(\cosh x - 1)\bigr) \le 1.179 \cdot 49x^2/512`$, with the ratio largest near $`x = 3.6`$.<sup>[computed](../code/calc/variants/_ranked_pick.py)</sup> Conditioning on the filter loses a factor of $`0.694^{-i}`$. Here 0.694 is [the share of challenges that pass it](../security/moulin-distributions.md), a rate that has no proof.<sup>[measured](../code/calc/variants/ranked_pick_caps.py)</sup>
2. *Scale set by the mean shift.* Define $`Q = \lVert u\rVert^2/256\sigma_x^2g_1^2\mathsf{cap}_0`$, which has mean at most 1. It follows that a score has variance proxy $`1.179\,b_0^2Q`$. Here $`b_0^2 = 4g_1^2 \cdot 49\,\mathsf{cap}_0/\sigma_x^2`$ bounds the mean squared shift over challenges. For a single challenge, the bound $`B^2`$ has $`49\,\mathsf{cap}_0 + 2\sqrt{\mathsf{cap}_c\mathsf{cap}_1}`$ in the same position, which gives $`b_0 = 0.831B`$. This step relies on the key test placing a separate cap on $`\Gamma'_0`$. If a test caps only the bound on the shift, $`b_0`$ can reach $`B`$. At $`B = 0.0612`$ and $`J = 16`$, such a test requires $`M = 1.403`$ rather than 1.346.<sup>[computed](../code/calc/variants/ranked_pick_caps.py)</sup>
3. *The worst key.* $`Q`$ is a sum of 128 independent exponentials, one for each conjugate pair of roots $`\zeta`$, with weights $`\Gamma'(\zeta)/128\,\mathsf{cap}_0`$. The lemma below bounds its moments by those of one pair at $`1 + D/\mathsf{cap}_0 = 5.94`$ times the mean beside 127 equal pairs.<sup>[computed](../code/calc/variants/ranked_pick_caps.py)</sup>
4. *The mass above a cap.* If $`i`$ scores pass $`\tau_i`$, the lost mass is at most $`e^{\theta_k}`$ for any one of them. This weight moves the nonce by $`\pmb{\nu}_k`$, which raises each score by at most $`B^2`$. So rank $`i`$ loses at most

```math
\binom{J}{i}\,0.694^{-i}\min_\lambda e^{-i\lambda(\tau_i - B^2)}\,\mathbb{E}\exp\bigl(1.179\,i\lambda^2b_0^2Q/2\bigr) .
```

**Lemma** (the most peaked spectrum). Put $`D = \sqrt{254\,\mathsf{cap}_1}`$ and $`f(x) = -\ln(1 - sx)`$ for $`0 \lt s \lt 1/(\mathsf{cap}_0 + D)`$. Every key that passes the key test has $`\sum_\zeta f(\Gamma'(\zeta)) \le f(\mathsf{cap}_0 + D) + 127f(\mathsf{cap}_0 - D/127)`$.<sup>proof</sup>

*Proof.* The 128 numbers $`d_\zeta = \Gamma'(\zeta) - \Gamma'_0`$ sum to zero, and their squares sum to $`256\sum_{j=1}^{127}(\Gamma'_j)^2 \le 256\,\mathsf{cap}_1`$. So each is at most $`D`$, and since $`f`$ increases we may put $`\mathsf{cap}_0`$ for $`\Gamma'_0`$. Let $`p`$ be the quadratic that touches $`d \mapsto f(\mathsf{cap}_0 + d)`$ at $`-D/127`$ and meets it at $`D`$. Their difference is $`f'''(\xi)(d + D/127)^2(d - D)/6 \le 0`$ for $`d \le D`$, and $`p`$ is convex since $`f`$ is. Hence the sum is at most $`\sum p(d_\zeta)`$, which reads only the sum of the $`d_\zeta`$ and grows with the sum of their squares. At the cap it equals $`p(D) + 127p(-D/127)`$. $`\square`$

| scales; $`B`$ | $`J = 1`$ | 4 | 8 | 16 | 32 | 64 |
|-|-|-|-|-|-|-|
| $`(4, 16)`$, with a centred row; 0.0418 | 1.455 | 1.344 | 1.277 | 1.222 | 1.182 | 1.159 |
| $`(5, 20)`$, up to 40 signers; 0.0523 | 1.601 | 1.449 | 1.360 | 1.287 | 1.235 | 1.204 |
| $`(6, 24)`$, 41 to 128 signers; 0.0627 | 1.761 | 1.563 | 1.449 | 1.356 | 1.290 | 1.251 |

**Table 1.** The least $`M`$ at which these bounds, with the constant 1.179 taken to five places as 1.17859, give $`M\delta_0 \le 2^{-70}`$, about the loss of one test at its cap $`9B`$.<sup>[computed](../code/calc/variants/ranked_pick_caps.py)</sup>

These bounds concern the mean of $`\delta_0`$ over fresh challenges not controlled by any party. For every fixed set of challenges, the only bound we have is $`\delta_0 \le Z^{-1}\sum_i (J/i)\,\mathbb{E}(e^\theta - e^{\tau_i})_+`$, with $`\theta`$ a normal score of standard deviation $`B`$ and mean $`-B^2/2`$. At $`B = 0.0523`$ this evaluates to $`2^{-23.3}`$ for $`J = 8`$ and $`2^{-17.9}`$ for $`J = 16`$.<sup>[computed](../code/calc/variants/ranked_pick_caps.py)</sup> Several questions remain unresolved. One is the step from one attempt to many. The others concern the identity for Moulin's mixed nonce, for probabilities and scores on a grid, and for cells modulo $`P`$. No theorem covers a key that serves the pick.

## The Lean model

In Lean, the mass identity is proved for a nonce on a countable group with the sets $`\mathcal{V}(v_k)`$ held fixed, and uniformity of the openings is proved separately. The two results are not combined in any theorem. The theorem above is stated for a Gaussian nonce under ideal arithmetic. The lemma and the caps in Table 1 are not in Lean.

## Credit

The caps are derived from Chernoff's bound combined with a union bound over sets of challenges. Scores, cells and the key test are those of Moulin's signing layer, and [the page](../ideas/test-hidden/fewer-attempts.md#credit) credits the sources of the rule.

[Fewer attempts](../ideas/test-hidden/fewer-attempts.md) · [the signing layer](../specs/moulin-signing.md) · [Lean statement](../lean/Pick/Statement.lean) · [caps script](../code/calc/variants/ranked_pick_caps.py)
