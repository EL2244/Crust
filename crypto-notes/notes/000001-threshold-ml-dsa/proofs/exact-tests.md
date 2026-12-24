# Secret tests give the standard's distribution: the proof

A statistical bound is proved in this file for an ideal attempt that runs the tests of FIPS 204 in secret and whose public outputs are the high bits $`\mathbf{w}_1`$, the challenge, one verdict on each coefficient and, when it passes, the signature. Against a classical forger, for every fixed $`H`$ and $`\mathsf{ExpandA}`$, and in both the ordinary and the strong game, the attempt is as unforgeable as the stock signer. The loss is $`2^{-299}`$ for each attempt plus a term that depends on the matrix, is small on average over a random $`\mathsf{ExpandA}`$ and enters as a premise for a fixed one. Theorem 1 reduces the attempt's security to the stock game, and Corollary 3 does so for the stock game with the standard's public key. The attempt has no parties, so the model has neither corruption nor a key generation by parties. Lean checks the theorems in section 2. Section 8 details exactly what Lean covers, and section 9 spells out the obligations of an engine that computes the attempt.

[The page](../ideas/test-hidden/exact-tests.md) explains the idea, and [the specification](../specs/exact-circuit.md) writes out a circuit. [Yedoma](yedoma.md), [Nunatak](nunatak.md), [Nunatak on cores](nunatak-cores.md), [Majority Gyre with band opening](band-opening.md), [a stateless signer](stateless-dealing.md), [the key-only proof](key-only.md) and the lower bounds on [plain nonces](lower-bounds/plain-nonce.md) and [aggregates](lower-bounds/aggregate.md) all draw on the lemmas of this file. [A further file](gyre-programs.md) proves the theorem for attempts that stop, for quantum forgers and, in the case of the textbook circuit, for Gyre's engine.

In Quorus 2.0, [Bienstock, de Castro, Polychroniadou, Shah and Takahashi, 2026](https://eprint.iacr.org/2026/3044) state that rejected transcripts of ML-DSA can be simulated statistically, without added noise or any further assumption. Working with Lyubashevsky's signatures, [Devevey et al., 2023](https://eprint.iacr.org/2023/245) simulate a rejected attempt with a uniform commitment. Their simulation is statistical when the nonce carries more entropy than the whole commitment (section 2 and Theorem 1), and computational, under knapsack LWE for the nonce's distribution, when it carries less (Theorem 2). It bears on masked signers (their section 2.4), where [Barthe et al., 2018](https://eprint.iacr.org/2018/381) and later works assume that the commitment of a rejected attempt may be shown. Neither case opens the whole commitment here. The ML-DSA nonce has less entropy than the commitment and also fewer coefficients, 1,280 against 1,536, so for almost all matrices $`\mathbf{A}\mathbf{y}`$ gives $`\mathbf{y}`$ by linear algebra.

## 1. Model

We work with the ML-DSA-65 parameters: $`q = 8380417`$, $`\gamma_1 = 2^{19}`$, $`\gamma_2 = (q - 1)/32 = 261888`$, $`\beta = 196`$ and $`\omega = 55`$. The nonce $`\mathbf{y}`$ consists of 1,280 coefficients from $`Y = [-\gamma_1 + 1, \gamma_1]`$, and $`\mathbf{w} = \mathbf{A}\mathbf{y}`$ has 1,536 coefficients. Theorem 1 is true for any fixed functions $`H`$ and $`\mathsf{ExpandA}`$. Only the size of its middle term, in Theorem 2, takes a random matrix. $`\mathsf{SampleInBall}`$ reads at most 256 bytes of its hash stream, and if those run out, it outputs a lighter challenge.

**The stock signer** uses a uniform key and uniform nonces, and for each message it runs at most $`L \ge 1`$ iterations of FIPS 204's loop. In the *stock game* the forger is given $`\rho`$ and all of $`\mathbf{t} = \mathbf{A}\mathbf{s}_1 + \mathbf{s}_2`$ and asks for signatures. To win the ordinary game it must forge on a new message, and to win the strong game it must output a new pair of message and signature. This game supplies all of $`\mathbf{t}`$ to the forger, as the proofs of ML-DSA itself do, and [the ladder](../ideas/ground/assumptions.md) locates it. Those proofs consider a simpler signer: its nonces come from a symmetric range, it applies two tests and not four, and a single oracle maps onto challenges ([Kiltz, Lyubashevsky and Schaffner, 2018](https://eprint.iacr.org/2017/916), Figure 17; [Barbosa et al., 2023](https://eprint.iacr.org/2023/246), Figure 5, where the loop is unbounded). [Lemma 12 of the ladder](ladder-lemmas.md) handles the step from uniform keys and nonces to the ones that the standard derives, for $`L \le 13{,}107`$. That lemma is true for a random $`H`$, and for fixed functions it holds at the cost of pseudorandomness terms for SHAKE256, of $`2^{-128}`$ at $`2^{64}`$ signatures for a repeated $`\mathit{rnd}`$, of the chance that $`\mathsf{ExpandA}`$ exceeds its bound, and of a search for an input on which $`\mathsf{SampleInBall}`$ exceeds its own.<sup>[Lean](../lean/Fips204/Main.lean "derived, fixedForward")</sup>

**The ideal attempt** is given the key and a message representative $`\mu`$, and carries out one iteration:

1. Pick $`\mathbf{y}`$ uniformly from $`Y^{1280}`$, and compute $`\mathbf{w} = \mathbf{A}\mathbf{y}`$ and $`\mathbf{w}_1 = \mathsf{HighBits}(\mathbf{w})`$.
2. Let $`\tilde{c} = H(\mu \Vert \mathsf{w1Encode}(\mathbf{w}_1))`$ and $`c = \mathsf{SampleInBall}(\tilde{c})`$.
3. Put $`\mathbf{z} = \mathbf{y} + c\mathbf{s}_1`$ and $`\mathbf{r} = \mathbf{w} - c\mathbf{s}_2`$.
4. Give each coefficient of $`\mathbf{z}`$ the mark *pass* when its size is less than $`\gamma_1 - \beta`$, and the mark *fail* when it is not.
5. Mark a coefficient of $`\mathbf{r}`$ *fail* when the size of its low bits is at least $`\gamma_2 - \beta`$. Give every other coefficient its hint bit as its mark, as computed by $`\mathsf{MakeHint}(-c\mathbf{t}_0, \mathbf{r} + c\mathbf{t}_0)`$.
6. Output the *view*, which consists of $`\mathbf{w}_1`$, $`\tilde{c}`$ and all marks. When none of the marks is *fail* and at most $`\omega`$ hint bits equal 1, also output the signature $`(\tilde{c}, \mathbf{z}, \mathbf{h})`$.

A view lists the failed coefficients but is silent on the side of each failure. That side is correlated with the key: a coefficient of $`\mathbf{z}`$ fails at the upper end more often when the corresponding coefficient of $`c\mathbf{s}_1`$ is positive.

**The game with attempts.** The forger is given $`\rho`$ and either $`\mathbf{t}`$ or $`\mathbf{t}_1`$. It submits messages one after another, at most $`Q_s`$ of them altogether, and may repeat a message. For every submitted message, the game derives $`\mu`$ from the public key and the message in the way FIPS 204 does, and the forger sees everything that a fresh attempt on $`\mu`$ outputs. In the ordinary game, the forger wins by outputting a valid signature on a message it never submitted. In the strong game, it wins by outputting a valid pair that none of the attempts output. A signature on a message on which every attempt failed is therefore also a win.

## 2. Results

The bounds are written in terms of a quantity $`\varepsilon(\mathbf{A})`$ that depends only on the matrix and is defined in section 4. It measures how far $`\mathbf{A}\mathbf{y}`$ is from an independent uniform vector, as judged by a test that inspects only intervals.

**Theorem 1.** For all $`H`$, $`\mathsf{ExpandA}`$, $`L \ge 1`$ and forgers $`\mathcal{B}`$ that give at most $`Q_s`$ messages, the reduction $`\mathcal{R}`$ of section 6 satisfies, in the ordinary and in the strong game,

```math
\Pr[\mathcal{B} \text{ wins with attempts}] \le \Pr[\mathcal{R}^{\mathcal{B}} \text{ wins the stock game}] + \mathbb{E}_\rho \min\left(1, \frac{Q_s\,\varepsilon(\mathsf{ExpandA}(\rho))}{2}\right) + \frac{Q_s}{2^{299}}.
```

$`\mathcal{R}`$ runs $`\mathcal{B}`$ once, never programs $`H`$, and calls the stock signer at most once each time $`\mathcal{B}`$ submits a message.<sup>[Lean](../lean/LowerBounds/Exact/Main.lean#L21 "LowerBounds.Exact.unforgeable"), [calls](../lean/LowerBounds/Exact/Main.lean#L25 "LowerBounds.Exact.reduction_asks")</sup>

**Theorem 2.** The mean of $`\varepsilon(\mathbf{A})`$ over a uniform matrix is at most $`2^{-395}`$. So for a uniformly random $`\mathsf{ExpandA}`$ the middle term above has mean at most $`Q_s/2^{396}`$.<sup>[Lean](../lean/LowerBounds/Exact/Main.lean#L48 "LowerBounds.Exact.random_expand")</sup>

The total loss over $`Q_s = 2^{64}`$ attempts is about $`2^{-235}`$. For $`2^{64}`$ signatures, about five times as many attempts are needed, and the loss is under $`2^{-232}`$. When $`\mathsf{ExpandA}`$ is SHAKE128, the small mean is a premise about one specific statistic of SHAKE128's outputs. Modelling $`\mathsf{ExpandA}`$ as a random oracle, as ML-DSA's own proofs do, implies the premise. It cannot be checked on any given matrix, however, since $`\varepsilon`$ is a sum of $`q^{1536}`$ terms. Some such premise is needed for Lemma 7. With $`\mathbf{A} = 0`$, every attempt reveals $`\mathbf{w}_1 = 0`$, and the view lies at distance nearly 1 from its simulation.<sup>[Lean](../lean/LowerBounds/Exact/Main.lean#L59 "LowerBounds.Exact.zero_matrix_far")</sup>

**Corollary 3.** The same holds against a stock game whose public key is the standard's $`(\rho, \mathbf{t}_1)`$. A further reduction first asks for $`M`$ more signatures on random messages and solves for $`\mathbf{t}_0`$. It adds the share of keys whose signer gives up, or signs with a zero challenge, on more than half of all messages or whose matrix has $`2^{27} L \varepsilon \gt 1`$, a term under $`2^{-256}`$ at $`M = 2^{38}`$, and $`M/2^{512}`$.<sup>[Lean](../lean/LowerBounds/Exact/Main.lean#L35 "LowerBounds.Exact.standard_key")</sup>

For SHAKE256, the fraction of such keys is a second premise. When $`H`$ and the matrix are random and $`814 \le L \le 2^{64}`$, the step costs less than $`2^{-199}`$.<sup>[Lean](../lean/Common/LowBits/Main.lean#L38 "Common.LowBits.Main.total")</sup> The step works through $`2^{38}`$ signatures and solves six linear programs of $`2^{47}`$ inequalities in 256 unknowns. By the worst-case count in [the file on low bits](low-bits.md), taken at this size, an exact solver adds about $`2^{100}`$ bit operations to the forger's time;<sup>[computed](../code/calc/terms/exact_tests.py)</sup> with random oracles the streaming solver there adds about $`2^{58}`$.<sup>[estimated](../code/calc/security/ladder-t0-time.py)</sup> The corollary says nothing for $`L \le 3`$: a pass then succeeds with chance under $`0.1954`$ unless the matrix is counted already (Lemmas 7 and 10), and $`0.8046^3 \gt 1/2`$, so its first term is 1. Nor does it say anything for $`M`$ under about $`2^{37.5}`$, where its second term passes 1.<sup>[computed](../code/calc/terms/exact_tests.py)</sup> [The ladder](../ideas/ground/assumptions.md) explains it, and it has [its own statement](../lean/Common/LowBits/Statement.lean).

## 3. One coefficient

The proof turns on one fact: the key shifts the sets that the tests examine without altering their sizes. At most 49 coefficients of a challenge are nonzero, and each of those is $`\pm 1`$. This caps the size of each coefficient $`e`$ of $`c\mathbf{s}_1`$ or $`c\mathbf{s}_2`$ at $`\beta = 196`$. It also caps the size of each coefficient $`e'`$ of $`c\mathbf{t}_0`$ at $`49 \cdot 2^{12} = 200704`$. The *cell* $`\mathcal{C}_\alpha`$ is the set of residues with high bits $`\alpha`$. Cell 0, with 523,777 values, is $`[-\gamma_2, \gamma_2]`$. For $`\alpha \gt 0`$, cell $`\alpha`$ is $`2\gamma_2 \alpha + (-\gamma_2, \gamma_2]`$, with 523,776.

**Lemma 4.** Fix $`e`$, $`e'`$ and a cell $`\mathcal{C}_\alpha`$.<sup>proof; [Lean](../lean/Common/Regularity/Proof/Cells.lean) for the passing intervals and (c)</sup>

- (a) The values $`y \in Y`$ for which $`y + e`$ passes make up one interval of 1,048,183 values. The 393 others make up at most two intervals.
- (b) The values $`w \in \mathcal{C}_\alpha`$ for which $`w - e`$ passes make up one interval of 523,383 values, on which $`\mathsf{HighBits}(w - e) = \alpha`$. The 393 others (394 in cell 0) make up at most two intervals.
- (c) The hint splits the passing interval of (b) into two intervals, with sizes that depend on nothing but $`\alpha`$ and $`e'`$.
- (d) The test that FIPS 204 applies to $`c\mathbf{t}_0`$ never fails.<sup>[Lean](../lean/LowerBounds/Exact/Proof/Attempt.lean#L16 "LowerBounds.Exact.ct0_passes")</sup>

*Proof.* (a) The passing values are $`[-524091 - e, 524091 - e]`$, which lies inside $`Y`$ since $`\lvert e \rvert \le 196`$. (b) If $`w - e`$ has low bits $`r_0`$ of size under $`\gamma_2 - \beta`$, then adding $`e`$ stays inside the same cell, so $`w \in \mathcal{C}_\alpha`$ forces $`w - e = 2\gamma_2 \alpha + r_0`$. Conversely each such value passes and has $`w \in \mathcal{C}_\alpha`$. So the passing values are $`2\gamma_2 \alpha + e + [-261691, 261691]`$. (c) The hint is 1 exactly when $`2\gamma_2 \alpha + r_0 + e'`$ leaves $`\mathcal{C}_\alpha`$. This condition reads $`r_0`$, $`\alpha`$ and $`e'`$ and not $`e`$, and it holds at one end of the range of $`r_0`$: at the top if $`e' \gt 0`$ and at the bottom otherwise. (d) $`200704 \lt \gamma_2`$. $`\square`$

**Lemma 5 (a passing attempt is a stock pass).** For every $`H`$, key and $`\mu`$, the signature or refusal of an attempt is that of one pass of FIPS 204's loop on the same $`\mathbf{y}`$.<sup>[Lean](../lean/LowerBounds/Exact/Main.lean#L14 "LowerBounds.Exact.stock_attempt")</sup>

*Proof.* Taken coefficient by coefficient, the marks are the loop's two norm tests. The hint bits of passing coefficients are the loop's hint, and the count agrees. According to Lemma 4(d), the loop's only other test never fails. $`\square`$

Accepted signatures are therefore distributed exactly as the stock signer's are, and an accepted view is a function of its signature. By Lemma 4(b), the high bits of $`\mathbf{A}\mathbf{z} - c\mathbf{t} = \mathbf{w} - c\mathbf{s}_2`$ are $`\mathbf{w}_1`$, and the marks are *pass* and the bits of $`\mathbf{h}`$.

## 4. One view

The *simulated view* draws $`\mathbf{z}`$ uniformly from $`Y^{1280}`$ and $`\mathbf{u}`$ uniformly from $`\mathbb{Z}_q^{1536}`$. It computes $`\mathbf{w}_1 = \mathsf{HighBits}(\mathbf{u})`$, hashes as in step 2, and marks $`\mathbf{z}`$ and $`\mathbf{u}`$ in the way that steps 4 and 5 mark $`\mathbf{z}`$ and $`\mathbf{r}`$. It depends on $`H`$, $`\mu`$ and $`\mathbf{t}_0`$, but not on $`\mathbf{s}_1`$ or $`\mathbf{s}_2`$. We compare it with the real view in two steps, via a middle draw in which $`\mathbf{y}`$ is real and $`\mathbf{w}`$ is uniform and independent of $`\mathbf{y}`$.

For a set $`P \subseteq \mathbb{Z}_q`$ let $`\hat{P}(x) = \sum_{u \in P} \exp(2\pi i xu/q)`$. The marks partition $`Y`$ and each cell into *pieces*, where a piece is the set of all values with a given mark. Two functions $`\psi_y, \psi_w : \mathbb{Z}_q \to [0, 1]`$ that take the value 1 at 0 are *envelopes* if the following holds for all $`e`$, $`e'`$, $`\alpha`$ and $`x`$. The sum of the moduli $`\lvert \hat{P}(x) \rvert`$ over the pieces $`P`$ of $`Y`$ is at most $`\lvert Y \rvert \psi_y(x)`$, and the same sum over the pieces of $`\mathcal{C}_\alpha`$ is at most $`\lvert \mathcal{C}_\alpha \rvert \psi_w(x)`$. Denote by $`\mathbf{A}^\top`$ the transpose of the map $`\mathbf{y} \mapsto \mathbf{A}\mathbf{y}`$ on coefficients, and define

```math
\varepsilon(\mathbf{A}) = \sum_{\mathbf{v} \in \mathbb{Z}_q^{1536} \setminus \{0\}} \ \prod_{k} \psi_w(v_k) \prod_{i} \psi_y\big((\mathbf{A}^\top \mathbf{v})_i\big).
```

[Lyubashevsky, Peikert and Regev, 2013](https://eprint.iacr.org/2013/293) use the same method for Gaussians when proving their Theorem 7.4: a sum over dual vectors, grouped by ideal and averaged over a uniform $`\mathbf{A}`$. The present proof applies it to intervals.

**Lemma 6 (Fourier).** Let the pieces depend on $`\mathbf{w}_1`$ in any way. The joint distribution of $`\mathbf{w}_1`$ and of the pieces that hold each $`y_i`$ and $`w_k`$ lies within $`\varepsilon(\mathbf{A})/2`$ of the same distribution with an independent uniform $`\mathbf{w}`$.<sup>[Lean](../lean/Common/Regularity/Statement.lean#L39 "Common.Regularity.Pieces")</sup>

*Proof.* Fix a value $`\pmb{\alpha}`$ of $`\mathbf{w}_1`$, and one piece $`P_i`$ or $`W_k`$ for each coefficient. Expand the indicator of each $`W_k`$ in characters and average over $`\mathbf{y}`$. Since $`\langle \mathbf{v}, \mathbf{A}\mathbf{y} \rangle = \langle \mathbf{A}^\top\mathbf{v}, \mathbf{y} \rangle`$ and the coefficients of $`\mathbf{y}`$ are independent,

```math
\Pr[\mathbf{y} \in \textstyle\prod P_i,\ \mathbf{A}\mathbf{y} \in \prod W_k] = \sum_{\mathbf{v}} \ \prod_k \frac{\overline{\hat{W}_k(v_k)}}{q} \prod_i \frac{\hat{P}_i\big((\mathbf{A}^\top\mathbf{v})_i\big)}{\lvert Y \rvert}.
```

The term $`\mathbf{v} = 0`$ equals this probability under an independent uniform $`\mathbf{w}`$. We bound each remaining term by its modulus and sum over all choices of pieces. This sum factors over the coefficients, and by the definition of envelopes it is at most $`\prod_k (\lvert \mathcal{C}_{\alpha_k} \rvert / q) \cdot \varepsilon(\mathbf{A})`$. Summed over $`\pmb{\alpha}`$, the products of cell shares equal 1. The statistical distance is half the sum of the gaps. $`\square`$

By the triangle inequality, the envelopes bound all of $`Y`$ and whole cells as well. Redoing the same computation with only these pieces shows that each value of $`\mathbf{w}_1`$ has probability within a factor $`1 \pm \varepsilon(\mathbf{A})`$ of its share. That share is at most $`(523777/q)^{1536} \lt 2^{-6143}`$.<sup>[Lean](../lean/LowerBounds/Exact/Main.lean#L18 "LowerBounds.Exact.cell_mass")</sup>

**Envelopes exist and do not depend on the key.** For an interval of $`\ell`$ values, $`\lvert \hat{P}(x) \rvert = \lvert \sin(\pi \ell x/q) / \sin(\pi x/q) \rvert`$ at every position of the interval. Shifting the interval rotates the sum by a phase and leaves its modulus unchanged. By Lemma 4, the passing piece of $`Y`$ is one long interval and the passing pieces of a cell are two intervals. Each failing piece is a union of two short ones. Let $`\nu`$ denote the size of the centred frequency $`x`$. The modulus for an interval is bounded by its length and also by $`1/\sin(\pi \nu/q) \le q/2\nu`$. From these bounds and the curvature of the sine near zero we obtain the envelopes in the table below. They are checked in Lean, and in all that follows $`\varepsilon`$ is computed with them.<sup>[Lean](../lean/Common/Regularity/Statement.lean#L61 "Common.Regularity.EnvF")</sup>

| | small $`\nu`$ | middle $`\nu`$ | large $`\nu`$ |
|-|-|-|-|
| $`\psi_y`$ | $`1 - \nu^2/42`$, up to 2 | $`17/20`$, up to 14 | $`12/\nu`$ |
| $`\psi_w`$ | $`1 - 3\nu^2/2000`$, up to 10 | $`10.19/\nu + 0.00076`$, up to 16,384 | $`33/\nu`$ |

For large $`\nu`$, the bound is $`3q/(2\nu \cdot 2^{20}) \lt 12/\nu`$ for three intervals and $`4q/(2\nu \cdot 523776) \lt 33/\nu`$ for four. In the middle range of $`\psi_w`$, the moduli of the two short intervals are bounded by their length, and $`394/523776 \lt 0.00076`$.

**Lemma 7 (one view).** For every $`H`$, $`\mathbf{A}`$, $`\mu`$ and key with coefficients in $`[-4, 4]`$, the view of an attempt, accepted or rejected, lies within $`\varepsilon(\mathbf{A})/2`$ of the simulated view.<sup>[Lean](../lean/LowerBounds/Exact/Main.lean#L15 "LowerBounds.Exact.one_attempt")</sup>

*Proof.* For fixed $`H`$ and $`\mu`$, the challenge is a function of $`\mathbf{w}_1`$, so the pieces are too, and Lemma 6 moves to the middle draw at a cost of $`\varepsilon(\mathbf{A})/2`$. There the coefficients are independent, and the chance of a view is a product of sizes of pieces. By Lemma 4 these sizes are the same for the true shifts and for $`e = 0`$. With $`e = 0`$ the middle draw is the simulated view. $`\square`$

Lemma 7 is valid for any map from $`\mathbf{w}_1`$ to $`c`$. It places no randomness requirement on $`H`$, and the message may be one that the forger chose after a search.

## 5. The mean over a uniform matrix

We prove Theorem 2 by grouping the frequencies $`\mathbf{v}`$ by their support in the NTT domain. A *slot* is one of the 256 roots $`\zeta`$ of $`X^{256} + 1`$ modulo $`q`$. For a set $`J`$ of $`s`$ slots, the ring elements that vanish at all other slots form an ideal $`I_J`$, which has $`q^s`$ elements. For an envelope $`\psi`$, the sums $`\Sigma(J) = \sum_{x \in I_J} \prod_n \psi(x_n)`$ and $`\Lambda(m) = \sum_{x \in \mathbb{Z}_q} \psi(x)^m`$ are written with the index $`y`$ or $`w`$ of the envelope.

**Step 1: images are uniform on the ideal.** Regard $`\mathbf{v}`$ as six ring elements, and let $`J`$ be the set of slots at which at least one of them is nonzero. Since the transpose of multiplication by $`A(X)`$ is multiplication by $`A(X^{-1})`$, element $`j`$ of $`\mathbf{A}^\top\mathbf{v}`$ has the value $`\sum_k A_{kj}(\zeta^{-1}) v_k(\zeta)`$ at slot $`\zeta`$. For a uniform $`\mathbf{A}`$ the five elements are independent and uniform on $`I_J`$. The nonzero $`\mathbf{v}`$ inside $`I_J^6`$ have combined weight $`\Sigma_w(J)^6 - 1`$, so

```math
\mathbb{E}_{\mathbf{A}}\, \varepsilon(\mathbf{A}) \le \sum_{J \ne \emptyset} \left(\frac{\Sigma_y(J)}{q^{\lvert J \rvert}}\right)^{5} \left(\Sigma_w(J)^6 - 1\right).
```

**Step 2: many slots.** An element of $`I_J`$ is determined by any run of $`s`$ consecutive coefficients, since these are a Vandermonde image of its $`s`$ slot values. Group the coefficients into $`m = \lfloor 256/s \rfloor`$ blocks of $`s`$, bound the factors of the remaining coefficients by 1 using $`\psi \le 1`$, and apply Hölder's inequality over the blocks: $`\Sigma(J) \le \Lambda(m)^s`$. (Using all 256 cyclic runs of $`s`$ coefficients gives a smaller bound, much smaller when $`256/s`$ is far from an integer. Because each coefficient belongs to $`s`$ of the runs, a run that wraps around agrees with a run of $`X^k x`$ up to signs, and $`\psi`$ is even, Hölder's inequality over the runs gives $`\Lambda(256/s)^s`$.<sup>proof</sup>) For $`s \ge 5`$, the block bound summed over all sets of $`s`$ slots is at most $`2^{-408}`$. For $`s \le 4`$ the factor $`q^{-5s}`$ is too weak by itself, and $`\Sigma_w(J) - 1`$ must be tiny. It is tiny, because a nonzero element supported on few slots has many large coefficients, at which $`\psi_w`$ is small.

**Step 3: one slot.** In $`I_{\lbrace \zeta \rbrace}`$, coefficient $`n + 128`$ is a square root of $`-1`$ times coefficient $`n`$. It follows that the squares of the centred values of such a pair sum to a positive multiple of $`q`$, and one of the two has size at least $`\sqrt{q/2} \gt 2046`$. At these sizes $`\psi_w \le 0.006`$, from which $`\Sigma_w - 1 \le q \cdot 0.006^{128}`$.

**Step 4: two to four slots.** For $`s = 2, 3, 4`$ let $`d = 4, 8, 8`$, and write $`x = \sum_{i \lt 256/d} X^i x^{(i)}(X^{256/d})`$ with blocks $`x^{(i)}`$ in $`\mathbb{Z}_q[U]/(U^d + 1)`$. The slots form $`d`$ groups, one over each root of $`U^d + 1`$. If a group is disjoint from $`J`$, every block vanishes at its root, again by a Vandermonde matrix. Thus a block vanishes at $`d - s`$ or more of these roots. Lift a nonzero block to the ring of integers of the $`2d`$-th cyclotomic field; it lies in $`d - s`$ primes over $`q`$, so $`q^{d - s}`$ divides its norm. Since its squared length is the mean square of its $`d`$ embeddings, one coefficient has size at least $`q^{1 - s/d}/\sqrt{d}`$, that is at least 1,448, 7,508 and 1,024. Of any $`s`$ cyclically consecutive blocks, at least one is nonzero, or $`x`$ would have $`s`$ consecutive zero coefficients. That makes at least $`n_0 = \lceil 256/ds \rceil = 32, 11, 8`$ coefficients that large.

Raise $`\psi_w`$ to a constant $`\kappa`$ at all sizes of at least $`\nu_0`$, a range on which $`\psi_w \le \chi\kappa`$. Each nonzero $`x`$ weighs at most $`\chi^{n_0}`$ times as much under $`\psi_w`$ as under the raised envelope, to which step 2 applies, and the raising adds at most $`q\kappa^m`$ to $`\Lambda_w(m)`$. Combining the two, $`\Sigma_w(J) - 1 \le \chi^{n_0} (\Lambda_w(m) + q\kappa^m)^s`$. The table takes [the constants of the Lean proof](../lean/Common/Regularity/Proof/FineMean.lean#L64 "Common.Regularity.Fine.level_le"), whose sizes $`\nu_0`$ are somewhat smaller than those above.

| slots $`s`$ | $`\nu_0`$, $`n_0`$ | $`\kappa`$, $`\chi`$ | bound for one set $`J`$ | for all sets |
|-|-|-|-|-|
| 1 | 2,047, 128 | step 3 | $`2^{-900}`$ | $`2^{-892}`$ |
| 2 | 1,308, 32 | 7/8, 0.0098 | $`2^{-430}`$ | $`2^{-414}`$ |
| 3 | 5,641, 11 | 4/5, 0.00321 | $`2^{-420}`$ | $`2^{-398}`$ |
| 4 | 770, 8 | 3/4, 0.0187 | $`2^{-470}`$ | $`2^{-438}`$ |
| 5 to 256 | | | | $`2^{-408}`$ each |

The sum of the last column is smaller than $`2^{-395}`$.<sup>[Lean](../lean/Common/Regularity/Statement.lean#L64 "Common.Regularity.MeanFine")</sup> $`\square`$

A union bound over seeds follows: if $`\mathsf{ExpandA}`$ is a uniform function, the largest $`\varepsilon`$ over all $`2^{256}`$ seeds has mean at most $`2^{-139}`$.<sup>[Lean](../lean/LowerBounds/Exact/Main.lean#L55 "LowerBounds.Exact.every_seed")</sup>

## 6. The reduction, for one message

The reduction has no way to simulate an accepted attempt, and no need to, because it receives one from the stock signer. Its job is then to match the rate at which signatures appear. Let $`p`$ be the probability, dependent on the key, that a real attempt on $`\mu`$ passes. Let $`a`$ be the probability that a simulated view passes. By Lemma 7, $`\lvert p - a \rvert \le \varepsilon/2`$. A signer with $`L`$ passes answers with probability $`1 - (1 - p)^L`$. If the reduction consulted it each time a simulated view passed, signatures would come too rarely on a message on which the signer is slow. Instead, the reduction consults the signer with probability $`1/G(1 - a)`$, where $`G(x) = \sum_{i \lt L} x^i`$.

**Answering a message.** $`\mathcal{R}`$ first computes $`\mu`$ from the public key, then:

1. It runs at most 300 rounds of Lemma 9 to draw $`i \in [0, L)`$ with chance proportional to $`(1 - a)^i`$.
2. If $`i = 0`$, it asks the stock signer. On an answer $`(\tilde{c}, \mathbf{z}, \mathbf{h})`$ it shows that signature and its view, with $`\mathbf{w}_1 = \mathsf{HighBits}(\mathbf{A}\mathbf{z} - c\mathbf{t})`$.
3. Otherwise, or if no answer comes, it shows the first failing view among 128 simulated ones (a fixed view if none fails).

**Lemma 8 (the shown rate lies between).** Without the caps, $`\mathcal{R}`$ shows a signature with chance $`p' = p \cdot G(1 - p)/G(1 - a)`$,<sup>proof</sup> and $`p'`$ lies between $`p`$ and $`a`$.<sup>[Lean](../lean/LowerBounds/Exact/Proof/Tuned.lean#L237 "LowerBounds.Exact.between")</sup>

*Proof.* $`\mathcal{R}`$ consults the signer with chance $`1/G(1 - a)`$, and the signer answers with chance $`\phi(p) = 1 - (1 - p)^L = p \cdot G(1 - p)`$. Suppose $`p \le a`$. In that case $`G(1 - p) \ge G(1 - a)`$, which implies $`p' \ge p`$, and $`\phi(p) \le \phi(a) = a \cdot G(1 - a)`$ implies $`p' \le a`$. For $`p \ge a`$ the argument is the same with both inequalities reversed. $`\square`$

**Lemma 9 (the draw).** $`\mathcal{R}`$ can draw $`i`$ without knowing $`a`$, in rounds that each end with chance at least one half.<sup>proof</sup> Lean proves it for the event $`i = 0`$, which is all that $`\mathcal{R}`$ reads.<sup>[Lean](../lean/LowerBounds/Exact/Proof/Tuned.lean#L141 "LowerBounds.Exact.draw_law")</sup>

*Proof.* Each round starts with the toss of a fair coin. If the coin lands heads, the round simulates up to $`L`$ views and, at the first one that passes, returns the number of failures that preceded it. If it lands tails, the round picks $`i`$ uniformly in $`[0, L)`$ and returns it if $`i`$ simulated views all fail. Over both cases, a round returns $`i`$ with chance $`(a + 1/L)(1 - a)^i/2`$, which is proportional to $`(1 - a)^i`$. The round completes the draw with chance $`(aG + G/L)/2`$, where $`G = G(1 - a)`$. This is at least $`1/2`$, since $`aG = 1 - (1 - a)^L`$ and $`G \ge L(1 - a)^L`$. Heads does the work when $`a`$ is large, and tails when $`a`$ is small. $`\square`$

**Lemma 10 (one message).** For every $`H`$, $`\mathbf{A}`$, key with coefficients in $`[-4, 4]`$ and message, what $`\mathcal{R}`$ shows lies within $`\varepsilon(\mathbf{A})/2 + 2^{-299}`$ of what an attempt shows.<sup>proof</sup> Lean proves the direction that Theorem 1 uses.<sup>[Lean](../lean/LowerBounds/Exact/Proof/Step.lean#L158 "LowerBounds.Exact.step_le")</sup>

*Proof.* From Lemma 5, an accepted attempt and an answer from the signer are both a pass of the loop given that it signs, and in each case the view follows from the signature. As a consequence, on signatures the two sides differ only in the rates $`p`$ and $`p'`$. For failing views $`x`$, denote the real chance by $`U(x)`$ and the simulated one by $`U'(x)`$; their totals are $`1 - p`$ and $`1 - a`$. After all passing views are merged into one symbol, Lemma 7 implies $`\lvert p - a \rvert + \sum_x \lvert U(x) - U'(x) \rvert \le \varepsilon`$. Ignoring the caps, $`\mathcal{R}`$ outputs $`x`$ with chance $`U'(x)(1 - p')/(1 - a)`$; summed over $`x`$, this differs from $`U'`$ by $`\lvert p' - a \rvert`$. Twice the distance is therefore at most

```math
\lvert p - p' \rvert + \lvert p' - a \rvert + \sum_x \lvert U(x) - U'(x) \rvert = \lvert p - a \rvert + \sum_x \lvert U(x) - U'(x) \rvert \le \varepsilon,
```

where the equality follows from Lemma 8. The draw fails to finish within 300 rounds with chance at most $`2^{-300}`$. Each simulated view passes both norm tests with chance $`(1048183/2^{20})^{1280} (16 \cdot 523383/q)^{1536} \lt 0.1954`$, which puts the chance that all 128 views pass under $`2^{-301}`$. Together the two caps add less than $`2^{-299}`$ to the distance. $`\square`$

For $`a`$ near 0.195, each message costs the reduction about 11 simulated views, and never more than $`300L + 128`$. A view involves two calls to $`H`$. The reduction also asks the signer on only about a fifth of the messages. On each message it asks with chance at most $`1/G(1 - a)`$, on fresh coins, and this rises with $`a`$. Since $`a \lt 0.1954`$, it is under $`0.1955`$ for $`L \ge 35`$. So $`\mathcal{R}`$ may give up after $`Q_s/5`$ requests, which adds at most $`e^{-Q_s/25000}`$ by Hoeffding's bound for adaptive choices.<sup>proof</sup> For $`5 \cdot 2^{64}`$ attempts the stock game is then taken at $`2^{64}`$ requests, and the term for a repeated $`\mathit{rnd}`$ stays at $`2^{-128}`$, where one request for each attempt would put it at $`2^{-123.4}`$.<sup>[computed](../code/calc/terms/exact_tests.py)</sup>

## 7. From one message to the game

*Proof of Theorem 1.* Fix $`\rho`$ and the key; every key of the stock distribution has coefficients in $`[-4, 4]`$. Game $`j`$ answers the forger's first $`j`$ messages by $`\mathcal{R}`$ with the stock signer, and the rest by attempts. Given the key, each answer uses fresh coins, so neighbouring games differ in one answer, by at most $`\varepsilon/2 + 2^{-299}`$ (Lemma 10).

It remains to transfer a win. Maintain two logs: one lists the given messages together with what was shown to the forger, and the other is the stock signer's log. $`\mathcal{R}`$ queries the signer only on messages that were given, and it passes every signature that it receives on to the forger. It follows that each message in the signer's log was given, and that each signature in it was shown. A valid forgery on a message never given is then new to the signer, and a valid pair that was never shown is equally new to it. Verification in the two games uses the same $`(\rho, \mathbf{t}_1)`$, which makes the forgery a win in the stock game, in the ordinary and in the strong form.

For each $`\rho`$ and key, the gap is bounded both by $`Q_s\varepsilon/2 + Q_s/2^{299}`$ and by 1. The theorem follows from taking the smaller of the two bounds and then its mean over $`\rho`$. $`\square`$

## 8. What Lean covers

The [statement](../lean/LowerBounds/Exact/Statement.lean) encodes the attempt, the simulated view, both games and the reduction as programs over the shared model of ML-DSA-65. [The main file](../lean/LowerBounds/Exact/Main.lean) proves the theorems below. The Lean names are `fine` for $`\varepsilon`$ and `N` for $`Q_s`$, and there the signer makes `L + 1` passes.

| Theorem | What it says | Here |
|-|-|-|
| `stock_attempt` | the attempt's signature or refusal is the stock pass, as an equality of programs | Lemma 5 |
| `one_attempt` | one view is within $`\varepsilon/2`$ of its simulation | Lemma 7 |
| `cell_mass` | each $`\mathbf{w}_1`$ has its cells' share, within $`1 \pm \varepsilon`$ | section 4 |
| `mean_small`, `uniform_loss`, `random_expand` | the mean of $`\varepsilon`$, and of the loss term for a uniform matrix and a random $`\mathsf{ExpandA}`$ | Theorem 2 |
| `every_seed` | the worst seed of a random $`\mathsf{ExpandA}`$ | section 5 |
| `unforgeable` | both games, for every fixed $`H`$ and $`\mathsf{ExpandA}`$ | Theorem 1 |
| `reduction_asks` | at most one call of the signer for each message | Theorem 1 |
| `reduction_hashes` | at most $`600L + 858`$ calls of $`H`$ for each message, for a signer of $`L + 1`$ passes | section 6 |
| `standard_key` | the same against a public key that holds only $`\mathbf{t}_1`$ | Corollary 3 |
| `regular_exists`, `zero_matrix_far` | a matrix meets the bound, and the zero matrix is far from its simulation | section 2 |
| `side_leaks` | under a constant hash, the chance that a coefficient fails on the high side moves with the key by $`2^{-20}`$ | section 1 |
| `won_and_lost` | under a constant hash the game is won with no message given, and the ordinary game is lost once it was given | a witness for the game of section 1 |

The forgers in the Lean model are classical and the attempt is atomic, mapping one message to one view and one signature. The shared model, for both signer and verifier, samples the challenge $`c`$ from 256 bytes of the hash stream and, if those bytes run out, ends with a lighter challenge, as stated at the top of this file; FIPS 204 itself imposes no such cap ([bounds in Lean](../lean/BOUNDS.md#s3)). Lean does not formalize the following:

- an engine that computes the attempt;
- key generation by the parties;
- the connection between Theorem 1 and the step to derived keys and nonces;
- running times;
- section 9.

## 9. Toward an engine

The attempt is an ideal step in which no party receives messages. The [table of inputs](../specs/definitions.md#descriptions-inputs-and-parameter-sets) is therefore a matter for the engine, not for this file.

**What an engine owes.**<sup>sketch</sup> An MPC inherits Theorem 1, plus its own error, if it realizes the attempt: a simulator that holds the view, the signature and the public values draws all openings and the corrupt parties' shares, and the key and each nonce have the stock distributions whatever those parties do. On Gyre's engine the textbook circuit inherits Theorem 1 for attempts in steps, once for each key generation and beside the engine's terms, and [a table](gyre-programs.md#5-which-rule-meets-which-duty) sets each duty against its rule.<sup>[proof](gyre-programs.md#4-secret-tests-on-the-engine)</sup> In outline, realizing the attempt asks for the following.

- The message is fixed before $`\mathbf{w}_1`$ opens, since $`\mathcal{R}`$ needs $`\mu`$ to form $`\mathbf{w}_1`$. A nonce may be made ahead, as long as nothing opens whose distribution depends on it. A first round that opens $`\mathbf{w}_1`$ early, as FROST opens its commitments, is outside the theorem.
- Every other opening is independent of $`\mathbf{y}`$ and the key, given the view and earlier openings. It may be uniform, be fixed by them, or be a flag that keeps or drops a mask. A restart may depend only on coins that are independent of $`\mathbf{y}`$ and the key.
- All honest parties hold the same $`\mu`$, $`\mathbf{w}_1`$ and earlier openings before each opening that reads them, also ahead of the message, and each nonce serves one attempt. Two challenges under one mask would reveal the key.
- All values made ahead are checked against lying parties before $`\mathbf{w}_1`$ or any value that reads the key opens, since a false mask reveals what it covers. Later values are checked before the next opening, and a party releases its share of $`\mathbf{z}`$ only on its own verdict from checked marks.
- A rejected attempt opens nothing beyond its view, and each mask serves one opening.
- An approval names the message and the sharing with its holders, and a host holds one sharing for each name, since anyone can hand a party a false record under a known key.
- The seed $`\rho`$ is uniform and chosen by nobody. A choice among $`m`$ seeds multiplies the bound by $`m`$.

**Attempts that stop.**<sup>[proof](gyre-programs.md#3-the-textbook-circuit-is-good)</sup> Let the forger see $`\mathbf{w}_1`$, the marks and $`\mathbf{z}`$ in three steps and stop after any of them. $`\mathcal{R}`$ forms the whole answer at the message and shows it step by step, so the ordinary bound stands. In the strong game a stopped attempt's signature is in the signer's log though it was never shown, and the forger would have to guess it. What it has seen is at most 6,144 bits of $`\mathbf{w}_1`$ (four for each of its 1,536 coefficients) and 1,536 hint bits, while $`\mathbf{y}`$ is uniform on 1,280 coefficients of 20 bits each, 25,600 bits, and $`\mathbf{z}`$ fixes $`\mathbf{y}`$. So a guess succeeds with chance at most $`2^{6144 + 1536 - 25600}`$, and all stops add at most $`Q_s \cdot 2^{6144 + 1536 - 25600} = Q_s/2^{17920}`$. Stops do bias the signatures that come out: a choice among $`m`$ attempts on one message raises at most $`m`$ times the chance that a signature from a given set is released, as $`m`$ requests to a stock signer do. That bounds no distribution given release.

**Quantum attackers.**<sup>[proof](gyre-programs.md#3-the-textbook-circuit-is-good)</sup> Theorem 1 holds for each fixed $`H`$ and $`\mathsf{ExpandA}`$, each step of its hybrid is a statistical distance between classical answers, and $`\mathcal{R}`$ never rewinds. Lean's forger calls no oracle, so the theorem holds for any strategy that gives its messages classically. It therefore carries over to a forger that evaluates $`H`$ in superposition, with the stock game read for such forgers.

**Not claimed.** The bound adds nothing to what is known about the stock game itself. It does not cover the deterministic signer, which repeats its answer. Nor does it cover a count of hints formed after $`\mathbf{z}`$ opens, which leaks responses that no stock signer gives; [the wide signer](exact-rounds-steps.md#1-the-wide-signer) reduces that form to key-only forgery, with the hash programmed. Adaptive corruption does not arise in the attempt, which has no parties, and [Theorem B](gyre-programs.md#4-secret-tests-on-the-engine) handles it on Gyre's engine. The bound also excludes an externally supplied $`\mu`$. Here the statements and Lean theorems take ML-DSA-65 as their parameter set, and [the file on Yedoma at the other sets](other-sets-yedoma.md#4-ml-dsa-44) proves Lemmas 4 to 10 for ML-DSA-87 and ML-DSA-44 on paper. At ML-DSA-87 the constants are all that change, since $`60 \cdot 2^{12} \lt \gamma_2`$. At ML-DSA-44, since $`39 \cdot 2^{12} \gt \gamma_2`$, the test on $`c\mathbf{t}_0`$ can fail, and the attempt performs that test in public. [Note 000007](../../000007-verified-ml-dsa/README.md#simulating-rejected-attempts) proves in Lean a similar Fourier bound for all three parameter sets, covering seeds, chosen $`\mathit{rnd}`$ and many keys. Its view marks the failing positions but omits our hint bits, and its reduction programs $`H`$ and arrives at the lattice problems, whereas ours leaves $`H`$ untouched and arrives at the stock signer.

## Credit

The simulation of rejected transcripts has its starting point in Quorus 2.0 by Bienstock, de Castro, Polychroniadou, Shah and Takahashi and in Devevey et al. [Coron et al., 2024](https://eprint.iacr.org/2024/1149) list proofs for $`\mathbf{w}_1`$ and for the failing positions as open problems, with masked implementations in mind. Section 5 brings the averaging over a uniform matrix of [Lyubashevsky, Peikert and Regev, 2013](https://eprint.iacr.org/2013/293) from Gaussians to intervals. The forger in the stock game receives all of $`\mathbf{t}`$, as in the proofs for ML-DSA itself by [Kiltz, Lyubashevsky and Schaffner, 2018](https://eprint.iacr.org/2017/916) and [Barbosa et al., 2023](https://eprint.iacr.org/2023/246). [Note 000007](../../000007-verified-ml-dsa/README.md#simulating-rejected-attempts) compares its simulation with this one.
