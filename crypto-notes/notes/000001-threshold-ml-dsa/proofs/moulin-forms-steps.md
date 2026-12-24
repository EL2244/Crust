# Majority and packed Moulin: errors that pass the audit

Majority Moulin and packed Moulin both use two results that this file proves: Lemma 1, the bound in section 2 on the audit of the rounding, which is independent of the rest of the file, and the bound for one attempt in section 4. Lemma 1 states that an audit drawing a pair with a large rounding error passes with chance at most $`2^{-40}`$, and that an honest run whose rounded values are uniform and independent fails it with a smaller chance. Some cheaters may make their rounding errors small enough to get through the audit. Section 4 bounds the chance that an attempt signs alongside them. Everywhere in the file, corruption is static and queries are classical. Section 3 of [the adaptive proof](adaptive-moulin-majority.md#3-proof-of-theorems-1-and-2) and [the bound on an honest attempt](moulin-majority-progress.md) should be read before this file.

The abbreviations are MM for [the specification of majority Moulin](../specs/moulin-majority.md), PR for [its bound on an honest attempt](moulin-majority-progress.md), AP for the adaptive proof in the case where every corruption happens at the start, and SL for [the signing layer's proof](moulin-signing.md). [One script](../code/calc/moulin/majority-forms.py) computes the figures, unless their mark names another.

## 1. Setting

Over ideal pairwise keys, take a batch of majority or packed Moulin that passes its commit point beside an honest coordinator, on the channels of [section 9 of MM](../specs/moulin-majority.md#9-identification), so that all honest parties take its salts and its image of the rounded sum. The batch has $`K`$ attempts and $`K + K_a \le 64`$ rounding pairs, with $`K_a = K`$, or $`K_a = \max(4, \lfloor K/4 \rfloor)`$ if it is packed, and $`B_a`$ is [the bound of the audit](../specs/moulin-majority.md#72-rounding-from-p-to-q). The first salt comes from a fresh secret of 32 bytes or more, and $`Q`$ counts all calls.

The *seeds* of a pair are the first preimages of its hashes among the calls made before the first salt leaves. They give each rounder's dither. With the values on the points of honest parties and the pads that honest rounders hold (zero between two corrupt ones) they give its *due* message. The *error* $`\pmb{\zeta}`$ is the sum of the rounding messages less the sum of the due ones, centred modulo $`q`$. A pair, and the attempt that takes it, is *spoiled* if a rounder's hash has no seed, or $`\lVert\pmb{\zeta}\rVert_\infty \gt 2B_a + f + \frac12`$, or $`\lVert\pmb{\zeta}\rVert \gt 8B_a + \sqrt{2816}(f + \frac12)`$.

For an integer vector $`\mathbf{o}`$, the *attempt at the centre* $`\mathbf{o}`$ draws a nonce $`\mathbf{x}`$, noise $`E`$ and a mask $`r`$ as the signing layer does, and uniform answers of $`H`$ for the pick. It draws a dither $`\pmb{\delta} = \mathbf{e}^\circ + \mathbf{e}'`$ as in (P2) of AP: an exact discrete Gaussian of widths $`\sigma_eP`$, plus an independent one of at most 0.004 times this variance.<sup>[Lean](../lean/MoulinMajority/Live/Tail.lean#L17 "MoulinMajority.Live.NarrowChains") for the widths</sup> Its nonce modulo $`q`$ is $`\bar{\mathbf{y}} = \lfloor(q\Lambda\mathbf{x} + \pmb{\delta} + \mathbf{o})/P\rceil`$. It *signs* as in [section 1 of PR](moulin-majority-progress.md#1-the-model-and-the-theorem): it has a pick, is accepted and meets the three bounds under which the stock verifier accepts. A centre is *within* $`(L, R)`$ if the first part of $`\mathbf{o}/P`$ has coefficients of size at most 140,000, and the second part has coefficients of size at most $`L`$ and norm at most $`R`$.

**Proposition 1 (one attempt).** Let matrix and key lie outside the set $`\mathfrak{B}`$ of Theorem 1 of PR, which holds a share under $`2^{-40.9}`$ of uniform pairs, and let the key pass the key test. Put $`\lambda = \min(1, 21{,}899/L, 94{,}100/R)`$ and $`a = (1 - \lambda)R/17{,}278`$, and let $`\Phi`$ be the normal distribution function. An attempt at a centre within $`(L, R)`$ signs with chance at least<sup>proof</sup>

```math
p_{\rm s} = 0.589\,\Phi\big(\Phi^{-1}(0.1399) - a\big) - 2^{-18} .
```

**Table 1.** Packed batches of 32, at the $`L`$ and $`R`$ of Lemma 2. For each $`f \le 63`$ the value $`p_{\rm s}`$ is above $`2^{-15}`$.<sup>[computed](../code/calc/moulin/majority-forms.py)</sup>

| $`f`$ | $`B_a`$ | $`L`$ | $`R`$ | $`a`$ | $`p_{\rm s}`$ |
|-|-|-|-|-|-|
| 1 | 1,042 | 13,650 | 66,254 | 0 | 0.082 |
| 3 | 1,591 | 17,352 | 83,821 | 0 | 0.082 |
| 8 | 2,480 | 20,394 | 97,664 | 0.21 | 0.058 |
| 16 | 3,455 | 22,808 | 108,437 | 0.83 | 0.016 |
| 33 | 4,923 | 26,023 | 122,977 | 1.67 | 0.0017 |
| 42 | 5,545 | 27,336 | 129,038 | 2.02 | 0.00056 |

The bound $`p_{\rm s}`$ is no rate. It starts from the 0.082 that PR proves for an honest attempt, where the computed rate is 0.58. In a model with uniform commitments, an error of norm $`8B_a`$ along the cheaters' own dithers lowers the chance to sign by 0.06% of its value at $`f = 8`$ and by 0.16% at $`f = 42`$.<sup>[computed](../code/calc/moulin/majority-audit.py)</sup>

## 2. The audit and the centre

Lemma 1 reads nothing else in this file, and holds for [the audit](../specs/moulin-majority.md#72-rounding-from-p-to-q) of majority and packed Moulin. The coordinator is honest, on channels that are authenticated both ways. The audit draws its $`K_a`$ pairs, with $`K_a(2f + 1) \le 155{,}000`$, out of $`K + K_a`$ and its 40 rows from a random oracle, at an input that nobody calls before all rounding messages have come. By then each hash fixes its seed, or that it has none. The test needs the shares of a fixed set of $`2f + 1`$ or more parties, with $`f \le 63`$, and honest shares are those of this set. For a rounding pair put $`\mathbf{err} = \bar{\mathbf{y}}^{\rm rnd} + \hat{\mathbf{y}} - (q[\Lambda\hat{\mathbf{x}}]_P + \mathbf{e})/P`$, centred modulo $`q`$, where $`\mathbf{e}`$ sums the dithers of these seeds. The pair has a *large error* if a hash has no seed, honest shares of $`\hat{\mathbf{x}}`$ or $`\hat{\mathbf{y}}`$ do not fit, $`\lVert\mathbf{err}\rVert_\infty \gt 2B_a`$ or $`\lVert\mathbf{err}\rVert \gt 8B_a`$.

**Lemma 1 (the audit).** Put $`p_a = K/(K + K_a)`$, the largest value if batches differ.

- (a) An audit that draws a pair with a large error passes with chance at most $`2^{-40}`$.
- (b) A batch with $`n`$ such pairs passes with chance at most $`p_a^n + 2^{-40}`$. In the order of the draws, the batches before the first audit that draws such a pair hold $`s`$ or more of them with chance at most $`p_a^s`$, and at most $`p_a/(1 - p_a) = K/K_a`$ on average.
- (c) Let all parties send what the protocol gives, and let the $`2f + 1`$ rounded values be uniform and independent given dithers and draw. Then the audit fails with chance under $`2^{-40}`$.<sup>proof</sup>

*Proof.* Errors and honest shares stand before the draw, so the audited set and the rows are uniform and independent given them.

(a) A hash with no seed fails the audit. Else we show that each row $`\mathbf{v}_j`$ passes with chance at most $`\frac12`$. Let honest shares of an audited value not fit. Then those of $`\phi_j`$ and $`\phi'_j`$ fit only if a nonzero linear form in the bits of the row vanishes, and given all other bits, at most one value of a bit with nonzero weight does this. Else shares that pass Fit hold $`f + 1`$ honest ones, so both sums are true, and the row tests $`\lvert\langle\mathbf{v}_j, \mathbf{err}\rangle \bmod^{\pm} q\rvert \le B_a`$, with $`\mathbf{err}`$ over all audited pairs. Put $`\beta = B_a/q`$. It is under $`1/100`$, since $`B_a \lt 83{,}710`$, and under $`1/400`$ for $`K_a \le 60`$.<sup>[computed](../code/calc/terms/merge_trees.py)</sup> If some $`\lvert\mathbf{err}_k\rvert \gt 2B_a`$, the two values of bit $`k`$ give sums that differ by $`\mathbf{err}_k`$, so at most one passes.

Else all $`\lvert\mathbf{err}_k\rvert \le 2B_a`$, and $`\lVert\mathbf{err}\rVert \gt 8B_a`$. Put $`\nu = \lfloor 1/4\beta \rfloor`$, and take the Fejér kernel $`\mathsf{F}(x) = \sum_{\lvert l\rvert \lt \nu}(1 - \lvert l\rvert/\nu)e^{2\pi ilx/q} = \sin^2(\nu\pi x/q)/\nu\sin^2(\pi x/q) \ge 0`$. For $`\lvert x\rvert \le B_a`$ the angle $`\nu\pi\lvert x\rvert/q`$ is at most $`\pi/4`$, where $`\sin t \ge \sqrt8\,t/\pi`$, so $`\mathsf{F}(x) \ge 8\nu/\pi^2 \ge (0.2026 - 0.811\beta)/\beta`$. For $`\lvert l\rvert \lt \nu`$ the mean of $`e^{2\pi il\langle\mathbf{v}_j, \mathbf{err}\rangle/q}`$ has the size $`\prod_k\lvert\cos(\pi l\,\mathbf{err}_k/q)\rvert \le e^{-32\pi^2l^2\beta^2}`$, since each angle is at most $`\pi/2`$, where $`\cos t \le e^{-t^2/2}`$. These terms decrease in $`\lvert l\rvert`$, so the mean of $`\mathsf{F}`$ is at most $`1 + \frac2\beta\int_0^{1/4}(1 - 4u)e^{-32\pi^2u^2}du \lt 1 + 0.0871/\beta`$. By Markov's inequality the row passes with chance at most $`(0.0871 + \beta)/(0.2026 - 0.811\beta)`$, which is under 0.45 at $`\beta = 1/400`$.<sup>[computed](../code/calc/moulin/majority-forms.py)</sup> The ratio grows with $`\beta`$, and at $`1/100`$ it is $`0.0971/0.19449 \lt \frac12`$.

(b) The draw misses $`n`$ given pairs with chance $`\prod_{i \lt n}(K - i)/(K + K_a - i) \le p_a^n`$. Let $`S_t`$ count such pairs in the first $`t`$ batches, and let $`I_t`$ be 1 while no audit up to $`t`$ has drawn one, and else 0. The count of batch $`t`$ stands before its draw, so $`I_tp_a^{-S_t}`$ is a supermartingale that starts at 1. It reaches $`p_a^{-s}`$ with chance at most $`p_a^s`$, and these bounds sum to $`p_a/(1 - p_a)`$.

(c) Each rounding is $`(q[\Lambda\mathbf{X}]_P + \text{dither} + \text{residue})/P`$, and the terms $`q[\Lambda\mathbf{X}]_P`$ sum to $`q[\Lambda\hat{\mathbf{x}}]_P`$ modulo $`qP`$. So $`P\,\mathbf{err}`$ sums $`2f + 1`$ residues, which are independent and uniform on the centred range, since $`q\Lambda`$ is invertible modulo $`P`$. A row sums at most $`n_r = 2816K_a(2f + 1)`$ of them, and Hoeffding's bound gives $`80e^{-2B_a^2/n_r} = 80e^{-32.108} \lt 2^{-40}`$ for 40 rows. $`\square`$

Where honest shares fit, $`\mathbf{err}`$ is $`\pmb{\zeta}`$ plus $`2f + 1`$ residues of size at most $`\frac12`$. So a spoiled pair has a large error.

**Lemma 2 (the centre).** Put $`v = 1.0051f/(f+1)`$ and

```math
L = \sigma_{e,2}\sqrt{2v\ln(3072 \cdot 2^{47})} + 2B_a + 2f + 1, \qquad R = \sigma_{e,2}\sqrt{1536 \cdot 1.3203\,v} + 8B_a + \big(\sqrt{2816} + \sqrt{1536}\big)(f + \tfrac12) .
```

Work outside an event of chance $`192 \cdot 2^{-47} + 2^{-329}`$ for each batch and $`Q2^{-256}`$ in all. Given all that happened up to the first honest pass of the commit point, the values $`\mathbf{x}`$, $`E`$, $`r`$ and $`\bar{\mathbf{y}}`$ of an attempt that is neither void nor spoiled have, value by value, at most $`e^{2^{-76}}`$ times the chance that they have in the attempt at a centre within $`(L, R)`$, which the past fixes.

*Proof.* *The form.* The first pass is good but for $`2^{-329}`$. By [Lemmas 2 and 4 of AP](adaptive-moulin-majority.md#33-four-lemmas) the outputs may then be drawn afresh, and $`f + 1`$ honest rounders keep hidden dithers. In a good run all logged relations hold, so the nonce modulo $`q`$ is the sum of the due roundings, $`\pmb{\zeta}`$ and the public rounding. Each rounding is $`(q[\Lambda\mathbf{X}]_P + \text{dither} + \text{residue})/P`$, and the terms $`q[\Lambda\mathbf{X}]_P`$ sum to $`q\Lambda\mathbf{x}`$ modulo $`qP`$. Single out one of the $`f + 1`$ rounders. Then $`\bar{\mathbf{y}}`$ has the stated form. Here $`\pmb{\delta}`$ sums the $`f + 1`$ hidden dithers, and $`\mathbf{o}`$ sums $`P\pmb{\zeta}`$, the other $`2f + 1`$ residues and the other $`f`$ dithers, whose sum we call $`\pmb{\varrho}`$. The residues of the other $`f`$ hidden roundings are uniform and independent of $`\mathbf{x}`$ and $`\pmb{\delta}`$ (Lemma 4 of AP), so we count them to the past, which also fixes $`\pmb{\zeta}`$ and $`\pmb{\varrho}`$. (P2) gives the factor.

*The dithers.* [The streams of a dither](../specs/moulin-majority-bytes.md#64-dither-rounding-and-audit) read the first salt with batch, point and pair. No call holds this salt before the seeds stand, but with chance $`Q2^{-256}`$. So the $`f`$ dithers in $`\pmb{\varrho}`$ are independent draws of the sampler, whoever holds their seeds, since their streams name distinct points. Their sum has the variance proxy $`v' = v\sigma_e^2P^2`$ in each part.<sup>Lean: [one dither](../lean/MoulinMajority/Live/Rest.lean#L151 "MoulinMajority.Live.proxy_first"), [the widths](../lean/MoulinMajority/Live/Tail.lean#L17 "MoulinMajority.Live.NarrowChains")</sup> So a coefficient passes $`x`$ in size with chance at most $`2e^{-x^2/2v'}`$. The mean of $`e^{\sqrt{2u}\langle\mathbf{g}, \pmb{\varrho}\rangle}`$ over a normal $`\mathbf{g}`$ gives $`\mathbb{E}e^{u\lVert\pmb{\varrho}\rVert^2} \le (1 - 2uv')^{-768}`$ on the second part, and so the tail $`e^{-768(t - \ln(1 + t))}`$ at $`1536v'(1 + t)`$, which is under $`2^{-47}`$ at $`t = 0.3203`$. Three bounds each fail with $`2^{-47}`$, for at most 64 pairs. The triangle inequality adds $`P\pmb{\zeta}`$ and the residues, and the bound on the first part stays under 130,000. $`\square`$

## 3. Proof of Proposition 1

As in the proof of Corollary 2 of PR, the attempt has the form of section 1 there, with $`P\pmb{\eta} = \mathbf{o} + \mathbf{e}'`$. Pass to [the last game](moulin-majority-progress.md#2-from-the-attempt-to-normal-vectors), at the centre $`\pmb{\kappa} = (\mathbf{o} + \mathbf{e}' + \mathsf{rs})/P`$, and let $`\pmb{\kappa}'`$ have $`\lambda\mathbf{o}_2`$ in place of the second part $`\mathbf{o}_2`$. Normal tails keep $`\mathbf{e}'/P`$ within 5,000 in the first part, and within 800 and a root mean square of 130 in the second, but for $`2 \cdot 10^{-7}`$, as there. They keep $`\langle\mathbf{o}_2, \mathbf{e}'_2\rangle`$ under $`5\sqrt{0.004}\,\sigma_{e,2}P\lVert\mathbf{o}_2\rVert`$ but for $`e^{-12.5}`$. Off these events $`\pmb{\kappa}'`$ lies within the bounds 145,200, 22,700 and $`2{,}420\sqrt{1536}`$ that end section 2 of PR.<sup>[computed](../code/calc/moulin/majority-forms.py)</sup> So by [section 6 of PR](moulin-majority-progress.md#6-proof-of-theorem-1) the last game at $`\pmb{\kappa}'`$ has a pick and meets the three bounds with chance above $`0.14 - 4 \cdot 10^{-6} \gt 0.1399`$.

The games at $`\pmb{\kappa}`$ and $`\pmb{\kappa}'`$ differ only in the centre of the normal vector under $`\mathbf{Z}_2`$. It moves by the fixed vector $`(1 - \lambda)\mathbf{o}_2/P`$, of length at most $`a`$ in the width $`\mathsf{s}_2 \gt 17{,}278`$. Average the event over all other draws. Among functions with values in $`[0, 1]`$ and a mean of $`z`$ or more under a normal vector, a half-space has the least mean under a shift of length $`\ell`$, by the Neyman–Pearson lemma, and this mean is $`\Phi(\Phi^{-1}(z) - \ell)`$. The bit $`b`$ is independent, with chance above 0.5908. So the last game misses with chance $`x \le 1 - 0.5908\,\Phi(\Phi^{-1}(0.1399) - a)`$. Lemma 2 of PR at $`n = 1`$, with $`y^{511/512} \le 1 - \frac{511}{512}(1 - y)`$, gives the claim. $`\square`$

## 4. Rules, other forms and limits

**Unspoiled attempts.** Under the premises of Proposition 1, and with $`L`$ and $`R`$ given by Lemma 2, an attempt that is neither void nor spoiled misses on its true values with chance at most $`e^{2^{-76}}(1 - p_{\rm s})`$, except on events whose chance for a batch is under $`2^{-39} + Q2^{-255}`$. The bound also holds under the sealed layer, provided that there is no state reset and no cloning.<sup>proof</sup> Table 1 has the figures for packed batches of 32. Plain batches of 32 have $`K_a = 32`$, and for them $`p_{\rm s}`$ is 0.0043 at $`f = 8`$ and positive up to $`f = 24`$.<sup>[computed](../code/calc/moulin/majority-forms.py)</sup>

*Proof.* Draw 32 answers of $`H`$ ahead, and give them out when $`\hat{\mathbf{w}}`$ opens. Outside $`\mathfrak{B}`$ the matrix is [good](moulin-signing.md#3-tools) at this parameter set, so the commitment is nearly uniform given $`\mathbf{x}`$ and the past (Lemmas 5 and 8 of SL). An earlier call meets one of its 16 points with chance under $`Q2^{-5000}`$, and one of their values $`\tilde c`$ with $`Q2^{-380}`$. Off these events the answers serve as drawn, and Lemma 2 and Proposition 1 give the bound. The sealed layer changes no step ([section 3.5 of AP](adaptive-moulin-majority.md#35-the-sealed-layer)), since the hashes still leave before the first salt. $`\square`$

The bound relies on two rules of the protocol. The table takes them one at a time and shows what cheaters can do without each.

| Rule | Without it |
|-|-|
| The second salt is fresh and comes after all rounding messages | A rounder that knows the draw spoils each pair that is not audited, passes the audit, and no attempt signs. |
| Hashes of seeds leave before the first salt, and dithers read this salt, the point and the pair | Cheaters search their seeds apart, or take one seed, so that their dithers align and exceed the bounds of Lemma 2. No audit counts this as an error. |

**Scope.** The claims presuppose an honest coordinator; the bound for an attempt also presupposes ideal pairwise keys. They give no rate of signing alongside cheaters.

In Lemma 1(a) the case of one large coefficient follows Lemma 2.3 of [Baum and Lyubashevsky](../references.md#bl17). The proofs use the Fejér kernel and Markov's inequality for the case of a large norm there, a supermartingale argument for Lemma 1(b), Hoeffding's bound for Lemma 1(c), and, for Proposition 1, the Neyman–Pearson lemma to move the centre of a normal vector.
