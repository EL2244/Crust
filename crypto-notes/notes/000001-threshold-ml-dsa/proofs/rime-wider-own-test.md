# Rime on a ramp with Rime's own test

This file proves [Rime on a ramp](../ideas/test-split/rime-wider.md#a-ramp-key-under-an-honest-majority) unforgeable for every $`f \lt T \lt N`$, on rows that meet the premises of Theorem 1, when each signer applies the rejection test of Rime proper to its rest, scaled to the integers of the ramp. Under a ramp key a signer set may include as few as $`T - f`$ honest signers, but [the certified tables](rime-wider-tables.md#6-what-theorem-2-reads-of-the-honest-signers) need no fewer than four of them. The test in this file has no such minimum. The setting is the ramp's. Corruption is static, queries to the oracle (or to a PRF as $`F`$) are classical, and the key comes from key generation with no dealer. For the weak, bound and released wins the bound bottoms out in SelfTargetMSIS, and for the strong win it brings in MSIS as well. The MLWE embedding from Lemma 10 of the ramp comes between the two. In the three rows of section 4 the factor $`e^{\Lambda/a}`$ costs under 0.58 bit, and the released win under 2.6 bits on SelfTargetMSIS. With the oracle as $`F`$, Corollary 2 takes Theorem 1 further: to quantum queries, to adaptive corruption and, with bound sessions and $`T - f \ge 2`$, to signers whose state is reset or cloned. Lemma S, the signing half, holds for any key that fulfils (K1) to (K4), and [the group estimates](rime-wider-groups.md) call on it as well. An *attempt* is one nonce meeting one challenge.

The game and its notation are the ones set up in sections 4, 5 and 8 of [the ramp's proof](rime-wider.md#4-the-ramp-model-key-generation-and-what-the-estimates-show), and the proofs that follow make use of section 6 and Appendices B and C of [Rime's proof](rime.md#6-the-hops). Tables A to C, Games 1 to 11 and Lemmas 5 to 10 belong to the ramp's proof, except where Rime's is named.

## 1. The form and the theorem

The form is a row with no table in [Tables A to C of the ramp's proof](rime-wider.md#8-forms-with-no-code-inputs), with the padded commitment and the oracle or a PRF as $`F`$, on the steps of [the specification](../specs/rime-wider.md). As in these tables the digest of the row takes whole numbers, and the rest is formed draw by draw, so an empty list of groups subtracts nothing. A signer scales its rest by $`D`$, to $`\hat{\mathbf{r}}_i = D\mathbf{r}_i`$, and $`Z = 64D^2V`$. Put $`n_D = 2\lceil\log_2 D\rceil`$ if $`Z \ge 2^{46}`$ and $`n_D = 0`$ otherwise, and $`n_c = \max(64, \lceil\log_2 Z\rceil + 6)`$. The key check and the test are these.

- *The key check* (V7) is [Rime's KeyCheck](../specs/rime.md#4-pieces-shares-and-the-key-check) on Scale($`\hat{\mathbf{r}}_i`$), with the row's nom, tilt $`\chi`$, off and nb, where line 3 reads $`88 + n_D`$ and $`48 + n_D`$ for 88 and 48.
- *The test* at Flag is [Rime's Accept](../specs/rime.md#9-the-accept-test-masks-and-the-sampler) on $`c`$ times Scale($`\hat{\mathbf{r}}_i`$), with $`D`$ for $`L`$. It reads no pad. It reads $`n_c`$ coins of 8 bytes for each attempt and the thresholds P[m] for $`m \lt n_c`$, formed with $`256 + n_D`$ and $`192 + n_D`$ for 256 and 192. The bit is 1 if $`\mathrm{e} \le 0`$, 0 if $`\mathrm{e} \ge 2^{n_c}`$, and else 1 exactly if coin $`m`$ lies below P[m] at each set bit $`m`$ of e.

All integers are whole. Let $`M`$ be given by the integer lnMZ $`= Z\ln M`$, and take $`\nu_0`$, $`m_0`$, $`\Omega_0`$, $`G`$, $`\epsilon_{\rm clip}`$, $`\Gamma_{\rm flag}`$ and $`\Gamma_{\rm rel}`$ as in [section 6.5](rime.md#65-game-9-makes-rejection-ideal) and [Appendix B](rime.md#appendix-b-the-key-check-and-the-proof-of-lemma-9) of Rime's proof, at $`\zeta = 1183^2/V`$ and an order $`a \ge 2`$, with $`a_0 = a(1 - 1/256)`$. They read $`d_0 = 2^{-58}`$ if $`Z \le 2^{70}`$, and $`d_0 = (n_c + 1)2^{-64}`$ otherwise. The filter's bound is 1,250, so put

```math
x_{\max} = m_0 + \tfrac{50}{336}(4 - m_0) + \tfrac{286}{336}\tfrac{0.01}{\chi} + 2^{-20}, \qquad \nu_{\max} = \nu_0\sqrt{x_{\max}}, \qquad
\bar{G} = 8e_{\rm s}\,e^{\Omega_0 + 0.01}\sup_{x \le x_{\max}} G(\nu_0\sqrt{x})\,e^{-\chi x} .
```

Lemma S reads four conditions on the numbers of a row.

- (C1) $`Z \ge 2^{30}`$ and $`M \gt 1`$.
- (C2) $`1 \le \chi \le 64`$, $`\mathit{nom} \ge 1`$, $`\Omega_0 \lt 4\chi`$ and $`2\,\mathit{nb} \le n_D + 29`$.
- (C3) $`\epsilon_{\rm clip} \le 1/2`$ and $`e_{\rm s}Me^{\nu_{\max}^2} \le 6`$, at $`\nu_{\max}`$.
- (C4) $`V \gt V_0`$, $`2K + 3 \gt T`$, cells of 10 or 11 bits, and the variances of nonces, pieces and noises lie in the ranges of Table A.

For counts of honest signers from $`h_{\min} \ge 1`$ to $`h_{\max} \le T`$, with the costs read at $`\nu_{\max}`$, put

```math
\Lambda = (1 + 2^{-74})^8\,Q_a\Big[\max_{h_{\min} \le h \le h_{\max}}\big(hM^{1-h}\big)\,e^{256h_{\max}\Gamma_{\rm rel} + 2a\epsilon_{\rm clip}}\big(\bar{G} + 3a^2d_0^2\big) + h_{\max}\big(\Gamma_{\rm flag} + a(e_{\rm s} - 1)\big)\Big].
```

**Theorem 1.** Take the game of [section 4.4 of the ramp's proof](rime-wider.md#44-the-game) for this form, with $`f \lt T \lt N`$ in place of $`f \lt T/2`$. Let the row meet (C1) to (C4), and at each set of $`f`$ parties let the hidden sum keep $`\varrho^2 \ge 1`$ in both parts, each pair outside the set hold a hidden piece in common, and $`\Lambda_{\rm emb} \le 2^{-15}`$. Then

```math
\Pr[\text{win}] \le \varepsilon_{\rm once} + Q_h2^{-425} + R\Big(\varepsilon_{\rm run} + \varepsilon_A + \varepsilon_1 + e^{\Lambda_{\rm s}}\varepsilon_{\rm core}^{\,1 - 2^{-14}}\Big),
\qquad
\varepsilon_{\rm core} = \varepsilon_2 + e^{\Lambda/a}\Big(e_{\rm s}^{(T+2)Q_a}(1 + 2^{-14})\,e^{\Lambda_{\rm emb}}\big(\mathsf{Adv}_{\rm cont} + \varepsilon_3 + Y\big)\Big)^{1 - 1/a_0},
```

with $`\Lambda`$ at $`h_{\min} = T - f`$ and $`h_{\max} = T`$. Here $`Y = \mathsf{Adv}_{\rm ST}`$ for the weak win and for the [bound win](rime-wider-adaptive.md#2-the-game), a forgery on a message with no session that all its honest signers bound, and $`Y = 2^{-219} + (1 + e_{\rm s}^2/(M - 1))(\mathsf{Adv}_{\rm ST} + \varepsilon_4)`$ for the released win, with $`\varepsilon_4 = 2701\,Q_ae_{\rm s}2^{-6095}`$. The strong win adds $`R(Q_h2^{-256} + \mathsf{Adv}_{\rm MSIS})`$ to the released bound. The term $`\Lambda_{\rm s}`$ is that of [section 7 of the ramp's proof](rime-wider.md#7-the-grid-step-the-samplers-and-the-margins) with $`TQ_a(2816 \cdot 2^{-92.43} + 2^{-118.1})`$ as its first summand, and all other terms, problems and reductions are those of its Theorem 2.<sup>[proof](#3-proof-of-theorem-1)</sup>

## 2. Signing with Rime's test on a rest

**Lemma T (the test).** Under (C1) and (C4), for a nonce $`\bar{\mathbf{y}}`$ and the shift $`\mathbf{v} = c\mathbf{r}_i`$, the test accepts with a chance in $`[\min(1, e^\theta) - d_0, \min(1, e^\theta)]`$, and surely if $`\theta \ge 0`$, for $`\theta = \ln(\varphi_\Sigma(\bar{\mathbf{y}} + \mathbf{v})/M\varphi_\Sigma(\bar{\mathbf{y}}))`$.<sup>proof</sup>

*Proof.* The parts of $`c`$ times Scale($`\hat{\mathbf{r}}_i`$) are $`\mathbf{W}_1 = D\mathbf{v}_1`$ and $`\mathbf{W}_2 = 4D\mathbf{v}_2`$. Multiply $`-\theta = \langle\bar{\mathbf{y}}, \mathbf{v}\rangle_\Sigma + \lVert\mathbf{v}\rVert_\Sigma^2/2 + \ln M`$ by $`Z`$, and line 2 of Accept results, so $`\mathrm{e} = -Z\theta`$. This gives the case $`\mathrm{e} \le 0`$. At $`\mathrm{e} \ge 2^{n_c} \ge 64Z`$ the true chance is at most $`e^{-64} \lt 2^{-92}`$.

*Thresholds.* Put $`w = 256 + n_D`$ and $`t_m = 2^we^{-2^m/Z}`$. Each of the eight terms of the series errs by less than $`1 + 2^{-29}`$, since a division by $`Zi`$ shrinks the error so far and rounding down adds less than 1. The remainder is at most $`2^w/(9!\,Z^9) \lt 1`$: for $`n_D = 0`$ by $`Z \ge 2^{30}`$, and else by $`Z^8 \ge 2^{368}`$ and $`2^{n_D} \lt 4D^2 \lt Z`$. So the first value $`p_0`$ lies under $`t_0`$ by more than 0 and less than 42. If $`0 \le p_m \le t_m \le 2^w`$, then $`0 \le t_{m+1} - p_{m+1} \lt 2(t_m - p_m) + 1`$, so the gap stays under $`43 \cdot 2^m`$. Since $`V \lt 2^{29}`$ by (C4), each $`m \lt n_c`$ is at most $`n_D + 63`$. So P[m]/2<sup>64</sup> lies under $`e^{-2^m/Z}`$ by less than $`\eta = 2^{-64}(1 + 2^{-111})`$.

*The product.* Let $`0 \lt \mathrm{e} \lt 2^{n_c}`$ have $`u`$ set bits. The coins are uniform and independent, so the chance is the product of the values P[m]/2<sup>64</sup> at these bits, while $`e^\theta`$ is the product of the values $`e^{-2^m/Z}`$. Change one factor at a time. The loss is at most $`\eta\sum_m e^{-(\mathrm{e} - 2^m)/Z} \le \eta\,u\,e^{-(2^{u-1} - 1)/Z}`$, since $`u - 1`$ distinct powers of 2 sum to $`2^{u-1} - 1`$ or more. This is under $`(n_c + 1)2^{-64}`$. Now let $`Z \le 2^{70}`$. It is under $`64 \cdot 2^{-64}`$ for $`u \le 63`$. At $`u = 64`$ the exponent is at least $`2^{-7} - 2^{-70}`$. For $`u = 64 + j`$ with $`j \ge 1`$ it is at least $`2^{j-7} - 2^{-70} \ge j/64 - 2^{-70}`$, and $`\ln(u/64) \le j/64 - 2^{-14}`$. $`\square`$

For $`Z \lt 2^{46}`$ the test of Rime's specification, which has 64 coins and no refusal at $`2^{64}`$, is this test wherever $`\mathrm{e} \lt 2^{64}`$. If the outputs of Sample and the rests in the range nb keep e under $`2^{64}`$, a game adds the refusal before Game 6 at no cost, and all that follows holds.

**Lemma K (the key check).** Under (C2), let a rest pass the check. (a) $`\lVert c\mathbf{r}_i\rVert_\Sigma \le \nu_{\max}`$ for each $`c`$ with 49 terms that passes the filter at 1,250. (b) Part (c) of [Rime's Lemma 9](rime.md#65-game-9-makes-rejection-ideal), and its form for new inputs in part (d), hold with the $`\bar{G}`$ above. (c) Among eight new inputs on a balanced table, one passes the filter with chance at least $`0.688 - 2^{-70}`$.<sup>proof</sup>

*Proof.* Take $`\Xi`$ and $`x(c)`$ of Rime's Appendix B on Scale($`\hat{\mathbf{r}}_i`$). As in Lemma T, $`\lVert c\mathbf{r}_i\rVert_\Sigma^2 = 2(\lVert\mathbf{W}_1\rVert^2 + 2\lVert\mathbf{W}_2\rVert^2)/Z = \nu_0^2x(c)`$. Only line 3 reads the size of the integers. A coefficient of gram is at most $`\mathit{gram}_0 \le 4352 \cdot 4^{\mathit{nb}} \lt 2^{n_D + 42}`$, by line 1 and (C2). The reciprocal errs by less than 1, so $`\mathit{un}_j`$ lies within $`1 + 2^{-6}`$ of $`2^{40}\Xi_j`$. Hence the first stored form errs by under $`1.07 \cdot 2^{-30}`$ in a coefficient, each later one by under $`2^{-30}`$, and $`\chi \cdot \mathit{mean} \ge 2^{30} \cdot 49\chi\Xi_0 - 4`$. A form of $`i`$ terms moves by at most $`i(i - 1)`$ times the error of a coefficient, which sums to under $`2^{-30} \cdot 40{,}000 \lt 10^{-4}`$. So the moment bound $`\mathbb{E}e^{\chi x(c)} \le e^{\Omega_0 + 0.01}`$ of that appendix holds, and $`49\Xi_0 \le m_0 + 0.01/\chi`$.

(a) The filter gives $`\sum_{m \ne 0}(cc^\ast)_m^2 \le 50^2`$. The last test of line 6 gives $`336\lVert\Xi - \Xi_0\rVert \lt 4 - 49\Xi_0 + 2^{-27}`$, since the rounding moves the norm by under $`17 \cdot 2^{-40}`$ and $`\mathit{mean} \lt 4 \cdot 2^{30}`$ by $`\Omega_0 \lt 4\chi`$. So $`x(c) \le 49\Xi_0 + 50\lVert\Xi - \Xi_0\rVert \le x_{\max}`$. (b) Rime's proofs of these parts read the moment bound and (a). (c) This is [Lemma 5 of the all-live signer](all-live.md#4-five-lemmas-on-the-new-parts), with the factor $`(1 + 2^{-74})^8`$ on the event that none passes. $`\square`$

Lemma S starts in a game $`\mathsf{G}_3`$ that has the aborts of Games 1 and 2 and follows one key, under which SampleInBall reads an uncapped stream, with the properties below. Once Game 6 has made draws exact and masks uniform, a set of *hidden draws* is read only through a *public part* $`\mathsf{p}`$ that the game may show, through the vector $`\mathbf{t}^\circ`$ of (K3), through aborts at failed key checks, which change no message, and through the shares and rests of honest signers.

- (K1) $`\mathbf{A}`$ is uniform and given to the game. The own keys of honest parties and the keys of honest pairs are uniform and unseen, or key independent random functions, and both ends of a pair hold one key.
- (K2) An honest party binds a session on a signer set only if its rest in this set has passed the key check.
- (K3) For each signer set $`S`$ with an honest member we have $`h_{\min} \le h_S \le h_{\max}`$ and $`\sum_{i \in S^\circ}\mathbf{r}_i = \mathbf{s}^\circ + \mathbf{o}_S`$, for one integral vector $`\mathbf{s}^\circ`$. The vectors $`\mathbf{o}_S`$ and $`\mathbf{x}_i - \mathbf{r}_i`$ for honest $`i`$ are functions of $`\mathsf{p}`$, and the key's $`\mathbf{t}`$ is $`\mathbf{t}^\circ = \bar{\mathbf{A}}\mathbf{s}^\circ`$ plus such a function.
- (K4) The values of $`\mathsf{p}`$ that $`\mathbf{t} - \mathbf{t}^\circ`$ reads are fixed before any step reads $`\mathbf{t}^\circ`$.

**Lemma S (signing).** Under (C1) to (C4) and (K1) to (K4),

```math
\Pr[\mathsf{G}_3] \le \varepsilon_A + \varepsilon_1 + e^{\Lambda_{\rm s}}\Big(\varepsilon_2 + e^{\Lambda/a}\big(e_{\rm s}^{(T+2)Q_a}(\varepsilon_3 + \Pr[\mathsf{G}_{10}])\big)^{1 - 1/a_0}\Big)^{1 - 2^{-14}},
```

where $`\Lambda_{\rm s}`$ counts $`TQ_a`$ nonces, the masks and the hidden draws, and $`\mathsf{G}_{10}`$ reads exact hidden draws through $`\mathsf{p}`$ and $`\mathbf{t}^\circ`$ alone. Let $`\mathsf{G}_{11}`$ be $`\mathsf{G}_{10}`$ with a fresh uniform vector in place of $`\mathbf{t}^\circ`$, and with $`\mathsf{p}`$ formed by any program that keeps (K4) and that a solver can run on its own draws and the adversary. Then $`\Pr[\mathsf{G}_{11}] \le Y`$, for the $`Y`$ of Theorem 1.<sup>proof</sup>

*Proof. Games 4 to 8* are those of [section 5.5 of the ramp's proof](rime-wider.md#55-the-hops), which read no accept table. The coins of Flag are a uniform string under the token, on a label that is fixed first. If Flag also draws the pads of its line 4 and aborts at a failed draw, only this verdict is read. It is a coin on a string of its own under token and label, which all games keep as it is, at no cost. By Games 1 and 5 tokens are distinct, and a state takes each step once, so a nonce meets one challenge and one test, and a label (lb, $`k`$) serves one response of a party ([Rime's Lemma 2](rime.md#61-games-1-to-3-reach-an-ideal-key)). By [Rime's Lemma 5](rime.md#63-games-5-to-7-make-draws-lazy-and-exact) a response is uniform unless it is the last honest one under its label. That one is the *release*. It lies on a complete and extractable session, and by (V11) all honest bits of its attempt are set. For $`h_S = 1`$ each response is a release, and no mask is hidden. A release shows the first part of $`\sum_{S^\circ}(\bar{\mathbf{y}}_i + c\mathbf{x}_i)`$ modulo $`q`$, where $`D`$ is a unit. By (K3) this is the first part of $`\bar{\mathbf{z}} = \sum_{S^\circ}\bar{\mathbf{y}}_i + c\mathbf{s}^\circ`$ plus $`c`$ times a known vector.

*Game 9* draws images uniformly, each bit of an attempt with a pick as a coin of bias $`1/M`$, on any session, and released nonces on their cosets with weight $`\varphi_\Sigma(\bar{\mathbf{y}} + c\mathbf{r}_i)`$. [Rime's Lemma 8](rime.md#65-game-9-makes-rejection-ideal) reads the test through Lemma T and the shift as a real vector, and it reads smoothing at $`\zeta\Sigma`$, whose diagonal is that of Game 4 for every $`V`$. A signer steers itself, so each tested $`c`$ passes the filter, and (K2) with Lemma K (a) gives $`\nu_i \le \nu_{\max}`$. At most $`h_{\max}Q_a`$ images and as many bits occur, and a bit pays $`\Gamma_{\rm flag}`$ at any challenge, also on a session that never completes.

For releases follow the proof of Rime's Lemma 10. No honest Flag passes (V10) on a session before it completes, since it needs the unsent sd of the last binder (Games 1 and 5). So at the completion the coins of all honest signers and the eight values of each attempt are new, while $`S`$, the rests and the opened sums are fixed. The variable $`W = 1_{\rm pick}\prod_{S^\circ}b_i\sum_{S^\circ}\Gamma_{\rm rel}(\nu_i)`$ bounds the cost of the release of its attempt, whichever attempts the coordinator asks for. By (C3) and Lemma K (b) its mean is at most $`(1 + 2^{-74})^8h_SM^{1-h_S}e^{2a\epsilon_{\rm clip}}(\bar{G} + 3a^2d_0^2)`$, and $`W \le h_{\max}\Gamma_{\rm rel}`$. Rime's Lemma 7 gives the hop at $`\Lambda`$.

*Game 10.* Since $`V \gt V_0`$, $`\zeta \lt 1/2`$, and [Rime's Lemma 3 (b)](rime.md#62-game-4-brings-smoothing) gives $`\bar{\mathbf{z}}`$ the weight $`\varphi_{h_S\Sigma}(\bar{\mathbf{z}} + c\mathbf{o}_S)`$ on the coset of $`c\mathbf{t}^\circ + \sum_{S^\circ}\mathbf{w}_i`$, within $`e_{\rm s}^{T}`$. Then the challenge comes first, in the loop of [Rime's Lemma 11](rime.md#66-games-10-to-12-take-the-hidden-piece-out-of-signing) with $`\mathbf{o}_S`$ for $`\mathbf{s}'`$, within $`e_{\rm s}^2`$. By Lemma K (c) a trial ends the loop with chance at least $`(0.688 - 2^{-70})/8e_{\rm s}`$, so 2,700 failures cost $`2^{-350}`$ for an attempt. Drop the aborts on $`\mathbf{A}`$, on the table and on the key checks. Signing now reads $`\mathsf{p}`$ and $`\mathbf{t}^\circ`$ alone.

*The end* is Rime's Lemma 12. By (K4) the solver sets the vector for $`\mathbf{t}^\circ`$ to its own $`\mathbf{t}`$ less a known vector, and no step reads how $`\mathsf{p}`$ is drawn. Trials are made at completions alone, so each challenge input that the game sets or tries holds the $`\mu`$ of a complete session. A weak or a bound win lies elsewhere (Game 1), and needs neither $`\varepsilon_4`$ nor a good $`\mathbf{A}`$. For the released win, a programmed input is the pick of an attempt of a complete session with all coins 1. If the attempt is not released, some honest signer $`i`$ has sent no Flag on the session. Only this Flag reads $`b_i`$. By (V11) $`i`$ has not responded under the label, so all honest responses there are uniform and nothing reads $`\bar{\mathbf{z}}`$. The flip and the extraction follow as in Rime's proof, with 2,701 trials and the mass $`e_{\rm s}2^{-6095}`$ of [Lemma 4 of the all-live signer](all-live.md#4-five-lemmas-on-the-new-parts). $`\square`$

## 3. Proof of Theorem 1

First let honest code read SampleInBall for its challenges on an uncapped stream. The games differ only if some call at a 48-byte input has a short stream, which costs $`Q_h2^{-425}`$. A family of holder sets is a constant of the row, and all games answer the input that draws it with its true stream. [Load](../specs/rime-wider.md#6-key-generation) refuses a record if a polynomial of ExpandA needs more than 336 candidates. So Game 3 aborts on such a stream at no cost: no win is lost, and the accepted values of a stream do not depend on its count of rejected ones.

*Games 1 to 3* concern key generation, collisions and hidden values, and Lemmas 6 to 8 read the key check as a verdict alone. No step reads $`f \lt T/2`$. They need two honest parties, which $`f \lt T \lt N`$ gives, and a hidden piece in common for each honest pair, and so for each honest party. With all holder sets there are $`H = \binom{N-f}{T-1-f} \ge 1`$ hidden pieces, and Lemma 5 holds at $`H = 1`$ with an empty product. Its premise $`\vartheta(\kappa^2/2) \le 1/10`$ follows from $`\Lambda_{\rm emb} \le 2^{-15}`$. For fewer than $`f`$ corrupt parties enlarge the set as in section 1 of the ramp's proof.

After Game 3, (K1) holds by the premise on pairs, and (K2) by the abort of Lemma 8 after step 8. Let the hidden draws be the hidden pieces and the noises of honest groups, and let $`\mathsf{p}`$ hold the estimates, the other pieces, $`\mathbf{K}`$ and $`\pmb{\phi}`$. Put $`\mathbf{s}^\circ = \mathbf{s}^{\ast\ast}`$. Parts (b) and (c) of [Lemma 9](rime-wider.md#53-the-release) read no test and give (K3), with $`T - f \le h_S \le T`$. By [Lemma 7](rime-wider.md#51-one-view-and-commitments-before-openings) key generation reads the hidden draws as Lemma S asks. There $`\mathbf{K}`$ is known before the first honest opening, and $`\mathbf{t} - \mathbf{t}^\circ`$ is the image of $`\mathbf{K} + \mathbf{f}^\ast - \pmb{\phi}`$. The game may draw $`\mathbf{f}^\ast`$, and so $`\pmb{\phi}`$, before it forms the images in the honest openings, which gives (K4). An empty list of groups gives $`\mathbf{r}_i = \mathbf{x}_i`$ and $`\varrho^2 = Hv`$. So Lemma S applies. In $`\mathsf{G}_{10}`$, [Lemma 10](rime-wider.md#54-embedding-mlwe) makes $`\mathbf{t}`$, and so $`\mathbf{t}^\circ`$, uniform and independent of all else, at the factor $`(1 + 2^{-14})e^{\Lambda_{\rm emb}}`$ and $`\mathsf{Adv}_{\rm cont}`$. This is $`\mathsf{G}_{11}`$, where a solver draws the hidden pieces and noises for the estimates and $`\pmb{\phi}`$ itself. The factor is at least 1, so it may multiply $`\varepsilon_3`$ too.

For the strong win split after Game 2. For two signatures on one challenge input guess the view, plant $`\mathbf{A}`$ as in Game 3 and play all parties on real secrets. The difference of the signatures solves MSIS, as in [Rime's Theorem 2](rime.md#67-the-strong-form), which reads the verifier's equation alone. $`\square`$

**Corollary 2.** Take the premises of Theorem 1, with the oracle as $`F`$, and write *the core* for its $`\varepsilon_{\rm core}`$, $`\Lambda_{\rm s}`$ and $`Y`$. Against quantum queries ML-DSA-87 and ML-KEM-1024 are fixed functions.<sup>proof</sup>
- (a) *Quantum queries.* [Theorem QW](rime-quantum.md#9-wider-rime-the-ramp-and-group-estimates) holds with this core, with $`\varepsilon_{\rm rp}`$ for $`\varepsilon_2`$ and $`\varepsilon_4`$, and with $`(2\sqrt{DQ} + \sqrt{n})^22^{-425}`$ added to $`\varepsilon_{\rm once}`$, where $`D`$, $`Q`$ and $`n`$ are the counts of that theorem.
- (b) *Adaptive corruption.* [Theorem 1 on adaptive corruption](rime-wider-adaptive.md#3-the-guess) holds with these static bounds, for classical and quantum queries.
- (c) *Bound sessions.* For $`T - f \ge 2`$, [Theorem 3 on state reset or cloning](resets-glaze.md#32-the-game-and-the-theorem) holds with this core, with its own counts, terms and masks, and with $`Q_h2^{-425}`$ added to $`\varepsilon_{\rm once}`$.

*Proof.* (a) [Search](quantum-lift.md#52-hide-and-search) prices a logged call at a short stream. Steps 1 to 9 and 11 of Theorem QW read no test, and they take $`k = \max(f, 1)`$ and the premise on pairs. Step 10 cites [steps 12 to 15 of the lift](resets-lift-rime.md#4-one-key), in the reading of its Corollary 3, and these are written for Rime's own test: the written values of Game 8 are coins of the game, which is what Lemma K (b) and the mean of $`W`$ ask of new inputs, and bits on sessions that never complete pay the worst challenge. The counts of trials and the mass of an input are those of Theorem QW.

(b) Its parts (a) and (b) use the static bounds for the weak and the bound win as a black box. For quantum queries each point that the games write holds the $`\mu`$ of a complete session, which gives the bound win in (a) above. Part (c) reads commitments, Reveals and sent bits, and needs $`N \ge f + 2`$ and $`T \gt f`$.

(c) The steps of [its proof](resets-glaze.md#33-proof) up to Game 8 read no test. A reply to Reveal needs the cover of one honest co-signer to stay uniform until its session is complete, and $`h_S \ge 2`$ gives one. They show that a token lies in one complete session at most, that no honest Flag runs on another session, and that all processes on a token send equal bits. So at a completion the coins and the eight values are new, each attempt has one $`W`$ and one release, and Games 9 and 10 and the end of Lemma S stand, with *unsent* read over all processes. $`\square`$

## 4. Rows

Table 1 fixes three rows with all holder sets and cells of 10 bits. Variances of pieces and noises are in squared steps of the grid, and weights in units of $`2^{-20}`$, as in [Table 1 of the specification](../specs/rime-wider.md#3-parameters), whose key for 7 of 10 the last row takes. The integer lnMZ is $`Z`$ times the column $`\ln M`$, and off is $`-\lceil 2^{30}\Omega\rceil`$ for the column $`\Omega`$.

**Table 1.** The rows.

| $`T`$ of $`N`$, $`f`$ | groups | piece variance | noise variance; weights | $`D`$ | $`V/10^5`$; hid; $`K`$ | $`\ln M`$ | nom/10<sup>11</sup>; $`\chi`$; $`\Omega`$; nb |
|-|-|-|-|-|-|-|-|
| 3 of 5, 1 | none | 12,992,277; 516,007 | | 6,144 | 1,280; 20,020; 3 | 0.3030 | 1,718; 36; 36.59; 18 |
| 5 of 7, 2 | pairs | 6,610,000; 262,526 | 218,786,090; 8,689,399; 75,611; 47,347 | 6,144 | 860; 21,401; 5 | 0.3120 | 1,190; 36; 36.90; 18 |
| 7 of 10, 3 | triples | 8,738,330; 347,056 | 28,620,558; 1,136,706; 231,694; 112,516; 77,813 | 12,288 | 665; 22,465; 10 | 0.3210 | 3,604; 34; 36.85; 19 |

Each row meets (C1) to (C4) and keeps $`\varrho^2 \ge 1`$ in both parts, with $`\kappa \ge 395`$ steps and $`\Lambda_{\rm emb} \lt 2^{-101}`$. At $`a = 4096`$ and $`Q_s = 2^{64}`$ each has $`\Lambda \le 1{,}635`$ and $`\Lambda_{\rm s} \lt 0.001`$. So the factor $`e^{\Lambda/a}`$ costs under 0.58 bit, as in Rime, and the released win under 2.6 bits on SelfTargetMSIS.<sup>[computed](../code/calc/variants/rime_wider_own_test.py)</sup>

**Table 2.** Terms and prices. The terms are computed. The attempts, bytes and rounds are estimated by a model of sessions that returns the measured bytes of the specified rows for 7 and 9 signers within 3%.<sup>[computed and estimated](../code/calc/variants/rime_wider_own_test.py)</sup> On a toy that plays the test in exact integers into a stock verifier (unmodified FIPS 204), the three rows send 12.9, 20.0 and 35.3 kB.<sup>[measured](../code/calc/variants/rime_wider_own_test.py)</sup>

| $`T`$ of $`N`$, $`f`$ | $`\log_2 Z`$; $`n_D`$; $`n_c`$ | $`M`$; $`\nu_{\max}`$ | $`-\log_2`$ of $`\epsilon_{\rm clip}`$; $`\Gamma_{\rm flag}`$; $`\Gamma_{\rm rel}`$; $`\bar{G}`$ | $`\Lambda`$ | attempts; kB; rounds after the message |
|-|-|-|-|-|-|
| 3 of 5, 1 | 58.1; 26; 65 | 1.354; 0.0403 | 51.9; 79.3; 40.0; 55.6 | 1,614 | 2.5; 13; 3.9 |
| 5 of 7, 2 | 57.5; 26; 64 | 1.366; 0.0411 | 52.6; 80.8; 40.7; 56.4 | 1,516 | 5.1; 20; 4.5 |
| 7 of 10, 3 | 59.2; 28; 66 | 1.379; 0.0413 | 54.2; 84.0; 42.4; 57.3 | 1,493 | 10.8; 37; 4.9 |

A smaller $`K`$ with $`2K + 3 \gt T`$ lowers each term. At $`K = 2`$ the first row sends 11 kB in 4.8 rounds.<sup>[estimated](../code/calc/variants/rime_wider_own_test.py)</sup>

## 5. Limits

How wide the integers are matters on larger rows. A test that looks at only 64 bits of e accepts with certainty at $`\mathrm{e} = 2^{64}`$, though the true chance there is $`e^{-2^{64}/Z}`$; nonces hit this value once $`Z`$ is above about $`2^{65}`$, as is the case from 13 of 19 onward: with $`D = 2^{10}L`$ and the $`L`$ and $`V`$ of [the specification's Table 2](../specs/rime-wider.md#3-parameters), $`Z`$ is $`2^{63.5}`$ at 9 of 13 and $`2^{68.7}`$ at 13 of 19. [Section 8 of the ramp's proof](rime-wider.md#8-forms-with-no-code-inputs) traces what goes wrong without $`n_D`$: from $`\min(g, T) = 17`$ onward the check lets through each rest in range (at the numbers of 3 of 10, scaled), and at $`Z = 2^{251}`$ the thresholds are far from correct.

The steps a party runs never test (C1) to (C3) or the size of $`\Lambda`$, so a different row needs constants fitted to it, and the caller is answerable for them, as Table A records. The three rows of section 4 have $`f \lt T/2`$. With one more corrupt party, [Lemma 3 of the ramp's proof](rime-wider.md#45-what-the-estimates-show) gives $`\varrho^2`$ = 0.25, 0.43 and 0.54 at their variances, so a row for $`f \ge T/2`$ needs wider pieces or noises, and the figures of section 4 do not carry over.<sup>[computed](../code/calc/terms/rime_wider.py)</sup> At $`f = T - 1`$ the computed rows for Lemma S are those of [the group estimates](rime-wider-groups.md#2-the-theorem).

This form has no implementation, and no specification or crate lists these rows. Building it would take integers of $`n_c`$ bits and more on secrets, in constant time, and would fall under the duties of [section 8 of the specification](../specs/rime-wider.md#8-what-the-caller-must-ensure).

The masks do nothing for the test. Each honest signer bears the cost of its release, so at 7 of 10 the form sends 37 kB,<sup>[estimated](../code/calc/variants/rime_wider_own_test.py)</sup> while [a certified table](rime-wider-tables.md#1-the-result) sends 25.<sup>[measured](../benchmarks/designs/rime-majority.md#t7-n10-f3)</sup>

On a toy, some key generations do not pass the check: 5 of 1,000, 5 of 400 and 4 of 250 on these rows.<sup>[measured](../code/calc/variants/rime_wider_own_test.py)</sup> Each failure goes into $`R`$.

The keys are the output of key generation on one description. With the oracle as $`F`$, [the file on dealt keys](rime-wider-dealt.md#3-proof-of-theorem-1) moves the static, the quantum and the adaptive bound to a key from an honest dealer, which the group publishes only after all parties have reported that it loads, with deals for views and terms of its own that are paid once.

## Credit

[Rime's proof](rime.md#6-the-hops) is the source of the test, its thresholds and the hops of Lemma S, and [the ramp's proof](rime-wider.md#4-the-ramp-model-key-generation-and-what-the-estimates-show) of the ramp key, its game and its key generation. Rime is shaped like [*Mithril*](../references.md#mithril), which follows up the preprint of Borin, Celi, del Pino, Espitau, Niot and Prest ([ePrint 2025/1166](https://eprint.iacr.org/2025/1166), 2025) and divides the rejection test among the signers for the stock verifier. The present file keeps to that shape down to the smallest honest sets.
