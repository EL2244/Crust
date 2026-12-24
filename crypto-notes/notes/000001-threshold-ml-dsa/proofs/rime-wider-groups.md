# Rime with group estimates: the security proof

Rime with group estimates is unforgeable on the four rows of [its specification](../specs/rime-wider.md#10-rime-with-group-estimates), and this file contains the proof. Theorem 1 is stated for keys from key generation, static corruption of up to $`T - 1`$ parties and classical queries. At its core it is a reduction to grid MLWE and to SelfTargetMSIS, with the terms from the ramp resting on the premises of section 1. [Lemma E4](rime-variants.md#5-estimates-of-the-share) converts grid MLWE into MLWE with continuous errors. In [Rime's Corollary 1](rime.md#4-the-theorems), SelfTargetMSIS gives way to forgery of ML-DSA-65 as standardised and to its own MLWE instance. In Theorem 2 the bound reaches quantum queries, adaptive corruption and bound sessions under state reset or cloning.

The proof is the ramp's argument for the key and Lemma S for signing, plus one new step. When groups hold estimates of the share, the width left to the hidden piece depends on which $`T - 1`$ parties are corrupt, and the more draws miss a set, the narrower the piece at that set. The grid step of section 4 applies the premise at $`\sigma_0`$, the same width for every set, and puts the difference into a gap that depends on the set.

The game, the notation and the table of games (Table 1 there) come from [the ramp's proof](rime-wider.md) ("the ramp"), with the changes of section 1, and the background needed here is in its sections 1, 2, 4 and 5. Lemmas E1 and E2 on [estimates of the share](rime-variants.md#5-estimates-of-the-share) enter too, as does [Lemma S](rime-wider-own-test.md#2-signing-with-rimes-test-on-a-rest) on signing with Rime's test.

## 1. Model and premises

The game is that of [section 4.4 of the ramp](rime-wider.md#44-the-game), with any set $`C`$ of $`f \le T - 1`$ corrupt parties, integer pieces, no fraction, and the test and key check of section 10 of the specification. Fix a set $`C^\ast \supseteq C`$ of $`T - 1`$ parties. Its piece is $`\mathbf{s}_\ast`$, and $`n^\ast`$ draws of the list of groups miss it. The *hidden draws* are $`\mathbf{s}_\ast`$ and the noises of these draws, and the *bare estimates* are $`\hat{\mathbf{g}}_j = \mathbf{s}_\ast + \pmb{\zeta}_j`$. In each part of a vector, $`\sigma_p^2`$ and $`\sigma_G^2`$ are the variances of a piece and of a noise, $`\rho = (7.2, 1.475)`$, $`\sigma_0^2 = \rho^2 - 2^{-10}`$, and $`\vartheta`$ is that of Lemma E2. An exact draw and a biased coin count as one step, as in [Rime's model](rime.md#3-the-model). The oracle serves as $`F`$, as specified, so $`\varepsilon_{\rm run} = Q_h2^{-256}`$. The list of groups is a constant of the row. Games and solvers answer SHAKE256 on the 24 bytes that draw it with the true stream, and no input of $`\mathit{tr}`$, $`\mu`$, a challenge, SampleInBall, ML-KEM or ML-DSA has this length.

A row must meet three premises.

- **P1, sizes.** $`2 \le T \lt N`$, each set of $`T - 1`$ parties indexes one piece, and each group has at most $`N - T + 1`$ parties.
- **P2, widths.** $`1/\sigma_p^2 + N_G/\sigma_G^2 \le 1/\rho^2`$ in both parts, where $`N_G`$ is the largest $`n^\ast`$ over all sets of $`T - 1`$ parties. This is [Lemma 1 (c) of the ramp](rime-wider.md#2-the-hidden-piece-under-group-estimates). Further $`\vartheta(W_G) \lt 1`$ and $`\vartheta(\sigma_p^2 - \sigma_0^2) \lt 1`$, for the $`W_G`$ of section 4.
- **P3, the test.** The row meets [conditions (C1) to (C4)](rime-wider-own-test.md#1-the-form-and-the-theorem) of Lemma S at the scale $`D = L`$ of the specification and $`Z \lt 2^{46}`$, and the integers fit their words: on outputs of Sample a scaled share lies under $`2^{28}`$, and on vectors in the range nb the integer e of Accept, gram and 64 un[j] of KeyCheck lie under $`2^{63}`$, and both sides of its last test under $`2^{127}`$. So the test with 64 coins and the check are those of Lemmas T and K there.

The problems are [grid MLWE](rime-variants.md#5-estimates-of-the-share) at the widths $`\sigma_0`$ (rung 3), SelfTargetMSIS, and, for the terms that come from the ramp, ML-KEM-1024 and ML-DSA-87 as in [section 5.6 of the ramp](rime-wider.md#56-the-premises-and-their-rungs), which MSIS joins for the strong win.

## 2. The theorem

**Theorem 1.** Under P1 to P3,

```math
\Pr[\text{win}] \le \varepsilon_{\rm once} + Q_h2^{-425} + R\Big(\varepsilon_{\rm run} + \varepsilon_A + \varepsilon_1 + e^{\Lambda_{\rm s}}\varepsilon_{\rm core}^{\,1 - 2^{-14}}\Big),
\qquad
\varepsilon_{\rm core} = \varepsilon_2 + e^{\Lambda/a}\Big(e_{\rm s}^{(T+2)Q_a}e^{\Lambda_{\rm grid}}\big(\mathsf{Adv}_{\rm grid} + \varepsilon_{\rm map} + \varepsilon_3 + Y\big)\Big)^{1 - 1/a_0} .
```

Here $`a = 4096`$, $`a_0 = 4080`$, and $`\Lambda`$ is that of Lemma S at $`h_{\min} = 1`$ and $`h_{\max} = T`$. For the weak and the bound win $`Y = \mathsf{Adv}_{\rm ST}`$, and for the released win $`Y = 2^{-219} + (1 + e_{\rm s}^2/(M - 1))(\mathsf{Adv}_{\rm ST} + 2701\,Q_ae_{\rm s}2^{-6095})`$. Lemma 2 gives $`\Lambda_{\rm grid}`$ and $`\varepsilon_{\rm map}`$, and

```math
\Lambda_{\rm s} = (TQ_a + 1 + N_G)\big(2816 \cdot 2^{-92.43} + 2^{-118.1}\big) + \Big(4T^2Q_s \cdot 1280 + \tbinom{N}{2}1536\Big)2^{-105.1} .
```

All other terms are those of Table 1 of the ramp, where the hidden seeds are those of all sets that contain $`C`$ and the hidden keys of groups those of all groups that miss $`C`$. The strong win adds $`R(Q_h2^{-256} + \mathsf{Adv}_{\rm MSIS})`$ to the released bound. Each reduction runs the adversary once, does the honest parties' work, and adds at most 2,701 trials for each attempt and $`2816 \cdot 4096\,(N_G + 2) + 2816`$ draws for the key.<sup>[proof](#5-proof-of-theorem-1)</sup>

The *bound* win is that of [the file on adaptive corruption](rime-wider-adaptive.md#2-the-game). [Lemma E4](rime-variants.md#5-estimates-of-the-share) moves the ending from grid MLWE to MLWE with continuous errors at the variances $`\rho^2 - 2^{-9}`$. Its printed form adds $`2^{-99}`$, so we take the form by ratios of masses that follows its proof, which the exact draws of section 1 allow. The game with the capped map of Lemma 2 is one test on grid MLWE, so the inner sum becomes $`(1 + 2^{-14})(\mathsf{Adv}_{\rm cont} + \varepsilon_{\rm map} + \varepsilon_3 + Y)`$, with no further term and a loss under $`10^{-4}`$ bit.<sup>[computed](../code/calc/terms/rime_wider.py)</sup> [Rime's Corollary 1](rime.md#4-the-theorems) replaces $`\mathsf{Adv}_{\rm ST}`$ by forgery of stock ML-DSA-65, its own MLWE instance and $`Q_h2^{-254}`$.

| $`T`$ of $`N`$ | draws; $`n^\ast`$ | $`M`$; $`K`$ | $`\log_2 Z`$; largest $`\log_2\lvert\mathrm{e}\rvert`$ | $`\nu_{\max}`$ | $`\Lambda`$ | $`\Lambda_{\rm s}`$ | bits lost: grid MLWE; ST, released |
|-|-|-|-|-|-|-|-|
| 3 of 10 | 252; 56 | 1.702; 11 | 38.4; 49.8 | 0.0685 | 1,617 | 0.0003 | 0.63; 1.91 |
| 3 of 25 | 1,725; 405 to 502 | 1.901; 16 | 38.5; 50.9 | 0.0822 | 1,629 | 0.0004 | 0.64; 1.71 |
| 3 of 64 | 3,906; 850 to 1,059 | 2.032; 19 | 38.5; 50.9 | 0.0892 | 1,628 | 0.0005 | 0.64; 1.61 |
| 5 of 25 | 29,516; 4,022 to 4,508 | 2.374; 210 | 44.5; 56.9 | 0.1046 | 1,619 | 0.0082 | 0.65; 1.43 |

**Table 1.** The four rows meet P1 to P3. The figures from e on are upper bounds at $`Q_s = 2^{64}`$, and bits lost are read at $`R = 1`$ and an advantage of $`2^{-192}`$. On all four $`\Lambda_{\rm grid} \le 2^{-49}`$, $`\varepsilon_{\rm map} \le 2^{-470}`$ and $`e_{\rm s}^{(T+2)Q_a} \lt 1 + 2^{-34}`$.<sup>[computed](../code/calc/variants/rime_wider_groups_terms.py)</sup>

How often a key passes its checks has no effect on the bound, since each key that fails consumes one of the $`R`$ numbered views.

## 3. The key

**Lemma 1 (the key).** Take Game 3 of the ramp on the guessed view, with the exact draws and uniform masks of Game 6.
- (a) The hidden draws are independent discrete Gaussians, equal at all their holders and independent of $`\mathbf{A}`$, of all other pieces and noises, and of all keys.
- (b) $`\mathbf{t} = \bar{\mathbf{A}}\mathbf{s}_\ast + \mathbf{t}'`$ modulo $`q`$, where the game knows $`\mathbf{t}'`$ before the first honest opening and forms it with no read of the hidden draws but the bare estimates.
- (c) The key of each honest party and of each honest pair is uniform and unseen, and both ends of a pair hold the same key.
- (d) For each signer set $`S`$ the honest rests sum to $`\mathbf{s}_\ast + \mathbf{o}_S`$. The game forms $`\mathbf{o}_S`$ and each $`\mathbf{x}_i - \mathbf{r}_i`$ from the bare estimates and from values that (a) makes independent of the hidden draws.

Part (c) holds from Game 2 on. Outside signing and the key checks the game reads the hidden draws only through the bare estimates and $`\mathbf{t}_\ast = \bar{\mathbf{A}}\mathbf{s}_\ast`$.<sup>proof</sup>

*Proof.* [Lemmas 6 and 8 of the ramp](rime-wider.md#51-one-view-and-commitments-before-openings) read signatures, digests, coins and the order of steps, and neither $`f`$ nor the grid. So they hold, and with them Games 1 to 3. A seed is hidden in Game 2 if its set contains $`C`$: its holders and its dealer are honest, and it travels only under pads of honest pairs. An honest party or pair misses some set of $`T - 1`$ parties that contains $`C`$, since $`N - 2 \ge T - 1`$, and so does a group that misses $`C`$, by P1. So each of their keys hashes a hidden seed.

(a) This is Lemma 1 (a) of the ramp, with Game 6. The game is given $`\mathbf{A}`$, and all other pieces and noises read the oracle at other inputs, since an input names its place. (c) The two keys are outputs at inputs that hold a hidden seed and name the party or the pair, and Game 2 stops at a query that holds such a seed or key. Both ends hash equal seeds, by (V3) and Game 1.

(b) Take [Lemma 7 of the ramp](rime-wider.md#51-one-view-and-commitments-before-openings) with an empty fraction. Parts (a) and (b) there stand, since $`N - f \ge 2`$ honest parties mask their images among themselves. An honest party deals $`\mathbf{s}_\ast`$. So the openings sum to $`\bar{\mathbf{A}}\mathbf{s}_\ast`$, the images of the other pieces that honest parties deal, masks with corrupt parties, and the corrupt openings, which the game reads from their commitments. Before that moment the coalition sees pads, digests, padded values and estimates. The first three are independent of all pieces. An estimate of a draw that misses $`C^\ast`$ is a bare estimate plus other pieces, and any other estimate holds no hidden draw.

(d) The holders of $`\mathbf{s}_\ast`$ in $`S`$ are $`S \setminus C^\ast`$, a nonempty set of honest parties, so the honest shares carry it with weight one. A scaled rest is the scaled share less an integer vector that Load forms from the party's own estimates and from weights. The weights are an output of a program on the row alone, and the proof asks nothing of their values: the game runs the same program, and rounding in floating point or a value cut to 64 bits leaves this vector a function of the estimates. By P3 a scaled share lies under $`2^{28}`$, so a difference that leaves 64 bits fails the range of the key check, and the games may form it over the integers from the start. A party forms the means of its pieces once, at Load, so Flag reads the rest that the key check read. $`\square`$

## 4. The grid step at each set

Lemma E2 sets the width of the premise by the width that the piece keeps. This width depends on $`C^\ast`$, so we let the gap take the difference. Put $`1/\sigma_\ast^2 = 1/\sigma_p^2 + n^\ast/\sigma_G^2`$ and $`\sigma_{\rm gap}^2 = \sigma_\ast^2 - \sigma_0^2`$. By P2, $`\rho^2 \le \sigma_\ast^2 \le \sigma_p^2`$, so $`\sigma_{\rm gap}^2 \ge 2^{-10}`$. In each part let

```math
\frac{1}{W_G} = \frac{1}{\sigma_G^2} + \frac{1}{\sigma_G^4}\max\Big(2^{10}\rho^4, \frac{\sigma_p^4}{\sigma_p^2 - \sigma_0^2}\Big), \qquad
\kappa_{\rm grid} = \frac{\big(1 + \vartheta(64^2\sigma_0^2)\big)\big(1 + \vartheta(\rho^2)\big)\big(1 + \vartheta(\sigma_p^2 - \sigma_0^2)\big)\big(1 + \vartheta(W_G)\big)^{N_G}}{\big(1 - \vartheta(\rho^2)\big)\big(1 - \vartheta(4\sigma_0^2/\rho^2)\big)},
```

```math
\pi_{\rm map} = \frac{1 - \vartheta(\sigma_p^2 - \sigma_0^2)}{1 + \vartheta(2^{-10})} \cdot \frac{1 - \vartheta(\rho^2)}{1 + \vartheta(\rho^2)}\Big(\frac{1 - \vartheta(W_G)}{1 + \vartheta(W_G)}\Big)^{N_G} .
```

Let $`e^{\Lambda_{\rm grid}}`$ be the product of $`\kappa_{\rm grid}`$ over the 2,816 coefficients, and $`\varepsilon_{\rm map}`$ the sum of $`(1 - \pi_{\rm map})^{4096}`$ over them.

**Lemma 2 (the grid step).** Let a game take a uniform $`\mathbf{A}`$, make the hidden draws exactly and independently of $`\mathbf{A}`$, and read them only through the bare estimates and $`\mathbf{t}_\ast`$. For each $`C^\ast`$ and each event $`E`$ that the game can test, $`\Pr[E] \le e^{\Lambda_{\rm grid}}(\mathsf{Adv}_{\rm grid} + \varepsilon_{\rm map} + \Pr'[E])`$. In $`\Pr'`$ the estimates come from a sampler that reads neither $`\mathbf{A}`$ nor $`\mathbf{t}_\ast`$, and $`\mathbf{t}_\ast`$ is uniform and independent of all else.<sup>proof</sup>

*Proof.* Lemma 1 (b) of the ramp is Lemma E1 with $`\iota = 1`$: the centre is $`s_{\rm c} = \varrho\sum_j\hat{g}_j = \varrho\sum_j\zeta_j + \varrho_ps`$, with $`\varrho = \sigma_\ast^2/\sigma_G^2`$ and $`\varrho_p = n^\ast\varrho = 1 - \sigma_\ast^2/\sigma_p^2`$. Take the map of Lemma E2 at this $`\sigma_{\rm gap}`$. The four steps of its proof read the gap only through $`\sigma_0^2 + \sigma_{\rm gap}^2 = \sigma_\ast^2`$, so its factor holds, and we bound each term over all $`n^\ast \le N_G`$. The function $`\vartheta`$ decreases.

1. $`\sigma_\ast^2 \ge \rho^2`$, and $`64^2\sigma_0^2\sigma_{\rm gap}^2/\sigma_\ast^2 = 64^2\sigma_0^2(1 - \sigma_0^2/\sigma_\ast^2)`$ grows with $`\sigma_\ast^2`$ from $`4\sigma_0^2/\rho^2`$. This gives the denominator.
2. The last sum has the variance $`\sigma_{\rm gap}^2 + \sigma_p^2 - \sigma_\ast^2 = \sigma_p^2 - \sigma_0^2`$ at each set.
3. For a noise, $`1/W_m \le 1/\sigma_G^2 + \varrho^2/\sigma_{\rm gap}^2`$. The function $`x^2/(x - \sigma_0^2)`$ is convex for $`x \gt \sigma_0^2`$, so on $`[\rho^2, \sigma_p^2]`$ it is largest at an end, and $`W_m \ge W_G`$.
4. For the piece, $`V_{m-1} = \sigma_{\rm gap}^2 + n^\ast\varrho^2\sigma_G^2 = \sigma_{\rm gap}^2 + \varrho_p\sigma_\ast^2`$. So $`1/W_m = 1/\sigma_p^2 + \varrho_p^2/V_{m-1} \le 1/\sigma_p^2 + \varrho_p/\sigma_\ast^2 = 1/\sigma_\ast^2`$, and $`W_m \ge \sigma_\ast^2 \ge \rho^2`$.

*The sampler.* For one coefficient put $`\mathsf{s}(x) = \sum_{y \in \mathbb{Z}}e^{-(y - x)^2/2\sigma_{\rm gap}^2}`$. By Poisson summation $`\mathsf{s}(x) \le \mathsf{s}(0) = \sqrt{2\pi}\,\sigma_{\rm gap}(1 + \vartheta(\sigma_{\rm gap}^2))`$. A trial draws the piece and the $`n^\ast`$ noises, and accepts with chance $`\mathsf{s}(x_{\rm fr} + s_{\rm c})/\mathsf{s}(0)`$. The sampler keeps the estimates of the first trial that accepts and then draws $`y`$ around $`x_{\rm fr} + s_{\rm c}`$, which gives the weight of the map. A trial accepts with chance $`\mathcal{Z}(x_{\rm fr})/(1 + \vartheta(\sigma_{\rm gap}^2))`$. Read step 3 of Lemma E2 downward: a sum over a variable of variance $`\sigma_m^2 \ge W_m`$ keeps at least $`(1 - \vartheta(W_m))/(1 + \vartheta(W_m))`$, with its normaliser. So this chance is at least $`\pi_{\rm map}`$, and a cap of 4,096 trials moves the output by at most $`\varepsilon_{\rm map}`$ on each instance.

*The hop.* For each $`\mathbf{A}`$ the masses of the hidden piece with its bare estimates are at most $`e^{\Lambda_{\rm grid}}`$ times those of the map on a real instance, and the game draws all else by the same code. The capped map reads the last entry of the instance only to form $`\mathbf{t}_\ast`$. It turns the game into a distinguisher, and on a uniform last entry into $`\Pr'`$. $`\square`$

Consider groups of several sizes, where each size comes with its noise width. Step 3 then holds class by class and step 4 holds as before, so the powers of $`N_G`$ become products over the classes. The gap must depend on the set. Under the worst set's gap, $`2^{-10}`$, the map assigns the piece the variance $`\rho^2`$. That is less than what the piece keeps at a set missed by fewer draws, and in the tails the ratio is not bounded by any factor. [The program that computes Table 1](../code/calc/variants/rime_wider_groups_terms.py) additionally checks Lemma 2 on a toy instance.

## 5. Proof of Theorem 1

First stop at a call of SampleInBall at a 48-byte input with a short stream, which costs $`Q_h2^{-425}`$. *Games 1 to 3* are those of [section 5.5 of the ramp](rime-wider.md#55-the-hops), by the proof of Lemma 1. After the guess drop this stop, and let honest code read an uncapped stream under the key of the guessed view, which only adds wins. [Load](../specs/rime-wider.md#6-key-generation) refuses a record if a polynomial of ExpandA needs more than 336 candidates. So an abort at the numbering on such a short stream loses no win, and the event is independent of $`\mathbf{A}`$.

*Games 4 to 10* are Lemma S. Let its public part hold the bare estimates, all pieces and noises other than the hidden draws, and $`\mathbf{t}'`$, and put $`\mathbf{s}^\circ = \mathbf{s}_\ast`$. Game 3 and Lemma 1 (c) give (K1). The abort of Game 3 at a failed draw or key check of an honest party comes before any binding, which gives (K2). Lemma 1 (b) and (d) give (K3), which Lemma S reads from Game 6 on, with 1 to $`T`$ honest signers in a set. By Lemma 1 (b) the vector $`\mathbf{t}'`$ is fixed before the first honest opening, the first step that reads $`\mathbf{t}_\ast`$, which is (K4). Game 6 makes exact at most $`TQ_a`$ nonces and the $`1 + n^\ast`$ hidden draws, each from one call of Sample, and makes uniform the masks of responses and of images between honest parties, which is $`\Lambda_{\rm s}`$ by the figures of [Rime's Appendix C](rime.md#appendix-c-tests-samplers-and-tables).

The specified Flag also draws the pads of scores, which Rime's test does not read, and aborts at a failed draw. Lemma S admits this. Such a Flag sends no bit, so the variable $`W`$ of Game 9 still bounds each release, and the flip takes this signer as one that sent no Flag.

*Game 11.* After Game 10 the checks are gone, so the game meets the premise of Lemma 2. It runs the map when the view gets its number, hands out estimates from then on, and takes $`\mathbf{t}_\ast`$ at the first honest opening. The factor $`e^{\Lambda_{\rm grid}}`$ is at least 1, so it may multiply $`\varepsilon_3`$ too.

*The end.* In $`\Pr'`$ the vector $`\mathbf{t}'`$ is fixed before the uniform $`\mathbf{t}_\ast`$ shows, so $`\mathbf{t}`$ is uniform and independent of $`\mathbf{A}`$ and of the public part. A solver for SelfTargetMSIS draws the fractions itself, runs the capped map for the estimates and puts $`\mathbf{t}_\ast = \mathbf{t} - \mathbf{t}'`$. So the last part of Lemma S gives $`Y`$. Each input that the game sets or tries holds the $`\mu`$ of a session that all honest signers bound, so a bound win takes the $`Y`$ of the weak win. For two signatures on one challenge input the solver of [Rime's Theorem 2](rime.md#67-the-strong-form) guesses the view, plants $`\mathbf{A}`$ and plays all parties on real secrets. $`\square`$

## 6. Quantum queries, adaptive corruption and cloned state

The theorems that lift Theorem 2 of the ramp read it through key generation, the session and $`\varepsilon_{\rm core}`$, so we list the steps that differ. All parts take P1 to P3, and the letters $`Q`$, $`D`$, $`n`$ and $`\varepsilon_{\rm rp}`$ of Theorem QW. Against quantum queries ML-DSA-87 and ML-KEM-1024 are fixed functions, apart from the paragraph on shared oracles. Parts (c) and (d) also take that all processes of a party run one program, as [the specification](../specs/rime-wider.md#bound-sessions) asks, so that they form the same weights and the same rests. Let $`\varepsilon^{\rm Q}_{\rm core}`$ be $`\varepsilon_{\rm core}`$ of Theorem 1 with $`\varepsilon_{\rm rp}`$ for $`\varepsilon_2`$ and for the term $`2701\,Q_ae_{\rm s}2^{-6095}`$. Put $`\varepsilon_{\rm short} = Q_h2^{-425}`$ for classical queries, and $`(2\sqrt{DQ} + \sqrt{n})^22^{-425}`$ for quantum queries.

**Theorem 2.** Each of these bounds holds for group estimates, with $`\varepsilon_{\rm short}`$ added to the terms that are paid once, with $`\varepsilon_{\rm core}`$ or $`\varepsilon^{\rm Q}_{\rm core}`$ for the core of the ramp, and with $`\Lambda_{\rm s}`$ of Theorem 1.<sup>proof</sup>
- (a) *Quantum queries:* [Theorem QW](rime-quantum.md#9-wider-rime-the-ramp-and-group-estimates), with its strong form, its ending at stock ML-DSA and its form for a bare commitment, and [Theorems 1 to 3 on openings](rime-wider-quantum.md), of which Theorem 2 asks $`N - f \ge T`$ and Theorem 3 a fixed bound on each loop of honest code.
- (b) *Adaptive corruption:* [Theorem 1 on the guess](rime-wider-adaptive.md#3-the-guess) at $`f = T - 1`$, for classical and quantum queries.
- (c) *Bound sessions:* [Theorem 3 on state reset or cloning](resets-glaze.md#32-the-game-and-the-theorem), with $`KT^2Q_s`$ masks for $`4T^2Q_s`$.
- (d) *Bound sessions, lifted:* [Theorems 1 and 2 of their lift](resets-lift-ramp.md#2-the-theorems), with the padded opening and the masks of (c), where Theorem 2 is read at $`f = T - 1`$ and needs neither $`n_{\rm rel}`$ nor the term $`2^{-460}`$.

*Proof.* The rule [Search](quantum-lift.md#52-hide-and-search) prices a logged call at a short stream, which gives the quantum $`\varepsilon_{\rm short}`$. As in section 5, each part aborts after its guess on a short stream of ExpandA, and only sessions under the key of the guessed view read an uncapped stream of SampleInBall. They start after the window of Theorem 3 on openings. The stream behind the unused pads is a private entry after step 5 of Theorem QW, and it has one verdict for each token and session.

(a) Steps 1 to 8 of Theorem QW act on labels and messages, with the pieces of all sets that contain $`C`$ as the hidden ones. After them the hidden draws, nonces, masks and coins come from private entries. In step 9 let $`\mathbf{K}_h`$ sum the pieces other than $`\mathbf{s}_\ast`$ that honest parties deal. The honest openings show $`\mathbf{t}_h = \mathbf{t}_\ast + \bar{\mathbf{A}}\mathbf{K}_h`$, so the solver for grid MLWE reads no corrupt opening before it shows. Step 10 is [steps 12 to 15 of the lift for Rime](resets-lift-rime.md#4-one-key), on the rest, in the reading of its Corollary 3. The values that step 13 writes are coins of the game, which is what the mean over challenges in Lemma S asks of new inputs, and a bit on a session that never completes pays the worst challenge. Games 6, 7, 9 and 10, the flip and Lemma 2 compare masses of draws of the game, so they hold against the shadow, and the map is classical code that calls no oracle.

In step 11, $`\mathbf{t}_h`$ is uniform and independent of the estimates, and $`\mathbf{t}`$ is $`\mathbf{t}_h`$ plus a vector that the game reads off view_5. So the solver takes $`\mathbf{t}`$ at the start and solves for $`\mathbf{t}_h`$. Step 11′ and Theorems 1 and 3 on openings change only how this vector is read. With opened points the game knows all pieces but $`\mathbf{s}_\ast`$, so the polynomial follows from $`\mathbf{t}`$.

(b) Parts (a) and (b) there use the static bound as a black box, at sets of at most $`T - 1`$ parties. Part (c) pads $`C`$ to $`T - 1`$ parties without two given ones, which $`N \gt T`$ allows. The event Twin reads commitments and Reveals and is paid before Game 8, so it does not read the test.

(c) Games 1 to 3 and Lemma R1 there read no test, and Lemma 1 holds on the one complete view of each step. Let a list have $`h`$ honest signers. If $`h \ge 2`$, a reply to Reveal lies under the cover of each honest co-signer, so it is uniform until its session is complete. If $`h = 1`$, the key is covered only if this signer is good. It binds one session, which is complete at its binding. In both cases all honest seeds of a session open at its completion, a list has one complete session, and Flag runs on no other. So a nonce meets one challenge and one string of coins, and at the completion the images, the eight values of each attempt and the coins are new, after $`\mu`$, $`S`$, the digests and the sum are fixed. Game 9 of Lemma S prices each attempt of a complete session at which all honest coins are 1, answered or not, so further responses of cloned states add masks alone. The flip reads *unsent* over all processes of a party.

(d) For static corruption items 1 to 5 of section 3 there stand, with no honest gate where $`h = 1`$, and item 6 takes steps 9 to 11 from (a), with steps 12 to 15 in the reading of Theorem 1 of the lift for Rime, and the completions from (c). Under adaptive corruption section 4 there asks that the key of a group with no corrupted member hashes a hidden seed, which P1 gives while fewer than $`T`$ parties are corrupted. In section 5 there let $`C^\ast`$ contain the guessed set from the start, and let $`H`$ hold the parties outside the guessed set. Each signer set has a member of $`H`$. Key generation and completions go as there. A label closes only on the session that completed first and alone on its list, where the game drew the images of $`H`$ and wrote the inputs, and a closing needs the bits 1 of all signers in $`H`$. Game 9 of Lemma S prices these attempts, with $`H`$ for the honest parties, so no cap on releases enters. $`\square`$

*Shared oracles.* The part of (a) on Theorem QW also holds in the model of [Theorem 1 on shared oracles](rime-carried.md#1-shared-oracles), whose items we cite. Steps 1 to 8 of Theorem QW are those of the ramp, on other sets of hidden pieces. The stop at a short stream of SampleInBall comes first, in the real game, where Search counts inner calls in $`n`$. The abort at a short stream of ExpandA comes after the guess, so after the solvers of item 2. It reads whole streams at $`\rho^\ast`$, which stay uniform among those that give a uniform $`\mathbf{A}`$ within the cap, so item 3 holds. The map from the grid calls no oracle. The solvers for grid MLWE, SelfTargetMSIS and MSIS and the forger of stock ML-DSA hold the seeds, rnd and coins of both standards as values of their game. They make all inner calls themselves and answer them as in items 3 and 4, and step 10 is steps 12 to 15 of the lift. Step 11′ acts under a label of cSHAKE256 (item 1).<sup>proof</sup>

A list with $`T - 1`$ signers that are corrupted before it ends bears no second holder of the offer or state of its last signer.

## 7. Limits

- *Parameter rows.* Table 1 is computed for the four rows of the specification. A row outside it must meet P1 to P3 at that row's numbers, and its parties and verifiers must read and test their inputs as [Tables A to C of the ramp](rime-wider.md#8-forms-with-no-code-inputs) say. When $`\sigma_p^2 - \sigma_0^2`$ or $`W_G`$ is well below 1, the grid step is vacuous. This happens for a piece whose variance is little more than $`\rho^2`$ or for few narrow noises.
- *Noises drawn once.* More noises on a group mean a larger $`N_G`$. For this reason [the specification](../specs/rime-wider.md#8-what-the-caller-must-ensure) requires that, at each Load, the builds that all parties run form one list of groups and one noise for each draw.
- *Keys.* The theorems are about keys made by key generation on one description, where no sum of all pieces is made public. [The file on dealt keys](rime-wider-dealt.md#3-proof-of-theorem-1) also proves the static, quantum and adaptive bounds for a key from an honest dealer, if the key is published only after all parties have reported that it loads, with deals for views and one-time terms of its own. The dealt-keys file's theorem on bound sessions is stated only for the ramp.
- *Machine checking.* Lean [checks](../lean/RimeWider/Statement.lean) the ramp's Lemma 1 (b) and (c) and its Lemma 2, and [the refinement proof of the crate](../lean/ties/Refine/RimeWider/Main.lean#L23 "Refine.RimeWider.Main.widths") covers the first condition of P2 at 3 of 10. The lemmas and theorems in this file have their proofs on paper.
