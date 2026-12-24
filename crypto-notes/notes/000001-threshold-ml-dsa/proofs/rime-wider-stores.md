# Rime on a ramp: what stores above f give

This page works out how many parties' stores suffice to recover a ramp key from its public record. It deals with the ramp's rows and with two rows of [Pingo's key](../specs/pingo.md#4-the-key), and its notation is the one introduced in sections 3 to 6 of [the specification](../specs/rime-wider.md#3-parameters).

A party holds on to its pieces, or their seeds, while the key is in use, so stores read at different times pile up. [Theorem 2 on the ramp](rime-wider.md#5-unforgeability-on-a-ramp) proves unforgeability under static corruption and ends at $`f`$ stores. We take the attacker's side instead and ask how many stores let the key be computed from its public record.

By the theorem in section 3, with all holder sets any 12 stores at 13 of 19 and any 15 at 17 of 25 give the key, except with a chance under 0.3%. On the family of holder sets, stores that together lack no piece hold the key, and stores that lack only one open nearly all keys from a list of guesses. With all holder sets at 17 of 25, fourteen stores are estimated to open half of the ramp's keys, using under $`2^{58}`$ comparisons and petabytes of memory.

These results suppose a dealt key, or else a key whose contributions are all true. Signatures are not available to the attacker, who reads only the stores and the public record. Being an attack, the result is followed through to signing. By Lemma 4, signatures made with the recovered key pass the ML-DSA verifier as it stands, on any nonce that sets 55 hints or fewer.

## 1. Setting

A *store* is what one party keeps of its pieces: their seeds, or the pieces. It lasts as long as the key, so stores that are read at different times add up. Fix a set $`J`$ of stores, and let $`j`$ count the entries of the list of holder sets that miss $`J`$. With all holder sets and $`k`$ stores, $`j = \binom{N-k}{g}`$. Values are integers in steps of $`2^{-10}`$, and a piece has the variances $`v_1`$ and $`v_2`$ in its two parts. The key is dealt, or all contributions to it are true. The attacker reads the stores and the record, which gives $`\mathbf{A}`$, $`\mathbf{t}`$, the numerators $`\mathbf{fr}`$ of the fraction and the public strings under which seeds expand. It reads no estimate and no signature. Chances are over a uniform $`\mathbf{A}`$ and the draws of the pieces. For a key that has passed its checks, divide a chance of failure by the chance to pass.

Let $`\mathbf{p}`$ be the sum of the held pieces and $`\mathbf{x}`$ that of the $`j`$ missing ones, so that $`2^{10}\mathbf{s} = \mathbf{p} + \mathbf{x} - \mathbf{fr}`$. Let $`\mathbf{u}`$ be the residue of $`\mathbf{fr} - \mathbf{p}`$ modulo $`2^{10}`$ in $`[-512, 511]`$. Then $`\mathbf{x} = \mathbf{u} + 2^{10}\mathbf{e}`$ for an integer vector $`\mathbf{e}`$, and $`\mathbf{s} = \mathbf{s}^\circ + \mathbf{e}`$ for the known vector $`\mathbf{s}^\circ = 2^{-10}(\mathbf{p} + \mathbf{u} - \mathbf{fr})`$. So the attacker holds

```math
\mathbf{b} = \mathbf{t} - \bar{\mathbf{A}}\mathbf{s}^\circ = \mathbf{A}\mathbf{e}_1 + \mathbf{e}_2 \bmod q .
```

Call $`\mathbf{e}'`$ *short* if $`\lVert \mathbf{e}'_1 \rVert_\infty \le 64`$ and $`\lVert \mathbf{e}'_2 \rVert_\infty \le 8`$. The attacker *takes* a short candidate with $`\bar{\mathbf{A}}\mathbf{e}' = \mathbf{b}`$.

**Exact draws.** The proofs take pieces as exact discrete Gaussians. For $`m`$ pieces drawn by Sample, Hölder's inequality turns a chance $`P`$ into at most $`(e^{\Lambda}P)^{1 - 2^{-14}}`$, with $`\Lambda = m(2816 \cdot 2^{-92.43} + 2^{-118.1}) \lt 2^{-59}`$ for $`m \le 2^{21}`$, by the divergences of [Rime's Appendix C](rime.md#appendix-c-tests-samplers-and-tables). A centred discrete Gaussian of variance $`v`$ has $`\mathbb{E}e^{\lambda x} \le e^{\lambda^2 v/2}`$, since a shift only lowers its sum over the integers. So on each line of Table 1 with an entry in its fifth or last column, $`\mathbf{e}`$ is short, $`\lVert \mathbf{s}_1 \rVert_\infty \le 4{,}800`$ and $`\lVert \mathbf{s}_2 \rVert_\infty \le 1{,}100`$, but for a chance under $`2^{-200}`$, also for draws by Sample. The lemmas leave this chance out, and that of Lemma 1.<sup>proof; [computed](../code/calc/variants/rime_wider_stores.py)</sup>

## 2. Four lemmas

**Lemma 1 (one candidate).** But for a chance under $`2^{-4999}`$ over $`\mathbf{A}`$, no two short vectors have one image. So a candidate that the attacker takes is $`\mathbf{e}`$, and gives the key.<sup>proof</sup>

*Proof.* A difference $`(\mathbf{d}, \mathbf{w}) \ne 0`$ has coefficients up to 128 and 16, and $`\mathbf{A}\mathbf{d} + \mathbf{w} = 0`$. A nonzero polynomial that vanishes at $`i`$ of the 256 roots modulo $`q`$ has a length of $`q^{i/256}`$ or more (step (ii) on good matrices in [Rime's Appendix C](rime.md#appendix-c-tests-samplers-and-tables)). If $`\mathbf{w} \ne 0`$, one of its polynomials has a length from 1 to 256, so it vanishes at 89 roots at most. At each of the other 167 roots $`\mathbf{d}`$ must be nonzero, and then $`\mathbf{A}\mathbf{d}`$ is uniform on $`\mathbb{F}_q^6`$. A union over all differences gives $`257^{1280}33^{1536}q^{-1002} \lt 2^{-5000}`$. If $`\mathbf{w} = 0`$, a nonzero polynomial of $`\mathbf{d}`$ has a length up to 2,048 and vanishes at 122 roots at most, which gives $`257^{1280}q^{-804} \lt 2^{-8000}`$. $`\square`$

**Lemma 2 (rounding).** Put $`\varepsilon = 2\bar\Phi(511/\sqrt{jv_2})`$, for the upper tail $`\bar\Phi`$ of the standard normal. Six solutions of a linear system over $`R_q`$ hold $`\mathbf{e}`$, except with chance at most $`1.001\big(15(256\varepsilon)^2 + 256/(q-1)\big)`$.<sup>proof</sup>

*Proof.* For each $`r`$ from 1 to 6 leave out row $`r`$ of $`\mathbf{A}`$ and $`\mathbf{b}`$, set the other five polynomials of $`\mathbf{e}'_2`$ to zero, and solve the five equations for $`\mathbf{e}'_1`$. Row $`r`$ then gives the last polynomial. The candidate is $`\mathbf{e}`$ if these five polynomials of $`\mathbf{e}_2`$ vanish and the five rows are invertible.

The mass of a coefficient of $`\mathbf{x}_2`$ at $`a`$ is a sum of products of $`j`$ normal densities, over normalisers of 1 or more. Sum the pieces out one at a time. Each sum has a variance of at least $`v_2/2 \ge 593`$, so by Poisson summation it lies within $`1 + 2^{-16000}`$ of its integral, and the mass is at most $`(1 + 2^{-15000})\varphi_{jv_2}(a)`$. A coefficient of $`\mathbf{e}_2`$ is zero unless $`\lvert a \rvert \ge 512`$. Since $`\varphi(a) \le \int_{a-1}^{a}\varphi`$ for $`a \ge 1`$, this has chance at most $`(1 + 2^{-15000})\varepsilon`$. The six polynomials are independent, so two of them are nonzero with chance at most $`15(256\varepsilon)^2`$, up to this factor squared. If at most one is nonzero, take its row as $`r`$, or row 6 if none is. This choice does not read $`\mathbf{A}`$, and the ring splits into 256 fields, so the other five rows are singular with chance at most $`256/(q-1)`$. At $`P \ge 256/(q-1)`$ the step to Sample and these factors stay under 1.001. $`\square`$

Any 1,280 places of $`\mathbf{e}_2`$ can take the role of the five polynomials. Let the first five rows of $`\mathbf{A}`$ be invertible. Eliminating $`\mathbf{e}_1`$ leaves 256 equations $`\mathbf{H}\mathbf{e}_2 = \mathbf{b}'`$ over $`\mathbb{Z}_q`$. Let $`I`$ hold the 1,280 places with the least $`\lvert u_i \rvert`$. A *guess* on a set of places gives each a value $`a_i \in [-8, 8]`$, and its *weight* is the product of $`\varphi_{jv_2}(u_i + 2^{10}a_i)`$. Its *rank* is the number of guesses on these places with at least this weight. If the weights are scaled to sum to 1 and a guess has the weight $`2^{-\varsigma}`$, its rank is at most $`2^\varsigma`$, and we call $`\varsigma`$ its *surprise*.

**Lemma 3 (ordered guesses).** Let the 256 columns of $`\mathbf{H}`$ outside $`I`$ be independent.
- (a) A list of the $`n`$ heaviest guesses on $`I`$ gives $`\mathbf{e}`$ if $`\mathbf{e}_2`$ on $`I`$ has rank $`n`$ or less.
- (b) Split $`I`$ into two halves. Two lists of the $`n`$ heaviest guesses on each half, each sorted 32 times, give $`\mathbf{e}`$ if both halves of $`\mathbf{e}_2`$ have rank $`n`$ or less. Each pair that shares its cells in one of these sorts takes one test.<sup>proof</sup>

*Proof.* Solve the equations for the places outside $`I`$, as $`\mathbf{e}_{\rm out} = \mathbf{b}'' - \mathbf{M}_1\mathbf{a}_1 - \mathbf{M}_2\mathbf{a}_2`$ for guesses $`\mathbf{a}_1, \mathbf{a}_2`$ on the halves. A guess on $`I`$ fixes $`\mathbf{e}'_2`$, the first five rows give $`\mathbf{e}'_1`$, and the true guess gives $`\mathbf{e}`$. This is (a). For (b) take the first 15 equations. At the true pair the values $`\mathbf{b}'' - \mathbf{M}_1\mathbf{a}_1`$ and $`\mathbf{M}_2\mathbf{a}_2`$ differ by at most 8 modulo $`q`$ in each. For $`l = 0, \dots, 31`$ add $`16l`$ modulo $`q`$ to all values, and sort both lists by the quotients by $`2^9`$. An edge of a cell lies at $`-16l`$ or at $`q - 16l`$ modulo $`2^9`$, so a pair within 8 is parted at two shifts at most. Fifteen equations spoil at most 30 shifts, and at one of the others the true pair shares all its cells. $`\square`$

For uniform values a false pair shares 15 cells with chance $`2^{-210}`$, so up to $`n = 2^{100}`$ the 64 sorts of $`n`$ stored entries lead the work.<sup>estimated</sup>

**Lemma 4 (the key signs).** Draw $`\mathbf{y}`$ with coefficients up to $`2^{18}`$, form $`\mathbf{w}_1`$ and $`c`$ from $`\mathbf{w} = \mathbf{A}\mathbf{y}`$ as in FIPS 204, put $`\mathbf{z} = \mathbf{y} + c\mathbf{s}_1`$, and set the hint where the high bits of $`\mathbf{A}\mathbf{z} - c\,2^d\mathbf{t}_1`$ differ from $`\mathbf{w}_1`$. ML-DSA.Verify accepts if at most 55 hints are set.<sup>proof</sup>

*Proof.* The response has $`\lVert \mathbf{z} \rVert_\infty \le 2^{18} + 49 \cdot 4{,}800 \lt \gamma_1 - \beta`$. Further $`\mathbf{A}\mathbf{z} - c\,2^d\mathbf{t}_1 = \mathbf{w} + c(\mathbf{t}_0 - \mathbf{s}_2)`$, and the last term is at most $`49(4{,}096 + 1{,}100) \le \gamma_2`$. So UseHint returns $`\mathbf{w}_1`$ ([Kiltz, Lyubashevsky and Schaffner, 2018](https://eprint.iacr.org/2017/916), Lemma 4.1). $`\square`$

For uniform low bits of $`\mathbf{w}`$, a place takes a hint with chance $`\lvert x \rvert/2\gamma_2`$, for its coefficient $`x`$ of $`c(\mathbf{t}_0 - \mathbf{s}_2)`$. With a uniform $`\mathbf{t}_0`$ a nonce sets about 39 hints, and under 1% of nonces set more than 55.<sup>[estimated](../code/calc/terms/rime_wider.py)</sup>

## 3. The rows

| Key, $`T`$ of $`N`$ | stores | pieces missed | $`\sqrt{jv_2}`$ | failure in Lemma 2 | median surprise, bits | $`\log_2 n`$ in Lemma 3 for half, and for nine tenths, of the keys: (a); (b) |
|-|-|-|-|-|-|-|
| ramp, 7 of 10 | 6 | 1 | 589 | | 1,595 | |
| ramp, 9 of 13 | 8 | 1 | 363 | | 618 | |
| ramp, 13 of 19 | 12 | 1 | 119 | $`3.9 \cdot 10^{-4}`$ | 0 | |
| | 11 | 8 | 338 | | 476 | |
| ramp, 17 of 25 | 15 | 10 | 109 | $`3.8 \cdot 10^{-5}`$ | 0 | |
| | 14 | 55 | 255 | | 86 | 81, 108; 46, 62 |
| | 13 | 220 | 511 | | 1,315 | |
| ramp, the family | Table 2 | 1 | 196 | | 0 | 0, 7; 0, 5 |
| | | 2 | 277 | | 166 | 162, 196; 88, 108 |
| | | 3 | 340 | | 484 | |
| Pingo, 13 of 19 | 12 | 1 | 126 | $`2.3 \cdot 10^{-3}`$ | 0 | |
| | 11 | 8 | 355 | | 575 | |
| Pingo, 17 of 25 | 15 | 10 | 114 | $`9.5 \cdot 10^{-5}`$ | 0 | |
| | 14 | 55 | 269 | | 131 | 126, 158; 69, 87 |
| | 13 | 220 | 537 | | 1,415 | |

**Table 1.** The lemmas at the variances of the specifications. The last column comes from 2,000 draws of the missing sum, with each rank bounded from above and with the two halves taking the places of $`I`$ in turn. Its values vary by a bit or two between samples. The surprise measures the cost of these guesses only and is not a security level.<sup>[computed](../code/calc/variants/rime_wider_stores.py)</sup>

| parties | 11 | 12 | 13 | 14 | 15 | 16 |
|-|-|-|-|-|-|-|
| sets that miss no piece | 0 | 144 | 3.9% | 44.6% | 86.3% | 98.5% |
| at most one | 0 | 1,543 | 16.7% | 80.6% | 99.0% | 99.99% |
| at most two | 0 | 9,425 | 37.4% | 95.1% | 99.95% | all but one |

**Table 2.** All sets of parties on the family of 30,000 holder sets at 17 of 25, whose list is public. Sets of 11 miss seven pieces or more.<sup>[computed](../code/calc/variants/rime_wider_stores.py)</sup>

**Theorem.** With all holder sets, on the ramp's rows and on Pingo's, any 12 stores at 13 of 19 and any 15 at 17 of 25 give the key, except with the chances of Table 1, which are under 0.3%. On the family, a set of stores that misses no piece holds the key.<sup>proof</sup>

The first part is derived from Lemmas 1 and 2, plus the fact that a larger set contains such a set of stores. Each chance is for one set, fixed before the key is drawn. At 13 of 19 each of the 50,388 sets of 12 misses a piece of its own, and on a key of the ramp about 16 of them, in the mean, have two nonzero polynomials in $`\mathbf{e}_2`$, so that the six solutions of Lemma 2 miss. The first guess on $`I`$ has a bound for all sets at once. Put $`a_0 = \lceil 1.6\sqrt{jv_2} \rceil`$. But for a chance under $`2 \cdot 10^{-12}`$, at least 1,280 of the 1,536 coefficients of $`\mathbf{x}_2`$ are at most $`a_0`$ in size. Then each place of $`I`$ has $`\lvert u_i \rvert \le a_0`$, and a wrong guess there needs a coefficient of size $`1{,}024 - a_0`$ or more. By a union over all sets of 12, or of 15, some first guess is wrong with chance under $`2.8 \cdot 10^{-4}`$ and $`4.1 \cdot 10^{-5}`$ on the ramp's rows, and under $`5.0 \cdot 10^{-3}`$ and $`1.2 \cdot 10^{-3}`$ on Pingo's. A right guess gives $`\mathbf{e}`$ at each set that meets the premises of Lemma 3.<sup>proof; figures [computed](../code/calc/terms/rime_wider.py)</sup> If the columns outside $`I`$ act as uniform, they are dependent with chance near $`1/q`$, which is 0.006 sets of 12 and 0.4 sets of 15 for a key.<sup>[estimated](../code/calc/terms/rime_wider.py)</sup> Lemma 3 pushes the result down to smaller sets.
- *One piece missed on the family.* The first guess is right for 83% of the keys, a list of $`2^{14}`$ guesses serves 99% and one of $`2^{19}`$ serves 99.9%.<sup>[computed](../code/calc/variants/rime_wider_stores.py)</sup> So the line *at most one* of Table 2 counts the sets that open nearly every key. With two pieces missed, two lists of $`2^{88}`$ serve half of the keys.<sup>[estimated](../code/calc/variants/rime_wider_stores.py)</sup>
- *Fourteen stores at 17 of 25.* Two lists of $`2^{46}`$ guesses give half of the ramp's keys, at under $`2^{58}`$ comparisons (64 sorts of $`2^{46}`$ entries) and petabytes of memory, and lists of $`2^{62}`$ give nine tenths. On Pingo's row the lists have $`2^{69}`$ and $`2^{87}`$ entries.<sup>[estimated](../code/calc/variants/rime_wider_stores.py)</sup>

**Runs.** In the ring of ML-DSA-65, the script found the key 20 times of 20 on each of the four lines with a bound in Lemma 2, and never with one store fewer. Lemma 3 ran on lists of all guesses up to a surprise of 21 bits. One list found 50 keys of 50 on the family with one piece missed. At 45 missing pieces of the ramp at 17 of 25, a count that only tests the method, one list found 5 keys of 30 and two lists found 19, where 30% and 58% of draws lie within the cut. A key was found exactly when it lay within the cut, and the premise on columns held in all 110 runs. A FIPS 204 verifier accepted a signature under each of the 154 keys, on the first nonce.<sup>[measured](../code/calc/variants/rime_wider_stores.py)</sup>

On dealt keys of the crate, one for each row, the first guess on $`I`$ alone gave a forgery from 12 stores at 13 of 19, from 15 at 17 of 25 and from 12 that miss one piece on the family. It gave none from 11 and 14 stores on the first two rows, from 6 at 7 of 10 and from 8 at 9 of 13.<sup>[measured](../code/experiments/attacks-earned/tests/ramp_above.rs)</sup>

## 4. Limits

- These counts are what this attack needs. They are not lower bounds that hold for all attacks. The attacker works with linear algebra and ordered guesses and nothing else. The page makes no claim for smaller sets, and at 7 of 10 and at 9 of 13 it makes none below $`T`$. [Theorem 2 on the ramp](rime-wider.md#5-unforgeability-on-a-ramp) goes as far as $`f`$ stores, so past $`f`$ and short of the counts above, neither result applies.
- The theorem needs the key to be dealt or the contributions to be true. A false contribution moves the key by a vector that no store need contain. Under [a cheater's veto](../specs/rime-wider.md#9-limits), then, the stores of all the other parties do not open the key, for to them the image of this vector is an MLWE sample.
- The runs take a shortcut with the held pieces. The script draws the missing pieces one by one as discrete Gaussians, but draws the held pieces together as one vector whose variance is the sum of their variances. The runs skip key generation and key checks altogether.

## Credit

Lemma 4 invokes Lemma 4.1 of [Kiltz, Lyubashevsky and Schaffner, 2018](https://eprint.iacr.org/2017/916). Lemma 3 (b) follows Odlyzko's meet-in-the-middle search, as [May, 2021](https://eprint.iacr.org/2021/216) (section 3) states it: two lists over the halves of a short vector, matched on the high bits of values that differ by a small error. There a value at the border of a cell takes both labels. Here the cells shift, and the lists hold the heaviest guesses given $`\mathbf{u}`$. The fraction gives a modular hint on each coefficient of $`\mathbf{x}`$, in the sense of [Dachman-Soled, Ducas, Gong and Rossi, 2020](https://eprint.iacr.org/2020/292) (section 4.2). The bound on roots in Lemma 1 and the divergences for draws by Sample are reused from [Rime's Appendix C](rime.md#appendix-c-tests-samplers-and-tables).
