# Rounds against prepared values for a secret pick on a line

This file gives a lower bound on how many rounds after the message [a pick among many challenges](../../ideas/test-hidden/glaze-pooled-pick.md) needs. If every verdict is plain and a nonce has fewer than 6,560 prepared values, no miss can show before four rounds have passed, and a pass at the eighth challenge or a later one cannot be answered before round 5, unless its response goes out under a cover (Theorem 4). The bound holds for designs in the class defined in section 1 and, in section 4, for proofs whose simulator never reads a key. It restricts designs and proofs. It is not an attack. It says nothing about tests by quadratic characters, and these are the tests that our own forms run. Still open are one character at a fixed prime, parities and chosen primes.

A verdict is plain when it can be read off one opened value, either in the clear or as a zero. Theorem 4 is stated for five or more signers, for $`K = 8`$ to 128 challenges, and for a line of length $`K + 10`$ or greater. Covers, which are masks that vanish on a true pass, carry keys of their own. In round 2 the only values opened are masked sums of scores. Reports reveal verdicts and nothing more. Verdicts are correct with a margin of 0.1 in weight, which for eight challenges is half a percent of a line. In this setting, a pass at the eighth challenge or a later one can get its answer in round 4 only if its response is sent under a cover before the verdict can be read. The proof turns on a single fact about rank: any opening that shows a verdict too early holds a large triangle, as defined in section 1, and the size of that triangle gives a lower bound on the number of prepared values.

Throughout, PP is [the proof of the pick](../glaze-pooled-pick.md), and EC is [the file on carries](../engine-carries.md). MP is the mirrored pick, a path of five rounds whose description closes section 2. *The narrower key* means ML-DSA-87's verifier run on a key that is shaped like a category 5 key but whose security is estimated at only ML-DSA-65's level. It is the setting of the table rows labelled 87 narrower. Alongside the bound, sections 4 to 6 count three things:
- what a comparison must read;
- how many nonces it takes to reach a given mean number of rounds;
- what each way of getting under five rounds would cost.

At the hit rates that known lines reach, these counts show that a mean of ten rounds on a path of five cannot be had for less than about 10 to 18 kB sent.

## 1. The class

$`T`$ signers, all but one corrupt, hold additive shares modulo a prime $`P`$ of 72 bits. A pool prepares values for each nonce. Each is any function of the summed latent $`u`$, of $`\Gamma`$ and of *coins* (masks, bits, the point $`\mathsf{u}`$), which are independent of key, latent and challenges. $`M`$ is the dimension that these values span beside the constants, once $`\Gamma`$ and the keys of the pool are fixed. So MACs and PP's products $`\Gamma_i\Gamma_j`$ do not count. We take the largest $`M`$ over all $`\Gamma`$. Scores, weights $`W_k = e^{\theta_k}`$, boundaries $`S_k = W_1 + \dots + W_k`$ and the length $`R`$ of the line are PP's, with no envelope. Rounds count from the message.

A design in the class meets seven hypotheses.

- **(C1)** Round 1 opens the commitment, and the challenges show with its reply. [Commitments in the clear](rounds.md#12-ways-out-and-limits-of-the-bound) would let a coalition list them.
- **(C2)** Each later opening is affine in the prepared values, with public factors that read the challenges and the *reports*, the sums given so far.
- **(C3)** An opening is uniform, or it lies in a cover (C7), or it shows a *verdict*: whether the point lies above one boundary. A verdict is *plain* if one value shows it in the clear or as a zero (the value vanishes just on one verdict). It may also show as a quadratic character, or as a parity of several. Only earlier verdicts decide which of these an opening is, and which boundary, challenge or sense of a zero it serves.
- **(C4)** Verdicts and covers are right where the point lies a *margin* $`\eta`$ or more from the boundaries that they read. This holds for all tuples of admissible challenges, all coins, all $`\Gamma`$ within the caps and all latents that the batch proof allows, as long as all scores lie in $`[-1.2, 0.8]`$ and $`S_K \le R`$.
- **(C5)** A uniform opening of round 2 is a sum of scores with factors that are fixed or are coins independent of the point, a form in $`\Gamma`$ and a mask of its own, which takes each value beside each point and each factor.
- **(C6)** At each round, given the verdicts that have shown up to it, the joint distribution of the reports up to it outside covers reads neither the latent nor the point.
- **(C7)** A pass at $`k`$ means $`S_{k-1} \lt \mathsf{u} \le S_k`$, and a miss $`\mathsf{u} \gt S_K`$. A response answers one named challenge. It travels under $`T`$ seeds of three elements, which open under a cover: $`3T`$ values that vanish on a true pass. Otherwise they are uniform together over keys of their own, given the latent, all other coins and the keys of the pool. These keys are coins of the nonce that no other opening reads.

We take the batch proof to allow summed coefficients up to 0.9, and Theorem 4 needs only 1/4 for scores of variance $`v \le 1`$: let the held challenges of Lemma 2 share one base and take their pairs on 17 places where the latent vanishes, as in Lemma 1. For a flat $`\Gamma`$ with variance $`v`$ [the relation allows](../../specs/glaze-pooled-proof.md#2-the-relation) $`11.3\sqrt{Tv/\tau}`$, which is 1.25 on the narrower key at 17 of 25, and 0.31 or more from $`T = 5`$ on. Past $`v = 1`$ the coefficients stay under $`v/2`$, since they are affine in $`v`$, and the relation allows over $`9v`$, since it caps the mean of each party's $`\Gamma`$ at 52,000 steps of $`2^{-27}`$. Latents are read as real vectors, and on their grid the triangles of Theorem 4 keep margins over 0.1.<sup>[computed](../../code/calc/variants/pick_rounds_bounds.py) for $`v \le 1`$</sup>

(C3) and (C6) are the secrecy conditions. With public verdicts on single scores, some of them by characters, 6,300 values show all eight verdicts in round 3 at $`\eta = 0.1`$,<sup>[computed](../../code/calc/variants/pick_rounds_bounds.py)</sup> but [the scores must stay hidden](../../ideas/test-hidden/glaze-ranked-pick.md#motivation). (C4) is a worst case (section 6). Theorem 4 also tolerates masks that take only multiples of $`\ln 2/32`$. PP, also with [its levers](../../ideas/test-hidden/glaze-pooled-levers.md), adds an envelope and a second test inside an interval, on paths of 14 rounds or more.

The tool is one fact. Let *rows* be states of the public side (challenges and reports) and *columns* states of the secret side (latent and coins), such that each row holds the true reports for each column. An opening is then a matrix of rank at most $`M + 1`$. If its rows and columns can be ordered so that the diagonal has no zero and all entries under it vanish, the rank is its size. We call this a *triangle*. A verdict in the clear is a zero of either sense, since it may be subtracted from 1.

Lemmas 1 to 3 build such a triangle for an opening that would show a verdict, or serve a cover, too early, so that the size of the triangle bounds $`M`$ from below. Sections 3 to 5 use other tools: a count of values for one character, Le Cam's method for an exact test, and a count of nonces against rounds.

## 2. The path

**Lemma 1 (round 2).** Let an opening of round 2 show a plain verdict, with $`\eta \le 0.19`$ and $`R \ge K + 2`$. Or let it equal $`g(X)`$ at some coins, for a score $`X = \langle c, u\rangle`$ and a function $`g`$ with a nonzero second difference. Then $`M \ge 19{,}300`$ at $`\tau = 60`$ and $`M \ge 21{,}500`$ at $`\tau = 49`$.<sup>proof; the counts of admissible challenges [computed](../../code/calc/variants/pick_rounds_bounds.py)</sup>

*Proof.* Take a flat $`\Gamma`$, so that all $`v_k`$ are equal. Fix $`\tau - 2`$ places with their signs, and let $`m = 258 - \tau`$ places be free. A row gives $`c_k`$ two signs $`+1`$ on a pair of free places, and on a suitable base nearly all such rows are admissible. A column is $`u_0 \pm \lambda(e_i + e_j)`$ for such a pair, where $`u_0`$ vanishes on free places. So $`X = x_0 \pm \lambda n`$, with $`n \in \lbrace 0, 1, 2\rbrace`$ the number of common places, and $`n = 2`$ just on the diagonal. For $`g`$ the matrix is a constant, plus a multiple of $`n`$, of rank at most $`m`$, plus a nonzero multiple of the identity.

For a verdict on $`S_k`$ take $`\lambda = 1/4`$, so that $`\theta_k`$ is 0.3, 0.55 or 0.8. Fix the other challenges, with one other pattern of signs on the base, pairs of their own and scores within 0.5 of $`-0.7`$. Then $`S_{k-1}`$ reads the column only. Put the point of a column at $`S_{k-1}`$ plus the mean of the weights at $`n = 1`$ and 2, and take the sign of $`\lambda`$ that makes the value nonzero at $`n = 2`$ only. $`\square`$

Below its count of prepared values, Lemma 1 forbids a square or an exponential of a score before a masked opening. Once that opening is made, the number of prepared values that a function $`f`$ of the masked value needs equals the rank of the matrix $`f(y - m)`$, minus one if the rows of that matrix span the constants. This gives $`D`$ values for a polynomial of degree $`D`$, and two for an exponential with its argument on half of the circle.

**Lemma 2 (round 3).** Let round 2 hold only openings of (C5), and let an opening of round 3 show a plain verdict on $`S_k`$. Let $`A \ge 2`$, $`s = 1/(A - 1)`$, $`\eta \le e^{-0.2}(\cosh s - 1)`$, $`j \le k`$, $`K + j(A - 1) \le 170`$ and $`R \ge 1.93j + 0.31K`$, and let the latents of the proof lie in the range of section 1, as computed for each $`j`$ and $`A`$ of this section and $`v \le 0.32`$. Then $`M \ge A^j - 1`$.<sup>proof for the 26 computed pairs of $`j`$ and $`A`$, sketch for others; [checked](../../code/calc/variants/pick_rounds_bounds.py) on admissible challenges at $`j = 8`$, $`A = 3`$, and on all pairs of rows and columns up to $`j = 5`$</sup>

*Proof.* Put $`x = -0.2`$. Give $`j`$ of the first $`k`$ challenges a few places $`E_i`$ each, on which the $`i`$-th has the sign $`-1`$ and all others vanish. Hold the other scores at $`-1.2`$, and leave their weights out below. Choose $`A`$ candidates for each of the $`j`$ challenges, and a latent $`u_0`$ that gives them the scores named below, which is a linear system of at most 170 equations in 256 unknowns. (Coefficients under 0.8 served for all $`j`$ and $`A`$ of this section.) Row $`r \in \lbrace 0, \dots, A - 1\rbrace^j`$ takes candidate $`r_i`$ for each $`i`$. Column $`r'`$ moves $`u_0`$ on the $`E_i`$, holds the factors of (C5) and moves each mask against its scores. So reports read the row only.

*A value that is nonzero just if the point lies above.* Take the scores $`x + sr_i`$, lower them by $`sr'_i`$, and put $`\mathsf{u} = je^x + \eta`$. Order both sides by the sum of the entries. Under the diagonal $`r - r'`$ majorises $`(1, -1, 0, \dots)`$, or a nonzero vector with no negative entry. So $`S_k \ge je^x + 2e^x(\cosh s - 1) \ge \mathsf{u} + \eta`$.

*A value that vanishes just if the point lies above.* Take $`A`$ levels $`a`$ with equal gaps $`\delta`$ from $`e^{-1/2}`$ to $`e^{1/2}`$. Take the scores $`x + \ln a_{r_i}`$, raise them by $`\ln a_{r'_i}`$, and put $`\mathsf{u} = e^x\lVert a_{r'}\rVert^2 - \eta`$. So $`S_k = e^x\langle a_r, a_{r'}\rangle`$. Order both sides by falling norm. Under the diagonal $`\lVert a_{r'}\rVert^2 - \langle a_r, a_{r'}\rangle`$ is at least $`\lVert a_r - a_{r'}\rVert^2/2`$, and over $`\delta^2`$ if only one entry differs. So it is at least $`\delta^2 = 4s^2\sinh^2(1/2) \ge 2(\cosh s - 1)`$. $`\square`$

| $`A`$ | $`\eta`$, at most | share of $`R = 18.2`$ | $`j = 2`$ | 4 | 5 | 8 |
|-|-|-|-|-|-|-|
| 2 | 0.44 | 2.4% | 3 | 15 | 31 | 255 |
| 3 | 0.104 | 0.57% | 8 | 80 | 242 | 6,560 |
| 4 | 0.045 | 0.25% | 15 | 255 | 1,023 | 65,535 |
| 7 | 0.011 | 0.06% | 48 | 2,400 | 16,806 | 5,764,800 |

**Table 1.** Lower bounds on $`M`$.<sup>[computed](../../code/calc/variants/pick_rounds_bounds.py)</sup> The latent has rank $`j`$ on these columns, so the counts are in addition to its other values. The tests of the mirrored pick at $`R = 18.2`$ have $`\eta = 0.009`$ against lengths that carry public factors over $`1 - 2^{-9.8}`$, each read from the opening of its own score.<sup>[computed](../../code/calc/variants/pick_rounds_bounds.py)</sup> Such factors lower the last margin to 0.0098, so below we use *the margin 0.009*. For a convex envelope $`w`$ that rises from $`x`$ on, the first case holds if $`2\eta`$ is at most $`w(x + s) + w(x - s) - 2w(x)`$ and $`w(x + s) - w(x)`$.

**Lemma 3 (a cover).** Let the refusals of a cover hold a triangle of size $`\mathsf{n}`$. Then $`M \ge 3T\mathsf{n}`$.
- (a) In round 2, $`\mathsf{n} \gt 19{,}300`$ on the terms of Lemma 1.
- (b) In round 3, $`\mathsf{n} \ge 519`$ for a pass at $`k \ge 8`$, if round 2 holds only openings of (C5), $`\eta \le 0.1`$, $`K \le 128`$ and $`R \ge K + 10`$.
- (c) Let all earlier openings stay fixed when the point moves and masks of their own move against it, as $`\pm(\mathsf{u} - S_i) + \rho_i`$ does. Then $`\mathsf{n}`$ is at least the range of one weight over $`2\eta`$. In general $`\mathsf{n} \ge 1`$ before the verdict shows.<sup>proof; (b) [checked](../../code/calc/variants/pick_rounds_bounds.py)</sup>

*Proof.* Take the $`3T`$ values of the cover at each of the $`\mathsf{n}`$ rows, as functions of the secret state, and suppose a relation with a constant. Let $`i`$ be the first row in it. On the states of column $`i`$, with only the keys of the cover free, the later rows vanish and the values of row $`i`$ are uniform together. So their factors are zero. No other opening reads these keys, so this count adds to those of other covers and of Lemma 2.

(a) Take the triangle of Lemma 1 with the lowest score at $`n = 2`$. (b) Take the second case of Lemma 2 on $`S_{k-1}`$, with $`j = 7`$, $`A = 3`$ and $`\theta_k = 0.8`$. Keep the 519 vectors in which the levels $`0, 1, 2`$ occur $`(2, 2, 3)`$, $`(1, 3, 3)`$, $`(1, 4, 2)`$, $`(0, 4, 3)`$, $`(0, 5, 2)`$, $`(0, 6, 1)`$ or $`(0, 7, 0)`$ times, by falling norm. Under the diagonal the point lies 0.11 to 2.05 above $`S_{k-1}`$, which is a pass. (c) Rows raise $`W_k`$ in steps of $`2\eta`$ through $`c_k`$, and columns raise the point. $`\square`$

At $`T = 17`$ a cover takes 51 values for one secret bit. Under (c) it takes 510 at $`\eta = 0.1`$ on the scores of (C4), and 21,000 at $`\eta = 0.009`$ on weights up to 7.4. A hidden test by a character breaks the triangle, since its report depends on both sides, and leaves one secret bit.

**Theorem 4 (five rounds).** Let $`8 \le K \le 128`$, $`T \ge 5`$, $`R \ge K + 10`$, $`\eta \le 0.1`$ and $`M \lt 6{,}560`$, and let each verdict of rounds 2 and 3 be plain.
- (a) Round 2 holds no verdict and no cover. Round 3 holds no verdict on $`S_k`$ and no cover for a pass at $`k`$, for $`k \ge 8`$.
- (b) A miss shows after four rounds at the earliest.
- (c) A pass at $`k \ge 8`$ is answered in round 5 at the earliest, or in round 4 under a cover of $`3T\mathsf{n}`$ values. Such a response goes out whenever the point lies above $`S_7`$, also on a miss.
- (d) At $`K = 1`$ instead, with $`R \ge 3`$, a pass takes at least three rounds with a cover and a response in each attempt, and at least four otherwise.<sup>proof, for plain verdicts only</sup>

*Proof.* Lemmas 1 and 3 (a) give the claim on round 2, so this round holds only openings of (C5). Lemma 2 with $`j = 8`$ and $`A = 3`$ and Lemma 3 (b), with $`15 \cdot 519 = 7{,}785`$ values, give the claim on round 3. By (a), (C3), (C6) and (C7) the reports up to round 3 have one distribution on all states with the point above $`S_7`$ by the margin. This gives (b) and (c), and Lemmas 1 and 3 (a) give (d). On masks in multiples of $`\ln 2/32`$ the levels move to this grid, and the margins stay over 0.1.<sup>[computed](../../code/calc/variants/pick_rounds_bounds.py)</sup> $`\square`$

*The first seven challenges.* At $`\eta = 0.1`$ Lemma 2 asks only for $`3^k - 1`$ values, 2,186 at $`k = 7`$. At $`K = 8`$ it asks for 6,560 at $`k = 7, 6, 5, 4, 3, 2`$ for margins up to 0.045, 0.025, 0.016, 0.006, 0.001 and 0.00006, so from $`k = 5`$ on at the margin 0.009. It asks little at $`k = 1`$, whose path can have four rounds: open $`\theta_1 - \ln\mathsf{u}`$ under a mask, test, answer. That saves a round on one pass in $`K`$.

*A path of five rounds.* [The mirrored pick](../../ideas/test-hidden/glaze-mirrored-pick.md) takes this path: reveal, an exponential for each challenge under a mask, the masked distances to all boundaries, their tests by parities of characters, and the answer.<sup>sketch</sup> It turns its tests by the secret sign of section 4. In the forms that we know, a further level or a coarse first test adds two rounds to this path, and a second stage that opens its exponentials after a first pick adds three. These are counts of rounds, not bounds.

## 3. What one character reads

**Lemma 5 (values of a form).** Let a form $`a + \sum_jw_jb_j`$ on $`n`$ bits, with values in any abelian group, fix whether $`b \gt \tau'`$, for the digit $`\tau'`$ with the bits $`0, 1, 0, 1, \dots`$ from the lowest on. Then it takes at least $`F_{n+2}`$ values, the Fibonacci number.<sup>proof; [checked](../../code/calc/variants/pick_rounds_bounds.py) up to $`n = 4`$</sup>

*Proof.* Let $`d`$ mark the places where $`b`$ and $`\tau'`$ differ. The form is affine in $`d`$, and the verdict reads the parity of the highest marked place. Take $`d \ne d'`$, both with no two neighbours marked, and suppose equal values. Let $`j`$ be the highest place where they differ, marked in $`d`$. Clear all higher places in both. If $`j = 0`$ the verdicts differ. Otherwise $`j - 1`$ is not marked in $`d`$, so we may mark it in both or find it marked in $`d'`$. The values stay equal, and the highest marks are $`j`$ and $`j - 1`$. There are $`F_{n+2}`$ such $`d`$. $`\square`$

The weights in PP's tables use as few values as Lemma 5 allows: 21 values, on five bits and a carry. Lemma 5 has no hold on a parity of several tests, because the multipliers of such a parity hide everything except the parity.

*Heuristic H:* at a prime that is fixed first, such as PP's, a form with $`d`$ free weights can be given at most $`72d`$ characters of our choice. It allows ten inputs for free top weights over a run of Fibonacci weights and 14 in any form, where the tables reach eight.<sup>open; counts [computed](../../code/calc/variants/pick_rounds_bounds.py)</sup>

*A character in round 3.* Let each challenge add one prepared level, its weight rounded to a whole number of steps, so that one form reads the point less the sum. At $`K = 8`$ and $`R = 18.2`$ this form takes 160 values on the circle $`2R`$ if rounding up may lose 5% of $`R`$ on average, 1,460 at $`\eta = 0.1`$ and 16,200 at $`\eta = 0.009`$. Under H one fixed constant does not serve. A constant prepared from the point sees only the range of the sum, which has 65, 620 and 6,850 values on the scores of (C4), so H allows one character at a loss of 5%, and 9 or 96 tests at the two margins. We know no search that finds these constants. Two more roads remain.
- *A parity* of $`g`$ tests has $`g`$ free weights, so under H fixed constants take 3, 21 and 225 tests. At the prime 65,521 one character is a sign on 18 values at most, and a parity of three on 44. There, constants from the point serve each threshold on 16 sums, a circle of 32, if the class of the multiplier depends on the point too.<sup>[computed](../../code/calc/variants/pick_rounds_bounds.py)</sup>
- *A chosen prime* breaks H [[Yu 2011](../../references.md#yu11), Theorem 4.1, under GRH]. At $`P = 2{,}893{,}229{,}830{,}820{,}541{,}530{,}111`$ the character of $`2n + 1`$ is the sign on 222 values. There a verdict on $`S_8`$ shows in round 3 for 1,034 values beside the latent, at a mean loss of 4.4% of $`R`$ and with errors more than 1 past the sum. A prime that is 1 modulo $`2^{15}`$ gave 114 values, and PP's form of prime leaves 19 bits to choose.<sup>[computed](../../code/calc/variants/pick_rounds_bounds.py)</sup>

Such verdicts, we conjecture, leak, for the mean of a rounded weight depends on the honest variance. We are not aware of any secure form for them, or of any bound. For characters, that leaves the bound of five rounds open, and a character in round 2 as well.

## 4. What an exact test reads

Take one honest signer, and let $`\pm\mathbf{s}`$ be the part of its rest that the others lack, with $`b^2 = \lVert c\mathbf{s}\rVert^2_\Sigma`$. A simulator is *key-free* at the error $`\varepsilon`$ if it does not read the sign and lies within $`\varepsilon`$ times the mass of passes in squared Hellinger distance, [as for checked inputs](reject-checked.md#the-model). We take $`\varepsilon = 2^{-64}`$.

**Lemma 6 (a known offset).** Let a pass have the mass $`(\lambda W + x)/R`$, clipped at zero on a negligible mass if $`x \lt 0`$, with $`\lambda`$ and $`x`$ known to the adversary, and put $`\mathsf{e} = x/(\lambda W^{\rm c} + x)`$. Let $`b \le 0.1`$. For $`\lvert\mathsf{e}\rvert \le 1`$ the error on this view is at least $`0.158\,\mathsf{e}^2b^2`$. For $`\lvert\mathsf{e}\rvert \le 2^{-10}`$ and shifts $`\lVert c\mathbf{x}\rVert_\Sigma \le 1/3`$ it is at least $`0.99\,\mathsf{e}^2b^2/4`$.<sup>proof</sup>

*Proof.* The response has the density $`\mathcal{Q}(1 - \mathsf{e} + \mathsf{e} r_\pm)`$ with $`r_\pm = p_\pm/\mathcal{Q}`$, as in PP's Lemma 8. The mean error of any $`G`$ on two densities is at least a quarter of their squared distance, which is the mean of $`\mathsf{e}^2(r_+ - r_-)^2`$ over the squared sum of the two roots. This squared sum has a mean of at most 4, so the inequality of Cauchy and Schwarz gives $`\mathsf{e}^2(\mathbb{E}\lvert r_+ - r_-\rvert)^2/4`$, and $`\mathbb{E}\lvert r_+ - r_-\rvert = 4\Phi(b) - 2 \ge 1.593b`$. For small $`\mathsf{e}`$ the squared sum is under 4.02 where $`r_\pm \le 6`$, which holds all but $`0.1\%`$ of $`\mathbb{E}(r_+ - r_-)^2`$. For shifts $`\mu_0 \pm \sigma`$ with $`\lVert\sigma\rVert = b`$ this mean is at least $`2e^{\lVert\mu_0\rVert^2}(e^{b^2} - e^{-b^2}) \ge 4b^2`$. $`\square`$

**Lemma 7 (a value with a public factor).** Let a test open $`v = D + \rho`$ for $`D = W - o`$, with $`o`$ uniform on a fixed range and $`\rho`$ uniform on a circle. Let its verdict on a true run be $`\beta_v(\text{coins})`$, and let it accept the mass $`\lambda_vW + x_v`$ with $`\lambda_v \le 1`$, for all $`W`$ in a range of length $`\Lambda`$.
- (a) If $`\beta_v`$ takes $`n`$ functions as $`v`$ varies, the mean square of $`x_v/\lambda_v`$ under the weight $`\lambda_v`$ is at least $`(\bar\lambda\Lambda/n)^2/12`$, for the mean $`\bar\lambda`$ of $`\lambda_v`$.
- (b) A span of $`M`$ functions holds at most $`2^M`$ with values in $`\lbrace 0, 1\rbrace`$.
- (c) If the mask $`\rho`$ gains a further independent summand $`\rho'`$ that the cheaters know and no verdict reads, the offset is $`x_v + \lambda_v\rho'`$ while $`W + \rho'`$ lies in the range, so its mean square is at least $`\lambda_v^2`$ times the variance of $`\rho'`$.<sup>proof</sup>

*Proof.* (a) If $`\beta_{v + d} = \beta_v`$, the mass at $`v + d`$ and $`W`$ is the mass at $`v`$ and $`W - d`$. So $`\lambda`$ is equal and $`x`$ falls by $`\lambda d`$, for $`\lvert d\rvert \lt \Lambda`$. On an arc of length $`\Lambda`$ a class of measure $`m`$ gives $`\lambda m^3/12`$ or more, and Hölder's inequality ends the count. (b) $`M`$ points fix a function of the span. (c) Given $`\rho'`$, the test is the test with no $`\rho'`$ at $`W + \rho'`$. $`\square`$

The error weighs each $`v`$ by its mass of passes, as (a) does. By the first bound of Lemma 6, views with $`\lvert\mathsf{e}\rvert \gt 2^{-10}`$ have a share under $`2^{-30}`$, and the second bound gives Table 2.

| Row | $`b`$ | cell, at most | verdicts $`n`$ | signs of a mask on $`2R`$ | bits with a secret sign | PP's loss at 49, 45, 44, 43 bits |
|-|-|-|-|-|-|-|
| 87 narrower; $`K = 8`$, $`R = 18`$ | 0.029 | $`2^{-24.0}`$ | $`2^{26.9}`$ | 31.2 | 5.9 | 0.03, 0.08, 0.13, 0.24 |
| 87 narrower; $`K = 16`$, $`R = 29`$ | 0.029 | $`2^{-24.0}`$ | $`2^{26.9}`$ | 31.9 | 6.6 | 0.03, 0.12, 0.22, 0.42 |
| 87; $`K = 32`$, $`R = 67`$ | 0.041 | $`2^{-24.5}`$ | $`2^{28.7}`$ | 33.6 | 8.7 | 0.04, 0.33, 0.64, 1.25 |
| 65; $`K = 128`$, $`R = 560`$ | 0.080 | $`2^{-25.5}`$ | $`2^{33.7}`$ | 37.6 | 14.7 | 0.26 at 49 |

**Table 2.** At 17 of 25, for weights near one and $`\bar\lambda = 1`$.<sup>[computed](../../code/calc/variants/pick_rounds_bounds.py); the column with a secret sign rests on the sketch of Lemma 8</sup> The cell is $`\Lambda/n`$, and $`\Lambda`$ is the cap of the envelope. Signs count, by (c), a mask of signs over $`T`$ low inputs, of which the cheaters know 16. PP's like count is 53. The last column holds only $`\Lambda_{\rm r}`$ and the power at its best order, in bits. PP's Lemma 8 asks $`\lvert\mathsf{e}\rvert \lt 2^{-22}`$, so on ML-DSA-87 its abort moves from $`W^{\rm c} \lt 2^{-16}`$ to $`2^{-13}`$, and on ML-DSA-65 it does not apply under 49 bits. The last two rows are PP's.

An exact test of this kind therefore distinguishes about $`2^{27}`$ places. PP's test reads 49 bits, and at 44 bits on the narrower key its proof loses under a quarter of a bit. Each of the two gaps in Lemma 7 supplies a construction.

- *The count is of functions, not of bits read.* Compare only the cells of $`v`$ and $`\rho`$, and settle a tie with a secret bit that is 1 with chance $`p`$, the place of $`v`$ in its cell. This bit is $`\sum_gp_gG_g`$ for the binary digits $`p_g`$ of $`p`$ and the prepared marks $`G_g`$ of the place of the first 1 among some 30 fair bits. It is affine once $`v`$ has opened. The tied cell then passes the mass $`p`$ times its length, so $`x_v`$ is zero up to $`2^{-30}`$ of a cell. This meets (a) and (b) with 30 values, and it needs the signs of (c). We have no theorem for a pick with this bit.
- *The factor may be secret.* Open $`\sigma D + \rho`$ for a secret sign $`\sigma`$, and turn the verdict by $`\sigma`$. Given $`v`$ the threshold is $`x`$ or $`-x`$ with equal chances, so offsets cancel, those of (c) too. The sign must be fresh for each nonce, since each outcome leans toward it. A sign on the mask alone cancels $`\rho'`$ and leaves $`x_v`$. This is the device of the mirrored pick.

Both constructions run in [an exact count on a small circle](../../code/calc/variants/pick_rounds_bounds.py). The order of the two ends of an interval is still outstanding, and Lemma 8 deals with it.

**Lemma 8 (order).** Let each end of an interval be tested on the cell of a mask of its own, with cells of length $`\ell`$, under one sign $`\sigma`$ and any further coins. Given the view, the thresholds differ by at least $`d`$, which is uniform on $`[0, \ell/2]`$. For $`W \lt d`$ a pass has the mass $`\pi W + a`$ with $`a \ge d/2`$, unless typical weights have an offset of this order. So the error is at least $`0.035\,b^2`$ times the mean of $`d^2/(W^{\rm c} + d/2)`$ over views with $`W^{\rm c} \lt 0.8d`$. Column 6 of Table 2 gives the bits on $`2R`$ that follow.<sup>sketch; [computed](../../code/calc/variants/pick_rounds_bounds.py) for normal scores</sup>

*Sketch.* A threshold lies in $`\sigma x_i + \ell\mathbb{Z}`$, so the difference $`\Delta`$ lies in $`\pm(x_k - x_{k-1}) + \ell\mathbb{Z}`$. The mass is $`\mathbb{E}(W + \Delta)_+`$. For long intervals the offset is $`\mathbb{E}\Delta`$, which Lemma 6 keeps near zero, so $`\mathbb{E}\Delta_+ \ge d/2`$. Apply Lemma 6 on the short ones. $`\square`$

A proof in PP's style needs more. The excess lies on passes and no key-free mass covers it, so it is an abort of about $`2^{-141}`$ per nonce. On the narrower key this asks for 13 or 14 bits on $`4R`$ over four low signs, about six more than the bound on that circle, and at most one bit less over six.<sup>[computed](../../code/calc/variants/pooled_mirror_lemmas.py) on a model</sup>

## 5. Nonces against rounds

**Lemma 9 (blocks).** Let each nonce hit with chance $`h`$, apart from the others. Let no report of the first three rounds of a nonce tell a hit from a miss, let each hit take a path of $`\mathsf{p}`$ rounds, let a Reveal depend on reports only, and let a revealed nonce serve no other message. Put $`h_n = 1 - (1 - h)^n`$. Then the means of rounds and of nonces lie on or over the lower convex hull of the points $`(4/h_n + \mathsf{p} - 4,\ n/h_n)`$. The hull is met if all misses show after four rounds.<sup>proof; [checked](../../code/calc/variants/pick_rounds_bounds.py) on schedules of six rounds</sup>

*Proof.* Fix the coins of a schedule, and let $`a_1 \le a_2 \le \dots`$ be its times of Reveal while all miss. Move each $`a_i`$ down to the last round $`1 + 4j`$, and reveal only if all earlier blocks missed. No nonce is revealed more often, and no signature comes later. For blocks, the least mean of nonces plus $`\mu`$ times rounds solves $`J = \min_n(n + 4\mu + (1 - h_n)J)`$, so one size $`n`$ is best. $`\square`$

| Row | $`h`$ | $`\mathsf{p} = 5`$: mean 10; 8; 7 | $`\mathsf{p} = 7`$: 10; 8 | $`\mathsf{p} = 8`$: 10 | $`\mathsf{p} = 9`$: 10 |
|-|-|-|-|-|-|
| 87 narrower; $`K = 8`$, $`R = 18.2`$ | 0.43 | 2.3; 2.7; 2.9 | 2.7; 3.6 | 2.9 | 3.6 |
| 87 narrower; $`K = 16`$, $`R = 29.3`$ | 0.54 | 1.8; 2.0; 2.2 | 2.0; 2.6 | 2.2 | 2.6 |
| 87 narrower; $`K = 32`$, $`R = 49.4`$ | 0.63 | 1.5; 1.5; 1.7 | 1.5; 2.1 | 1.7 | 2.1 |
| 87; $`K = 16`$, $`R = 40.6`$ | 0.39 | 2.8; 3.1; 3.4 | 3.1; 4.1 | 3.4 | 4.1 |
| 87; $`K = 32`$, $`R = 61.6`$ | 0.50 | 1.9; 2.2; 2.4 | 2.2; 2.9 | 2.4 | 2.9 |
| 65; $`K = 128`$, $`R = 538`$ | 0.19 | 6.3; 7.1; 7.9 | 7.1; 9.6 | 7.9 | 9.6 |

**Table 3.** Nonces per signature that Lemma 9 asks for at 17 of 25, rounded down, for one path on all $`k`$, in designs with no verdict before round 4.<sup>[computed](../../code/calc/variants/pick_rounds_bounds.py)</sup> The hit rate is $`K/R`$ times the rate of the format. It is that of known lines on a model ([no envelope](../../code/calc/variants/pooled_mirror_line.py), and [an envelope](../../code/calc/variants/pooled_levers_costs.py) in the last row), and no bound. A failed format counts as a miss after four rounds, which only lowers the counts. A verdict on $`S_7`$ in round 3 shows hits early. It lowers the first row by under 0.1 and leaves the others. [An ideal pick](masked-sharing.md#5-what-follows) takes far fewer nonces on ML-DSA-65.

## 6. What follows

Theorem 4 constrains plain verdicts and covers with keys of their own, in designs that are correct on all states of (C4). It does not reach characters, parities or a chosen prime. Its triangles are built on unlikely states. At $`K = 8`$ on the narrower key:
- the farthest scores are 138 bits out in the first case of Lemma 2 and 186 in the second;
- each held score adds 23 bits;
- the moves of the latent to the farthest columns are some 670 bits out.<sup>[computed](../../code/calc/variants/pick_rounds_bounds.py)</sup>

Our forms may abort with a chance of about $`2^{-141}`$ per nonce, and a design that is correct only on likely states is not bound by the theorem.

At the hit rates of Table 3, the same counts also give the least traffic. These figures are for a mean of ten rounds on a path of five, and all come before the batch proofs. Sending the cells, one response and the seeds takes at least 9.6 to 13 kB on ML-DSA-87 and 18 kB on ML-DSA-65. A party receives at least 5.5 to 10 kB and 18 kB. Three openings of 9 B per challenge (four or more in the mirrored pick) add under 2 kB and 22 kB. Everything else consists of prepared values, and a number of values is not a number of bytes: in EC, a product takes 0.51 B. A mean of ten is out of reach for a path of ten rounds, and on ML-DSA-87 each round cut from the path is worth 0 to 0.8 nonces.<sup>[computed](../../code/calc/variants/pick_rounds_bounds.py)</sup>

| Road | miss; pass | prepared values | kB sent | state |
|-|-|-|-|-|
| plain verdicts in round 3 | 3; 4 | 6,560 at $`\eta = 0.1`$, and $`5.7 \cdot 10^6`$ at 0.009 | 10, and 8,800 | least values by Lemma 2; no form |
| covers in round 3 | 3; 3 | 26,469 | 13.5, and 40 for eight responses | least values by Lemma 3 (b); no form |
| covers in round 4 | 4; 4 | 510 at $`\eta = 0.1`$, and 21,000 at 0.009 on weights up to 7.4 | 0.3, and 11, beside the same 40 | least values by Lemma 3 (c) |
| plain verdicts to $`S_7`$ in round 3, one cover in round 4 | 4; 4 | 2,700 at $`\eta = 0.1`$ | 4, and 3 for responses on misses | least values by Lemmas 2 and 3 (c); no form |
| one character per boundary, chosen prime | 3; 4 | 4,600, on 128 cells per mask | 7 | count; loses 4% of $`R`$; no secure form |
| a parity of three, PP's prime | 3; 4 | 7,000, on 64 cells | 11 | count under H; loses 5%; no secure form |

**Table 4.** The roads under five rounds at 17 of 25 on the narrower key, $`K = 8`$, per nonce and on top of 10 kB for cells and latent.<sup>[computed](../../code/calc/variants/pick_rounds_bounds.py); estimated for bytes</sup> A value takes 1.53 B with its MAC and 0.51 B in a cover, EC's least prices, with its factors left out. The two rows on covers count one cover and answer all eight candidates. Covers add up, so eight in round 4 take 4,080 and 168,000 values (2 and 86 kB). At the margin 0.009 and under 16,806 values, Lemma 2 leaves at least four candidates open.

On these counts, eight responses under covers are not worthwhile. Counting cells and latents, they take 114 kB per signature, in 9.3 rounds or in 7.0.<sup>[estimated](../../code/calc/variants/pick_rounds_bounds.py)</sup> Plain verdicts at the margin 0.009 are not worth it either. Neither are characters under H, where steps and cells share the margin: about 190 tests on 9,000 cells per mask take some $`1.4 \cdot 10^7`$ values. Cheap approaches exist only among coarse ones: plain verdicts at $`\eta = 0.1`$, for which there is no form, and characters, for which there is no secure form. The available gain is small. Consider a path of four on which misses show after three. At a mean of 6.9 rounds it takes the nonces from 3.0 down to 2.6. With the nonces held equal, it instead takes the rounds from 6.9 down to 5.4.<sup>[computed](../../code/calc/variants/pick_rounds_bounds.py)</sup>

The following are the ways in which a design leaves the class, or the reach of Theorem 4.

- *Other openings that are read together* break (C3): [shuffled zero tests](../../references.md#dgk07), or the rank of a masked matrix (Ishai and Kushilevitz, Randomizing polynomials, FOCS 2000). Shuffled tests on rounded weights end the growth of Table 1: $`S_8`$ takes about 41,000 values at a loss of 6.5% of $`R`$.<sup>[computed](../../code/calc/variants/pick_rounds_bounds.py)</sup>
- *An opening under a secret coin,* as score plus exponential in [Glaze](../../ideas/test-hidden/glaze.md) and Moulin, breaks (C6). It shows a verdict in round 2 for one challenge, and so [unaided Moulin](../moulin-unaided-three-rounds.md) has a path of three rounds.
- *Garbled rows* read hashes of labels and break (C2). With $`T - 1`$ cheaters a row holds a label of each signer, 0.4 kB at $`T = 17`$ and 192 bits, as in [unaided Moulin in two rounds](../../ideas/test-hidden/moulin-unaided-two-rounds.md). Function secret sharing evaluates keys locally, and short keys are known for two parties. Local products under an honest majority serve [Pingo in two rounds](../../ideas/test-hidden/pingo-two-rounds.md).
- *An opening that pairs a challenge with a prepared vector* other than the latent and its multiples by such factors breaks (C5), for 256 values each.
- *A cover under keys of the pool,* three for each signer as in pairwise MACs, breaks (C7). $`M`$ does not count its products, so Lemma 3 gives only $`M \ge \mathsf{n} - 1`$, and round 3 is open for it. At $`K = 1`$ and $`\eta = 0.1`$ such a cover in round 4 takes $`M = 340`$, under the 510 of Lemma 3 (c).<sup>[computed](../../code/calc/variants/pick_rounds_bounds.py)</sup> Its keys and their products still span $`3T\mathsf{n}`$ values, by the same proof with these keys free.
- *A chord in place of the weight* has no second difference, so a miss can show in round 3. The mean interval grows about four times (3.9), and the line 2.3 times at $`K = 8`$ (43 for 18.2), 2.7 at $`K = 16`$ and 3.0 at $`K = 32`$. At $`K = 8`$ the share of passes falls from 0.44 to 0.19, and under a third of the failures show in round 3.<sup>[computed](../../code/calc/variants/pick_rounds_chord.py)</sup>
- *A Reveal under a cover on a miss* can go out in round 4, for $`3T\mathsf{n}`$ values. Blocks then take three rounds, and the last column of Table 3 falls by 0.1 to 0.8.

The following questions are open.

- Any bound for characters or parities, at a fixed or a chosen prime, and Heuristic H.
- Designs that are right only on likely states, covers under keys of the pool in round 3, and the first seven challenges at coarse margins.
- A bound on bytes for prepared values, and tests whose mass is not linear on a range.
- A bound on $`h`$ on the rows of Table 3. [The bound for many challenges](masked-sharing.md#5-what-follows) binds below 27 challenges at the reference widths of ML-DSA-65, and has no figure for ML-DSA-87.

## Credit

The least rank that a pattern of zeros allows is nondeterministic rank, and [[de Wolf 2003](https://arxiv.org/abs/cs/0001014), section 3.2] gives a triangle for disjointness. Lemma 3 bounds [linear conditional disclosure](../../references.md#gkw15), and a close relative is [the linear lock](reductions.md#a-linear-lock-is-long). A table on a masked value is a [one-time truth table](../../references.md#ikmop13). For general functions, with perfect security and at minimal online cost, two parties need a table of that size [[Hiwatashi, Nuida 2023](https://doi.org/10.4230/LIPIcs.ITC.2023.18)]. The matrix $`f(y - m)`$ is what Boyle, Gilboa and Ishai call the [offset function](../../references.md#bgi19).

In Lemma 5 the function is Beigel's ODD-MAX-BIT [[1994](https://doi.org/10.1007/BF01263422)]. For real threshold gates, weights that grow like the golden ratio are known [[Håstad 1994](https://www.csc.kth.se/~johanh/threshweights.pdf), section 1, after Parberry]. Signs from one character on a run originate with [Feige, Kilian and Naor](../../references.md#fkn94) and [Yu](../../references.md#yu11), and [[Abspoel et al. 2019](https://eprint.iacr.org/2018/1236)] widen the range by taking a majority of several. Taking a bit with a given chance from the position of the first 1 is a generating tree in the sense of Knuth and Yao (The complexity of nonuniform random number generation, 1976). Lemma 6 is [Le Cam's method](../../references.md#pw19-dual) in its two-point form.
