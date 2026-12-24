# Graupel with a lopsided key: proof of unforgeability

This file adapts Graupel's unforgeability theorems to a dealt key that puts its variance where the nonce is wide. It follows on from [the signing proof](graupel.md), called G here, and adopts G's model, notation and games.

Graupel's nonce is six times as wide on its first part as on its second, and its rejection test reflects this: it evaluates $`\lVert c\mathbf{s}_1\rVert^2 + 36\lVert c\mathbf{s}_2\rVert^2`$. Measured this way, a key that moves its variance from $`\mathbf{s}_2`$ to $`\mathbf{s}_1`$ has a shorter shift, and the shorter shift leaves room for the test to accept on a wider window. An attempt (one nonce with one challenge) passes with probability 0.5605, up from 0.5048.<sup>[computed](../code/calc/graupel/attempts.py)</sup> Verification is ML-DSA-65's, with no change, and the signatures are stock, in the sense that unmodified FIPS 204 accepts them.

The claim proved here is that G's bounds reducing to MLWE and SelfTargetMSIS hold for this lopsided key. In those bounds the MLWE advantage is evaluated at this key's distribution and two factors change. A seeded dealer, one that derives the key from a seed, contributes one small term. Theorem 1 is the counterpart of G's theorem for static corruption, classical queries and a trusted dealer. The Corollary supplies the strong, quantum and adaptive forms and the forms under state reset or cloning. Each of them reduces to MLWE and SelfTargetMSIS, and strong forgery brings in MSIS as well. The key's drawback is its assumption. MLWE at this key's distribution belongs to rung 3, the standard's problems at other distributions or sizes. G's second ending is lost, because it starts from a stock key. The correct-evaluation assumption is taken at the new constants, and its error is left as a premise.

Most of the proof steps through G's games and points out each place that touches the key, the window or $`E_0`$. The new results are Theorem 2, a bound on rejection, and Theorem 3, which shows that the test of this column satisfies its conditions. Both have Lean proofs at this key's constants. Numbers that link to [lopsided.py](../code/calc/graupel/lopsided.py) are recomputed by that script.

## 1. The form

Four constants of [the specification](../specs/graupel.md#3-parameters) change, which are the last column of [Table 1 of G](graupel.md#12-constants), and the dealer's draw of the key changes with them. The constant $`E_1`$ that is added to $`\mathsf{ct}_v`$ follows from $`E_0`$ and becomes 2,801,962,981. No step of a party changes.

| Constant | Stock key | Lopsided key |
|-|-|-|
| a coefficient of $`\mathbf{s}_1`$; of $`\mathbf{s}_2`$ | uniform on $`[-4, 4]`$ | half a signed sum of 1, 2, 4, 8, 15; of 1, 1, 2, 2 |
| bound of the key test | 5,280 | 4,042 |
| window, of 32 | 5 to 25 | 4 to 26 |
| $`E_0`$ | 7,661,000,000 | 2,844,651,925 |

The signs are uniform and independent. So a coefficient of $`\mathbf{s}_1`$ is an integer in $`[-15, 15]`$ of variance 77.5, and one of $`\mathbf{s}_2`$ is an integer in $`[-3, 3]`$ of variance 2.5.<sup>[computed](../code/calc/graupel/lopsided.py)</sup> A trusted dealer draws $`\rho`$ apart from the signs, and draws all signs again until the key test passes. The rest of its work is that of section 1 of G. A key serves one column for its whole life, and the operator gives this column to the dealer and to each party. This is [the duty on forms](../specs/graupel.md#13-duties-that-no-check-enforces) of the specification, which no check enforces. Without it a response can open outside the window of the key ([section 14 of G](graupel.md#14-what-dropped-rules-give-away)).

**Assumptions.** They are those of section 2 of G, with two changes.

- $`\mathsf{Adv}_{\rm mlwe}'`$ is the advantage in telling $`(\mathbf{A}, \mathbf{A}\mathbf{s}_1 + \mathbf{s}_2)`$ from uniform, for the coefficients above. This is asymmetric MLWE in the sense of [Zhang et al., 2020](https://eprint.iacr.org/2019/510), who build a variant of Dilithium on it. It stands on rung 3: added noise takes the stock instance to wider coefficients only, and this $`\mathbf{s}_2`$ is narrower.
- The correct-evaluation assumption is read at this column, with the same table of errors: $`v`$ holds this $`E_0`$, $`b'`$ reads this window, and the rows hold this key. Its $`\epsilon_E`$ is a premise.

Lean's theorem on the transcribed circuit is stated at the stock column, so it gives no value of $`\epsilon_E`$ here. The column enters the evaluation at four places. $`E_1`$ is a public constant. The window refuses 9 of the 11 cells that the stock window refuses, which shortens the public vector that meets the one-hot ciphertexts. The sizes $`\lVert c\mathbf{s}_1\rVert \le 4042`$ and $`\lvert\langle\mathsf{ac}(c), \Gamma\rangle\rvert \lt 2^{26.13}`$, on the range of Theorem 3, multiply the roundings of $`Q/q`$ and $`Q/P^4`$,<sup>[computed](../code/calc/graupel/lopsided.py)</sup> and the transcribed circuit [asks](../lean/Graupel/Statement/Circuit/Follows.lean#L125 "Graupel.Proof.Noise.Tilted") $`2^{26.9}`$ of the second. The noise bound on the rows that hold $`\mathbf{s}^\ast`$ allows coefficients up to 32, in [the transcription](../lean/Graupel/Statement/Circuit/Steps.lean#L88 "Graupel.Proof.Noise.Dealt") and in [the code](../code/graupel/fhe/src/circuit.rs).

## 2. The theorem

**Theorem 1.** Take the model of section 1 of G with the form and the assumptions above, and let $`p_{\rm key}`$ be the chance that a drawn key passes the key test. Then Theorem 1 of G holds with $`\mathsf{Adv}_{\rm mlwe}'`$ for $`\mathsf{Adv}_{\rm mlwe}`$, $`F_3 = 2^{0.026}`$ and $`F_5 = 2^{1.42}`$, and with all other terms and factors unchanged. If opened attempts count as signed, it holds with $`F_5 = 1`$. It also holds after the tampering of section 8 of G, if the correct-evaluation assumption covers each table that passes the abort there. A dealer that reads $`\rho`$ and the signs from $`G`$ on a uniform 32-byte seed, under a label of their own and with a new seed until the key test passes, adds $`Q_h2^{-256}/p_{\rm key}`$ outside the power.<sup>[proof](#4-the-games), with Theorems 2 and 3 in Lean</sup>

About 0.24% of keys fail the key test.<sup>[computed](../code/calc/graupel/key-test.py)</sup> With that rejection rate, an advantage of $`2^{-128}`$ loses 0.38 bit on MLWE and 1.80 on SelfTargetMSIS.<sup>[computed](../code/calc/graupel/lopsided.py)</sup> For a stock key the losses are 0.48 and 1.68.<sup>[computed](../code/calc/graupel/proof-numbers.py)</sup> The proof itself uses no more than $`p_{\rm key} \ge 0.069`$, which section 4 shows.

**Corollary.** With the same three changes, the bounds of these results on a dealt key hold in their ending on MLWE and SelfTargetMSIS: Theorem 1 of [the strong form](graupel-strong.md#2-the-theorem), Theorem 1 of [the quantum proof](graupel-quantum.md#2-the-theorems), Theorem A of [the adaptive proof](adaptive-graupel.md#4-signing), Theorem 1 of [its quantum form](adaptive-quantum-graupel.md#2-the-theorems), Theorem 1 of [the proof under state reset or cloning](resets-graupel.md) and Theorems 1 and 3 of [its lift](resets-lift-graupel.md). The seeded dealer adds its term of Theorem 1, or $`\mathsf{N}(2^{-256})/p_{\rm key}`$ for quantum queries.<sup>[proof](#5-the-other-forms)</sup>

## 3. Rejection and the fit of the test

We use the source, the game and the symbols of [section 6 of G](graupel.md#6-the-rejection-theorem-and-the-fit-of-the-test).

**Theorem 2 (rejection).** Let $`\lVert\pmb{\nu}\rVert \le \nu_{\max} \le 0.04681`$, $`\theta_{\max} \ge 9.15\nu_{\max}`$, $`p_0 \le 0.6252`$ and $`p_0e^{\theta_{\max}} \le 0.9602`$. Whenever $`\lvert\theta\rvert \le 16.8\nu_{\max}`$, let these hold.

1. If $`\theta \le \theta_{\max}`$, then $`\lvert p_{\rm acc}/(\mathcal{V}p_0e^\theta) - 1 \rvert \le 3 \cdot 2^{-47} + 7 \cdot 2^{-40}\lvert\theta'\rvert`$.
2. If $`\theta \gt \theta_{\max}`$, then $`p_{\rm acc}/\mathcal{V}`$ is at most $`(1 + 23 \cdot 2^{-41})p_0e^\theta`$ and at least $`p_0e^\theta - 0.6252(e^\theta - e^{\theta_{\max}}) - 23 \cdot 2^{-41}p_0e^{\theta_{\max}}`$.
3. The ratio $`(p_{\rm acc} + p_{\rm rej})/\mathcal{V}`$ is within $`2^{-50}`$ of $`1 + \mathbb{E}_{\pmb{\epsilon}}\xi_v(\sqrt{120/121}(\tilde{\mathbf{x}} + \pmb{\epsilon}))`$, for functions $`\xi_v`$ of the position with $`\lvert\xi_v\rvert \le 2^{-33}`$, $`\sum_v\mathcal{V}\xi_v = 0`$ and $`\sum_v\mathcal{V}(\mathbb{E}\xi_v(\mathbf{n}))^2 \le (55 \cdot 2^{-47})^2`$ at a standard normal $`\mathbf{n}`$.

With at most $`j`$ uses on at most $`j' \le j`$ blocks, each event $`\mathcal{E}`$ on the environment's coins and the outputs has $`\Pr[\mathcal{E}] \le (f_B^{j'}f_U^{j})^{1/450}\Pr_{\rm sim}[\mathcal{E}]^{449/450} + 78925 \cdot 2^{-213}j'`$, where $`f_B = 1 + 30291 \cdot 2^{-72}`$ and $`f_U = 1 + 10117 \cdot 2^{-74}`$. At $`j = 2^{60}`$ the factor is at most $`2^{0.026}`$ and the added term at most $`2^{-136.7}`$.<sup>[Lean](../lean/Graupel/Lopsided/Main.lean#L5 "Graupel.Lopsided.rejection"), with [the totals](../lean/Graupel/Lopsided/Main.lean#L6 "Graupel.Lopsided.full_count")</sup>

**Theorem 3 (the test fits).** On uniform residues, take an integer key that passes the key test at 4,042, a filtered challenge of weight 49 and a $`\Gamma`$ with $`\lvert\theta_\Gamma\rvert \le 6.117467 \cdot 10^{-5}`$. There are two public functions $`\mathcal{V}`$ and $`p_0`$, the same for all keys, challenges and $`\Gamma`$, with $`0.5 \le p_0 \le 0.625138`$, such that $`(\mathcal{V}, p_0e^{-\theta_\Gamma})`$ and the test of this column meet the conditions of Theorem 2 at $`\nu_{\max} = 0.04681`$ and $`\theta_{\max} = 0.4283125`$.<sup>[Lean](../lean/Graupel/Lopsided/Main.lean#L7 "Graupel.Lopsided.fit")</sup>

By [Theorem 3(a) of G](graupel.md#6-the-rejection-theorem-and-the-fit-of-the-test), two things hold in parts that read no constant of the column. The nonces are a source of Theorem 2, and, given it, the seven pairs $`(E - E_0, r)`$ of a block are independent. Part (b) of that theorem requires $`p_0 \le 0.6252`$ and applies as written. The claims at this column stand in [one statement file](../lean/Graupel/Lopsided/Statement.lean), which takes its definitions from [the statements for the stock column](../lean/Graupel/Statement/RejectionFit.lean). Its claim *Joined* also takes the bound of Theorem 2 over to the game on attempts, for the real test, and [a control](../lean/Graupel/Lopsided/Main.lean#L8 "Graupel.Lopsided.controls") shows that the conditions fail once the shift is left out.

Both edges of the window have margin. For fixed $`v`$, the attempt passes if $`v - r`$ is in an interval contained in $`[0.52L, 4.69L]`$, and $`E`$ starts near $`E_0 = 0.045L`$. When $`\theta \le \theta_{\max}`$, the start after the shift is at most $`0.474L`$, which is below the window. When $`\theta \ge -16.8\nu_{\max}`$, it is at least $`-0.742L`$. That is above the copy of the window one period down, whose end is at $`-0.858L`$. With one cell more on either side, one of these two bounds would fail.<sup>[computed](../code/calc/graupel/lopsided.py)</sup>

## 4. The games

*Proof of Theorem 1.* We run the games of section 5 of G and name each place that reads the key, the window or $`E_0`$.

*Seeds.* A seed that repeats has failed before and fails again, so the dealer gives the key that it would give on distinct seeds. Their streams are independent, so their number has mean at most $`1/p_{\rm key}`$. Given their number and their streams, the seeds are a uniform tuple of distinct strings. A query under the label names a given seed with chance $`2^{-256}`$. Off this event the key is a direct draw.

*Games 1 and 2.* Lemmas 1 and 2 read messages, pads and oracle values. Pad inputs hash $`\mathsf{ct}_v`$ and the switched halves as in G, so builds may differ as there, each within the assumption at this column. All honest parties hold one column, so the window is one function of $`v'`$ at each of them.

*Games 3 and 4.* The game computes $`v`$ and $`b'`$ in the clear at this column. Lemma 3 reads the table of errors, the norms of the $`\mathbf{g}_j`$, the widths of the noise and the caps, which all stay. It uses that $`v`$ and $`c\mathbf{s}_1`$ are integers, and not their sizes.

*Game 5.* Both reductions of Lemma 4 draw $`\mathbf{s}`$ and $`\Gamma`$ themselves and add them as payloads, whatever their distribution.

*Games 6, 7 and 10.* Lemmas 5, 7 and 9 read openers, $`\mathbf{A}`$, the widths of the dither and the step maps, which stay.

*Games 8 and 9.* Lemma 6 uses that $`b'`$ is a bit that $`v'`$ and the cell fix, and that each reduction knows $`v`$ at the last opening. Both hold for any window.

*Game 11.* Lemma 8 uses that $`c\mathbf{s}`$ is an integer vector and that $`\bar{\mathbf{A}}\mathbf{s} = \mathbf{t}`$. The widths $`\sigma_x`$, $`\sigma_y`$ and $`\sigma_r`$ stay.

*Game 12.* The identity and the Cauchy-Schwarz step of section 5.7 of G hold for each integer key, so $`\lVert c\mathbf{s}_1\rVert^2 + 36\lVert c\mathbf{s}_2\rVert^2 \le 4042^2`$, and $`4042/86354.6 \lt 0.04681`$. The centre $`\bar\Gamma`$ is the same function of $`\mathbf{s}`$, and the dealer's rounding has $`\lvert\theta_\Gamma\rvert \lt 2^{-22.4}`$, or $`2^{-17.15}`$ after the tampering. So Theorem 3 gives the conditions of Theorem 2, which gives $`F_3`$ and $`2^{-136.7}`$. Theorem 3(b) of G gives $`F_4`$. Now only $`\mathbf{t}`$ and the key test read $`\mathbf{s}`$.

*Game 13.* Dropping the condition on the key costs $`p_{\rm key}^{-1}`$. Then $`(\mathbf{A}, \mathbf{t})`$ is an instance of the problem of $`\mathsf{Adv}_{\rm mlwe}'`$, since $`\rho`$ is drawn apart from the signs. The step to SelfTargetMSIS reads $`\mathbf{t}`$ and the verifier's tests alone, so its bound 724,481 stays.

The constant $`2^{-199}`$ in $`Y`$ holds terms of this game, under $`2^{-299}`$ in all, times $`F_4/p_{\rm key}`$, so it needs a lower bound on $`p_{\rm key}`$. The coefficients are independent with mean zero. Hence $`\mathbb{E}\mathsf{a}_0 = 256(5 \cdot 77.5 + 216 \cdot 2.5)`$, and $`\mathbb{E}\mathsf{a}_k^2 = 256(5 \cdot 77.5^2 + 6 \cdot 36^2 \cdot 2.5^2)`$ for $`0 \lt k \lt 128`$, since the 256 products of a polynomial lie on distinct pairs of places. By Jensen's inequality the left side of the key test has mean under $`0.931 \cdot 4042^2`$, and Markov's inequality gives $`p_{\rm key} \ge 0.069`$. So these terms stay under $`2^{-295}`$.<sup>[computed](../code/calc/graupel/lopsided.py)</sup>

*The unseen accept bit.* Lemma 10 of G needs a bound $`p^+`$ on $`p_0(v)e^{-\theta_\Gamma}`$ in Game 13, where $`\mathbf{e}_\Gamma`$ is a normal vector. Its norm exceeds 1,000 with chance under $`2^{-1000}`$, inside the term $`2^{-300}`$ there. Otherwise $`\lvert\theta_\Gamma\rvert \le \sqrt{1251}(11900 + 1000)/L \lt 6.2 \cdot 10^{-5}`$, with the tampering, and $`p_0(v)e^{-\theta_\Gamma} \lt p^+ = 0.6252`$ by Theorem 3. So $`F_5 = F_2^2/(1 - p^+) \lt 2^{1.42}`$.<sup>[computed](../code/calc/graupel/lopsided.py)</sup>

The tampering of section 8 of G moves rows, shares, keys toward corrupt parties and $`\Gamma`$, and its argument reads the key only through $`\theta_\Gamma`$. The sums are those of G. $`\blacksquare`$

G's second ending is unavailable here, since it takes $`(\rho, \mathbf{t})`$ from a stock key.

## 5. The other forms

*Proof of the Corollary.* Each of these proofs runs the games of G with other rules on oracles, on corruption or on repeated state, and reads the column only where G does.

*Strong form.* Its Lemma 1 reads the verifier's tests, and its solver draws the key as the dealer does. Its simulator takes $`p^+ = 0.6252`$, by the bound above. Each chance in its Table 1 must be at least $`1 - p^+ = 0.3748`$. The first three rows hold for any $`p^+`$ that bounds the rate, and the last is 0.479, by a lemma on the filters alone.

*Quantum queries.* Games 3, 4, 5, 11 and 12 and the first two steps of Game 13 ask nothing of queries. The environment of Theorem 2 may be unbounded, here as in G. The last step is Game F of the strong form, at this $`p^+`$. The distinct seeds are read only inside oracle inputs and never show, so for each number $`\tau`$ of them the step on seeds there costs $`\mathsf{N}(\tau2^{-256}) = \tau\mathsf{N}(2^{-256})`$.

*Adaptive corruption.* A corrupted party shows its share of $`\mathsf{ok}`$, its keys, its coins and its noise, and no function of $`\mathbf{s}`$ that the static games do not show. The lemmas on closings and on chains of draws read the table of errors and the widths $`\sigma_y`$, $`\sigma_f`$, $`\sigma_\Lambda`$ and $`\sigma_x/\sqrt{120}`$, which stay. Game 4 there uses that $`v`$ and $`c\mathbf{s}_1`$ are integers. Games 12 and 13 and the step on the unseen accept bit take Theorems 2 and 3 and $`p^+`$ from this file. The column changes four of the constants of row A2 of Table A there, and is read as that row says. No game reads the name that its Table B asks of other parameters (row B6), since all honest parties hold one column. The quantum form joins these steps with those of the last paragraph.

*State reset or cloning.* All processes of a party hold the one column. These proofs change the steps on views, pads and noise, so that each nonce still meets one challenge, and then take Games 11 to 13 from the proof that they extend. $`\square`$

## 6. What is left out?

- *Key generation with no dealer.* Theorem 1 and its Corollary assume a trusted dealer. No key-generation steps are given for the lopsided key, and [the theorems on key generation and on resharing](graupel-keygen.md) are not carried over to it.
- *Dealer sampling.* Like Theorem 1 of G, Theorem 1 takes errors, seed values and $`\Gamma`$ to be exact draws. [The proof for the reference dealer](graupel-dealer.md) concerns the stock column.
- *Code.* The reference code implements the stock column only.
- *Machine checking.* Lean proves Theorems 2 and 3. It also [proves](../lean/Graupel/Lopsided/Main.lean#L7 "Graupel.Lopsided.fit") part (b) of Theorem 3 of G at these $`\mathcal{V}`$ and $`p_0`$, for $`\Gamma`$ rounded by $`D_2`$ cut at 27 with no drift. Theorem 1 and the Corollary have paper proofs. The rate 0.9976 for $`p_{\rm key}`$ is a sampled figure, and the proof uses only the bound $`p_{\rm key} \ge 0.069`$ of section 4.
- This file inherits the limits of [section 11 of G](graupel.md#11-what-does-the-theorem-leave-out).

The construction, its model and its games are shared with [the signing proof](graupel.md), whose credits apply to this file.
