# Helped Gyre: one key, band opening and reuse of nonces

[Sections 6 and 7 of the proof of helped Gyre](gyre-helped.md#6-variants) describe three forms of helped Gyre: one key for all signers, band opening, and reuse of nonces. All three are proved unforgeable in this file. These proofs are built on that proof, especially Tables A to D of its section 9, and on sections 4 to 8 of [the proof against quantum queries](gyre-helped-quantum.md#4-from-real-links-to-tables). Section 1 below sorts their steps into stages B1 to B5, which are used throughout, with the lemmas that they cite. For short, the two files are HG ([gyre-helped.md](gyre-helped.md)) and HQ ([gyre-helped-quantum.md](gyre-helped-quantum.md)). Lemma 5 generalizes [band opening](band-opening.md) to the offsets and widths of this circuit. None of the proofs here is mechanized, and the three forms have no byte-level specification, no code and nothing in Lean.

The model is the base model in the reading of [Corollary 3 of HQ](gyre-helped-quantum.md#2-the-theorems): corruption is adaptive, queries are classical, keys come from dealerless key generation, and no step presupposes an erasure, because corrupting a party discloses its whole history. The base proof transfers to each form, and in two of them its bound changes. Each proof reaches a stock signer, with advantage $`\mathsf{Adv}^{\mathsf{stock}}`$ against the stock game. The bound is $`R_k`$ times $`\mathsf{Adv}^{\mathsf{stock}}`$. In every form except band opening, $`3Q_s\,\mathsf{Adv}^{\mathsf{mask}}`$ sits under the same factor. To this each theorem adds further terms, including the ML-KEM-1024 term, which is part of $`\varepsilon_0`$ in all three. Here is how the forms differ:

- One key for all signers (Theorem 1): the base bound with $`2Q_s\,q^{-11}`$ added.
- Band opening (Theorem 2): the bound contains no term in $`\mathsf{Adv}^{\mathsf{mask}}`$. Added to it are further terms in the matrix $`\mathbf{A}`$, terms in the oracle calls $`Q_o`$, and the term $`Q_s/q^{e_\alpha}`$. The terms in $`\mathbf{A}`$ are small in expectation over a uniform matrix, and for a fixed ExpandA they depend on an assumption.
- Reuse of nonces (Theorem 3): the base bound with nothing added, each entry of a nonce being counted as a separate attempt.

## 1. Model, and what the base gives

The game is that of [section 3 of HG](gyre-helped.md#3-the-game), with adaptive corruption and classical queries. As in [section 1 of HQ](gyre-helped-quantum.md#1-model-and-counts), a listed key that is not the long-term key of a machine of the game counts as corrupt from the start. A corruption shows the party's whole history, so no step rests on an erasure. The premises are those of [the theorem there](gyre-helped.md#4-the-theorem): callers' seeds are fresh and hidden, long-term decapsulation seeds are uniform and independent and serve this design alone, and no public key of ML-KEM-1024 comes from more than 128 of the $`2^{256}`$ seeds. Each key has one form, which its committee names, and its parties take the steps of [Tables A to D](gyre-helped.md#9-inputs-of-the-forms-with-no-code). Each new input of a hash (a vouch, a weight $`\chi_c`$, a seed of a last round) has a label of its own.

$`\kappa`$ counts slots, and $`\kappa_0 = (2^{23}/q)^{1280} \lt 7/2`$. The words *whole*, *in bounds*, *closes*, *halt*, *sound* and *move*, the sets $`C'`$ and $`C''`$ and the games $`\mathcal{G}`$ and $`\mathcal{G}'`$ are those of HQ. Let $`\varepsilon_0`$ be all terms of the theorem of HG outside its bracket, read as in [Corollary 3 of HQ](gyre-helped-quantum.md#2-the-theorems), so that the base has the bound $`R_k[\mathsf{Adv}^{\mathsf{stock}} + 3Q_s\mathsf{Adv}^{\mathsf{mask}} + \varepsilon_s] + \varepsilon_0`$. In $`\varepsilon_0`$ the term $`\varepsilon_c`$ counts the shows and random sharings of the form's own program, under the same cap of $`2^{24}`$, and $`Q_o`$ counts each test of a vouch.

The proof of that corollary has five stages.
- (B1) *Tables.* Keys, streams, pads, MACs, nonces and seeds between whole parties become independent draws. The new labels stand under pair keys or private seeds and name a run as those of the base do, or read no key, so this stage holds for each form at the same terms.
- (B2) *Locks.* The oracle shows the stream of a seed only once its pair has opened (Lemma 3 of HQ).
- (B3) *Halts* are paid. From then on one key number $`r`$ is fixed, its committee stays in bounds, and halts count as losses.
- (B4) *Offsets.* The challenger plants the key (Lemma 4 of HQ), draws each attempt afresh when it settles, and adds offsets to the sums that close (section 8 of HQ). Batches and hand-offs run real code on values of their own.
- (B5) *Attempts* are replaced one at a time by the simulation of step 6 of HG.

Each theorem below bounds a win under a key of its form, and under band opening of its row and field. Parties may also hold keys of other forms, rows or fields. From B2 on we treat their committees as out of bounds: they run real code and call the oracle as it is shown, and False, Hit and Cancel do not read them. The counts include their calls, runs and batches. Rounds that close at one corruption are taken attempt by attempt and in order, and each sum joins the view before the next closes.

Three lemmas carry these stages to all three forms. Fix a view with no halt, whose committee is in bounds at its end, and $`C'`$, $`C''`$. For a slot $`s`$ let $`\Lambda_s`$ be the polynomial of degree $`D_0`$ that is 1 at $`s`$ and vanishes on the other slots and on $`C'`$. The *constants* of a group at slot $`s`$ are the values at $`s`$ of all random sharings that the group's program uses. They are *valid* if each show of the program has at $`s`$ the value that was broadcast.

**Lemma 1 (slots move).** Let a batch be sound, and let $`\omega, \omega'`$ be valid constants of one group at slot $`s`$, which under reuse give one $`\xi`$ and one $`l`$. There is a bijection from the tables that give the view with $`\omega`$ onto those that give it with $`\omega'`$, apart from the sums of signing that close in the attempt at $`s`$. It changes no value of a helper in $`C'`$ or of a holder in $`C''`$, it moves each output of the group by a polynomial that vanishes on $`C'`$ and on the other slots, and it keeps each halt that reads no moved constant.<sup>proof</sup>

*Proof.* Move the random sharings by $`(\omega' - \omega)\Lambda_s`$. All factors fit degree $`D_0`$ outside $`C'`$, so the message of a show moves by a polynomial of degree at most $`2D_0 \le M - 1`$ that vanishes on $`C'`$, on the other slots and, since both vectors are valid, at $`s`$. The cover takes this move. [The map for the check](gyre-helped.md#5-proof) keeps all messages of the check, and says how $`M - h`$ dealers make each move. In a hand-off under a label with signers $`S`$, take a holder $`i \in S \setminus C''`$, and let the stream from each sender outside $`C'`$ to $`i`$ take the move of the sender's point. Under the pads of signing the view reads the shares of $`i`$ only through sums that close ([Lemma Z](adaptive-tools.md#6-zero-sums-show-a-sum-and-nothing-else)). Under reuse the kept $`\xi`$ and $`l`$ stay, so no later batch reads a moved point. Fits, relations and messages stay, and with them the halts. The same steps from $`\omega'`$ to $`\omega`$ undo the map. $`\square`$

**Lemma 2 (sums).** Let $`v`$ be handed off as a sum of products of factors that fit, of degree below $`\lvert H' \rvert`$, under a label that a whole signer takes. The shares of the whole signers sum to the value of $`v`$ at the slot, plus a term that no move changes. The same holds for the weighted shares of $`\mathbf{s}_1`$, of each product of key generation and, with one key, of $`K`$, with the value at 0.<sup>proof</sup>

*Proof.* Short of Tag each sender $`a`$ outside $`C'`$ has sent $`v(a) - \sum_j r_{aj}`$ under the label. For $`a \in C'`$ form $`v(a)`$ from the points at $`a`$ of the polynomials that fit. Then $`v_s = \sum_a L_{s,a}v(a)`$, and the difference between $`v_s`$ and the sum of the whole signers' shares holds only messages, points on $`C'`$, streams from $`C'`$ and streams to signers that are no longer whole. The last sentence is the paragraph on moves in [section 4 of HQ](gyre-helped-quantum.md#4-from-real-links-to-tables). $`\square`$

We write $`\doteq`$ for equality up to such terms, times factors that the digest of the round fixes.

**Lemma 3 (counts).** At a slot that is not void, let the *values* be $`(\xi, \mathbf{m}, \mathbf{m}', u)`$, where under reuse a donor gives $`\xi`$ and $`l`$ to the shows of rule 5. All values have the same number of valid constants, also for given $`\alpha`$, $`\phi`$ and $`a_i`$.<sup>proof</sup>

*Proof.* Values fix the roots of their bits and trits one to one. They give $`\mathbf{x}`$, so $`R = \mathbf{x} - D`$ with its bits, and then the form of each character test and the root of its bit. Each $`\tau'`$ is then fixed up to its sign, and each mask of a kept show by its relation. Candidates whose bits enter no value, among them all those for $`\xi`$ at a slot with a donor, are free within their verdicts. $`\square`$

## 2. A lock under a veil

The forms of sections 3 and 4 close with the same two rounds. This section gives one proof, valid for both forms, of what those rounds require.

Two forms end alike. Each attempt has a veil $`\phi`$ and values $`a_i`$ ($`i \in S`$) in a field $`\mathbb{K}`$, which are constants of its group and serve nowhere else. The *check round* opens a sum $`\zeta \doteq \delta - \phi`$, where $`\delta`$ is the form's check value. On the reply $`\zeta^\ast`$ the *last round*, on a digest $`d`$, sends the shares of the mask under $`G(d, j, g'_j)`$ and one lock for each $`i \in S`$. By Lemma 2 the sum of lock $`i`$ is $`\doteq a_i\theta + g'_i`$ with $`\theta = \zeta^\ast + \phi`$, where the seed drops out if $`i`$ is no longer whole. A last round closes only after the check round has closed on the same chain, since $`d`$ hashes that chain and each whole signer sends in order. Each form names when a chain is *false*, by a rule that reads neither $`\phi`$ nor an $`a_i`$.

In stage B2 draw $`g'(d, j) \in \mathbb{K}`$ and a stream for all pairs $`(d, j)`$, as [section 5 of HQ](gyre-helped-quantum.md#5-locks) does. A used pair *opens* when $`j`$ is corrupted, when its committee leaves its bounds, or when the last round closes on $`d`$ with $`\theta = 0`$. In $`\mathcal{G}'`$ the oracle shows a stream only at pairs that have opened. The halt *Hit* is a last round that closes on a false chain with $`\theta = 0`$, in a committee in bounds.

**Lemma 4 (seeds).** In $`\mathcal{G}'`$ a call names the seed of a pair that has not opened with chance at most $`1/\lvert\mathbb{K}\rvert`$.<sup>proof</sup>

*Proof.* Fix the view and such a pair $`(d, i)`$. If it is unused, or the last round has not closed on $`d`$, nothing has read $`g'(d, i)`$. Else $`i`$ is whole, its committee is in bounds and $`\theta \ne 0`$. Choose $`C''`$ without $`i`$. For $`a^\circ \in \mathbb{K}`$ move $`a_i`$ by $`a^\circ`$, and the mask of a kept show of $`a_i\phi`$ by $`a^\circ\phi`$. The constants stay valid, so Lemma 1 applies, and only the sum of lock $`i`$ moves, by $`a^\circ\theta`$. Move $`g'(d, i)`$ by the opposite. The oracle does not read it, and no halt changes. As $`a^\circ`$ runs through $`\mathbb{K}`$, so does the seed. $`\square`$

## 3. One key for all signers

In this form one key $`K`$, known to nobody, serves all signers in place of the base's keys $`K_i`$. Signing ends with the lock of section 2.

Here $`\mathbb{K} = \mathbb{F}`$, round 3 is the check round and round 4 the last. A chain is false if $`V^\ast \ne V(c^\ast)`$.

**Theorem 1.** For keys of the form *one key*,

```math
\mathsf{Adv} \le R_k\big[\mathsf{Adv}^{\mathsf{stock}} + 3Q_s\,\mathsf{Adv}^{\mathsf{mask}} + \varepsilon_s\big] + \varepsilon_0 + 2Q_s\,q^{-11} .
```

<sup>proof</sup>

*Proof.* *The key.* The test of form runs on the sums of the parts, with 3,124 weights. Short of False both forms fit and agree on one value $`K^\ast`$, and the batch of products gives $`\sigma = K^\ast \ast \Sigma`$. By Lemma 2 the sum of round 3 is $`\doteq \langle K^\ast, V_0 \rangle + \langle \hat{c}^\ast, \sigma \rangle + \langle K^\ast, P(c^\ast) - V^\ast \rangle - \phi`$, so $`\delta = \langle K^\ast, V(c^\ast) - V^\ast \rangle`$. A shift of shares in setting B meets only the public factors $`\hat{c}^\ast`$ and $`P(c^\ast) - V^\ast`$.

*B2 and B3.* Lemma 4 takes the place of Lemma 3 of HQ, at the same term. To pay Hit in $`\mathcal{G}'`$, fix the view before a last round closes on a false chain, with no halt so far, and fix all $`V(c^\ast)`$ and all terms of Lemma 2. For $`\kappa^\circ \in \mathbb{F}^{284}`$ take a helper outside $`C'`$, and move its part, with the sharing of degree $`h`$, the levels and one blind, as the proof of Lemma 3 of HQ moves $`K_i`$. Then $`\sigma`$ moves by $`\kappa^\circ \ast \Sigma`$. The holders' shares of $`K`$ move as those of $`\sigma`$ do, by the moves of section 4 of HQ, and in each hand-off the streams to a signer outside $`C''`$ take the moves of the tag. So in each attempt of this key whose round 3 has closed, $`\delta`$ moves by $`\langle \kappa^\circ, V(c^\ast) - V^\ast \rangle`$, which is zero on a true chain.

Move its veil by the same value, so that $`\zeta`$ stays and $`\theta`$ moves to some $`\theta'`$. Where round 4 has closed on a false chain, $`\theta \ne 0`$. If $`\theta' \ne 0`$ too, move each $`a_i`$ to $`a_i\theta/\theta'`$, so that the locks stay. The masks of the kept $`a_i\phi`$ follow, and Lemma 1 makes these moves. So given the view $`K^\ast`$ is uniform outside at most $`Q_s`$ hyperplanes of $`\mathbb{F}^{284}`$, one for each earlier closing on a false chain, and Hit puts it on one more. This has chance at most $`q^{-11}/(1 - Q_sq^{-11})`$, which is at most $`2q^{-11}`$ unless the bound is void. An attempt closes round 4 once.

*B4.* The offsets that HQ adds to lock $`i`$ under $`K_i^\ast`$ go to the sum of round 3 under $`K^\ast`$. Parts, veils and the $`a_i`$ run on real values, and the maps of Lemma 4 and section 8 of HQ keep them, with each $`\theta`$. Hit reads $`V(c^\ast)`$ on the challenger's values. The offset of round 3 is $`\langle K^\ast, V(c^\ast) - P(c^\ast) \rangle`$ less values of the own run, and rounds 1 and 2 of the chain have shown $`V(c^\ast)`$. The sum that holds $`\mathbf{m}`$ is uniform unless round 4 closes with $`\theta = 0`$, since the stream of one signer never shows. Short of Hit the chain is then true, and each whole signer has passed Test on it. So the last game reads an attempt as that of HQ does, and B5 stands unchanged. $`\square`$

## 4. Band opening

For this form, band opening carries out the test. We extend band opening to the offsets and widths of this circuit before proving Theorem 2.

### The band at this circuit's offsets and widths

[Band opening](band-opening.md#the-circuit), whose symbols this part keeps, takes offsets in $`(-256, 0]`$ and masks of 15 and 13 bits. Here $`o \in [-511, 512]`$, and a committee names one row of Table 1. We write $`\eta`$ for its weight $`\alpha`$, and $`V^0 = (\xi + 8\mathbf{m}, \mathbf{w}_1, \mathbf{x} + 16\mathbf{m}')`$ for its $`V_0`$.

**Lemma 5 (band).** Take any offsets in $`[-511, 512]`$ and a row of Table 1. (a) Lemmas 1 and 2 of band opening hold. (b) A simulated view is accepted with chance under 0.196. (c) There are functions $`\varepsilon^0_{\mathrm{b}} \le \varepsilon_{\mathrm{b}}`$ of $`\mathbf{A}`$ such that, for every $`H`$, key, $`o`$ and $`\mu`$, the real and simulated views lie within $`\varepsilon_{\mathrm{b}}`$, and $`V^0`$ lies within $`\varepsilon^0_{\mathrm{b}}`$ of uniform. Table 1 bounds their means over a uniform $`\mathbf{A}`$.<sup>proof; [computed](../code/calc/gyre/helped_band_distance.py)</sup>

| $`\log_2 W`$, $`\log_2 W'`$ | $`K_0`$ | $`K_1`$ | mean of $`\varepsilon_{\mathrm{b}}`$ | mean of $`\varepsilon^0_{\mathrm{b}}`$ |
|-|-|-|-|-|
| 15, 13 | 120 | 170 | $`2^{-234.3}`$ | $`2^{-237.1}`$ |
| 15, 12 | 90 | 120 | $`2^{-198.9}`$ | $`2^{-201.5}`$ |
| 14, 13 | 105 | 132 | $`2^{-181.4}`$ | $`2^{-181.4}`$ |

**Table 1.** Upper bounds. The widths and $`K_0`$, which a committee names, are those of the first three rows of Table 1 there. $`K_1`$ belongs to the proof alone, which takes its own values.

*Proof.* (a) The proof of Lemma 2 reads $`o`$ in two ways. It uses $`[\mathrm{lo} - 16\beta, \mathrm{hi} + 16\beta) \subseteq [o, o + q)`$, which holds by definition. And it uses that $`[\mathrm{lo}, \mathrm{hi}) \subseteq [0, q)`$, that a cut with $`e \gt 0`$ lies above lo, and that one with $`e \lt 0`$ lies below hi. Here $`3{,}009 \le \mathrm{lo} \le 3{,}648`$ and $`8{,}376{,}770 \le \mathrm{hi} \le 8{,}377{,}152`$, while cuts with $`e \gt 0`$ lie above $`5 \cdot 10^6`$ and cuts with $`e \lt 0`$ below $`4 \cdot 10^6`$. No step reads a width. Lemma 1 reads only the bijection of Lemma 2.

(b) Draw all masks. Then $`\hat\psi`$ and $`\hat\psi'`$ are uniform, and $`\mathrm{hi} - \mathrm{lo} \le 16(2B + 1) = q - 6{,}289`$. So the chance is at most $`(1 - 16\beta/q)^{1280}(1 - 6{,}289/q)^{1536} \lt 0.196`$.

(c) Follow [the proof of Lemma 3](band-opening.md#what-an-attempt-shows) there. Step 1, the chances $`\chi`$, $`\chi_0`$ and $`\chi_1`$, and step 4 hold unchanged for all offsets and widths. Four things change.
1. Over all $`o`$ and $`w_1`$ at most 6,928 values lie outside $`[\mathrm{lo}, \mathrm{hi})`$, at $`o = 512`$ and $`w_1 = 15`$, so $`\chi' = (32(W' - 1) + 6{,}928)/q`$.
2. Each $`s`$ is a class of its own. It takes the smaller of the bound by moduli and the bound by squares, with $`\eta = 2^{-j/2}`$ for the best $`j \in [8, 48]`$. Runs take $`k_i = 256/s`$. Subrings need only $`D \gt s`$: no $`s`$ cyclically consecutive coefficients of a nonzero $`x`$ vanish, so no $`s`$ consecutive blocks do, and a block with coefficients of size at most $`r`$ has norm at most $`(Dr^2)^{D/2}`$. They serve each $`s \le 16`$, at the best $`D \le 64`$ and the best split $`\prod_n\phi(x_n) \le \phi_R^{\lambda n_0}\prod_n\phi(x_n)^{1 - \lambda}`$ with $`20\lambda \in \lbrace 1, \dots, 19 \rbrace`$.
3. In step 3 the moduli take the envelopes $`(1 - \chi_1)g + \chi_1`$ and $`(1 - \chi_0)g' + \chi_0`$. For squares, $`\check g`$ is a mean over $`\xi'`$ of squared moduli, each at most 1 with sum $`q/W`$, and equal to $`g^2`$ but with chance $`\chi_1`$. By convexity $`\sum_x \check g^k \le (1 - \chi_1)\sum_x g^{2k} + \chi_1q/W`$ for $`k \ge 1`$.
4. In the ideal run $`\lvert J_0 \rvert`$ is binomial, on 1,536 places with chance $`\chi_0`$. The Cauchy–Schwarz inequality with weights $`\eta^{\lvert J_0 \rvert}`$ gives the factor $`\mathbb{E}[\eta^{-\lvert J_0 \rvert}; \lvert J_0 \rvert \le K_1]`$ in place of $`\eta^{-K_1}`$, and the tail is summed exactly.

Put $`\varepsilon^0_{\mathrm{b}} = G^0 + \Pr[\lvert J_0 \rvert \gt K_1]`$ and $`\varepsilon_{\mathrm{b}} = \frac12\sum_U G_U + \varepsilon^0_{\mathrm{b}}`$, with the bounds in place of $`G_U`$ and $`G^0`$. The script evaluates the means of step 4 from above, in integers or in doubles with outward slack. $`\square`$

### The theorem

The ring $`\mathbb{K} = \mathbb{F}_q[Z]/(Z^{2e_\alpha} - 7)`$ is a field for $`e_\alpha = 6`$ and 9, since $`q \equiv 1 \pmod{12}`$ and 7 is neither a square nor a cube modulo $`q`$, and $`\alpha`$ lies in its subfield of $`q^{e_\alpha}`$ elements. Round 3 carries the locks of the base, round 4 is the check round and round 5 the last. Put $`\Delta = \sum_c \chi_c(\nu_c - \nu^\ast_c)`$ over the band. A chain is false if $`\Delta \ne 0`$.

**Theorem 2.** For keys of the form *band*, with one row of widths and cap and one $`e_\alpha`$,

```math
\mathsf{Adv} \le R_k\Big[\mathsf{Adv}^{\mathsf{stock}} + \mathbb{E}_\rho\min\big(1, Q_s(\varepsilon_{\mathrm{b}} + 2\varepsilon_{\mathrm{b}}^0 + \tfrac74\varepsilon)(\mathbf{A})\big) + \frac{Q_s}{2^{299}} + \frac{Q_o}{q^{2e_\alpha}}\Big] + \varepsilon_0 + \frac{Q_s}{q^{e_\alpha}} + \frac{Q_o^2}{2^{513}} .
```

<sup>proof</sup> No term in *mask* appears, and the term for ML-KEM-1024 stays in $`\varepsilon_0`$. At $`Q_s = 2^{64}`$ the term $`Q_s/q^{e_\alpha}`$ is about $`2^{-74}`$ or $`2^{-143}`$. For a uniform $`\mathbf{A}`$ and the same $`Q_s = 2^{64}`$, the mean in the bracket is under $`2^{-169}`$, $`2^{-134}`$ and $`2^{-115}`$ in the rows of Table 1.<sup>[computed](../code/calc/gyre/helped_band_distance.py)</sup> These figures, like the terms in $`\mathbf{A}`$ of Lemma 5, are means over a uniform matrix. For a fixed ExpandA, a small mean over $`\rho`$ is a premise.

*Proof.* *Halts.* Read Coll on all calls, as step 1 of HG does, within the term $`Q_o^2/2^{512}`$ of $`\varepsilon_0`$. Beside Hit we add two halts. *Named:* the hash first gives a value of $`\mathsf{kid}`$, $`\mathsf{lab}`$ or $`d_1, \dots, d_4`$ after a call has named it in this role. A call names one such digest, so this costs $`Q_o^2/2^{513}`$. *Cancel:* round 4 closes, in a committee in bounds, with $`\nu^\ast \ne \nu`$ and $`\Delta = 0`$.

*The first lock.* In $`\mathcal{G}'`$ let a whole signer $`j`$ of a committee in bounds also refuse round 4 while the pair $`(d_3, j)`$ has not opened. Then nothing reads the seed of such a pair, and $`V_0 = (E, \xi + 8\mathbf{m}, \mathbf{x} + 16\mathbf{m}')`$ fits degree $`D_0`$, so Lemma 3 of HQ holds with its proof. The refusal changes the game only if the reply names $`g_j`$, as a call would. A wrong seed ends the attempt, so there are at most $`Q_sT`$ such tests. They take the term $`Q_sT/q^{11}`$ of $`\varepsilon_0`$, since calls take only $`Q_o/q^{11}`$. Now a whole signer sends round 4 only after round 3 has closed on $`V^\ast = V(c^\ast)`$. Then all whole signers have formed the true band, since $`o`$ comes from the $`\mathsf{pub}`$ in the label and $`\mathbf{t}`$ from the stored key.

*The second lock.* Each $`\nu_c`$ fits degree $`D_0`$, and $`2D_0 \le D_0 + h + \kappa' - 1 \lt \lvert H' \rvert`$. So Lemma 2 applies to $`\alpha\nu_c`$ and $`a_i\phi`$, and $`\delta = \alpha\Delta`$. A call names one pair, of round 3 or of round 5, since its seed has 11 or $`2e_\alpha \gt 11`$ elements. So by Lemma 4 the term $`Q_o/q^{11}`$ covers both locks. To pay Hit, fix the view before round 5 closes on a false chain. Move the $`\alpha`$ of this attempt by $`\alpha^\circ`$ in the subfield and its veil by $`\alpha^\circ\Delta`$. No show reads them, so Lemma 1 applies, and the one sum that has read them, that of round 4, stays. So $`\theta`$ takes $`q^{e_\alpha}`$ values equally often, and Hit costs $`Q_s/q^{e_\alpha}`$.

*B3 and B4.* Cancel is not paid in B3. It ends the game under a key that counts and is in bounds, so we count it as a win under this key's number $`r`$. The maps of Lemma 4 of HQ keep all signing batches. By Lemmas 1 to 3 the challenger may take the values $`(\xi, \mathbf{m}, \mathbf{m}', u)`$ from a table of its own, drawn at the start for all triples of label, group and slot. From here $`V(c^\ast)`$, Hit and Cancel read these values. The offsets are those of HQ in rounds 1 to 3, the differences of the masks in rounds 3 and 5, and $`\alpha\sum_c\chi_c(\nu_c - \tilde{\nu}_c)`$ in round 4, with $`\tilde{\nu}`$ from the own batch.

Now pay Cancel. When the hash first gives a value $`d_4`$, draw all $`\chi_c`$ for it. Short of Named and Coll they are fresh, and the inputs down the chain fix label, group, slot, $`M'`$, all replies and the key, and so the band, $`\nu`$ and $`\nu^\ast`$. If $`\nu^\ast \ne \nu`$, then $`\Delta`$ is uniform on $`\mathbb{K}`$. This costs $`Q_o/q^{2e_\alpha}`$.

*What the last game reads.* It reads $`\mathbf{w}_1`$ when round 1 closes and $`\psi(c^\ast), \psi'(c^\ast)`$ when round 2 closes. It reads the masks on the band when round 3 closes on true values within the cap, and round 4 reads no more. It reads $`\mathbf{m}`$ when round 5 closes with $`\theta = 0`$. Short of Hit and Cancel $`\nu^\ast = \nu`$ then, and the whole signers have passed step 5 of the circuit on true values. In all other cases a sum that holds masks lies under a stream that never shows. So off the event $`L`$ of step 6 of HG the game reads a prefix of $`\mathcal{W}`$, the view of the circuit with $`\mathbf{m}`$ on acceptance. On $`L`$ it reads $`\mathbf{w}_1`$ and two answers, which are shifts of $`\xi + 8\mathbf{m}`$ and $`\mathbf{x} + 16\mathbf{m}'`$. The offset $`o`$ comes from the own batch and is independent of the table.

*B5.* Fix $`\mathbf{A}`$ and the key, and change one attempt at a time. The middle game answers uniformly on $`L`$. It equals the real game off $`L`$. Whether $`L`$ occurs is decided from $`\mathbf{w}_1`$ alone, and on $`L`$ both games are one function of $`\mathbf{w}_1`$ and a pair of answers. In each game this triple lies within $`\varepsilon_{\mathrm{b}}^0`$ of uniform, so the step costs $`2\varepsilon_{\mathrm{b}}^0`$. The middle game and the simulation are one function of $`\mathcal{W}`$ and independent uniform answers. By Lemma 5 and the proof of [Theorem 4 on band opening](band-opening.md#the-theorem), the real and the simulated $`\mathcal{W}`$ lie within $`\varepsilon_{\mathrm{b}} + \kappa_0\varepsilon/2 + 2^{-299}`$. The last simulation reads no key and calls the stock signer at most once for each attempt, on a message that is signed. $`\square`$

## 5. Reuse of nonces

In the third form a later batch may take over the nonce of an earlier attempt whose $`\psi`$ never opens, which is called its donor. The proof first shows that the attempts on one nonce form a chain (Lemma 6). It then shows that the nonce can be changed while the view is kept, apart from the sums that close in the chain, provided the last attempt of the chain is not void and no helper outside $`C`$ enters it (Lemma 7).

The form has rules 1 to 8 of [section 7 of HG](gyre-helped.md#7-reuse-of-nonces). An *attempt* is a slot of a group in a batch that a whole helper has passed. A helper *enters* an attempt when it moves the mark that names it (rule 4). Round 2a opens $`\psi'`$, and round 2b opens $`\psi`$. $`C`$ holds the parties that are corrupt at the end of a view.

**Theorem 3.** With reuse, $`\mathsf{Adv} \le R_k[\mathsf{Adv}^{\mathsf{stock}} + 3Q_s\mathsf{Adv}^{\mathsf{mask}} + \varepsilon_s] + \varepsilon_0`$. Here $`Q_s`$ counts the attempts on which a whole signer sends round 1, so each entry of a nonce counts apart.<sup>proof</sup>

*Stages B1 to B3.* Tag covers vouches, and Coll covers $`\mathsf{rid}`$ with its donors and its number of groups. An old polynomial is a kept value of a batch that the helper has passed. So short of False it fits on the helpers that are whole now, its points stand before each coin, and the check has the bad sets of [section 6 of HQ](gyre-helped-quantum.md#6-the-halts). Lemma 3 of HQ reads kept values only, with the fourth digest for $`d_3`$. Key generation has no donor, so Lemma 4 of HQ stands. From here each view has no halt and a committee in bounds.

**Lemma 6 (chains).** (a) A helper outside $`C`$ enters an attempt at most once, and if $`A`$ is the donor of an attempt $`A'`$, all these helpers have entered $`A`$ under the $`\mathsf{rid}`$ of $`A'`$. So the attempts on one nonce form a *chain* $`A_0, A_1, \dots`$ at one slot, in distinct batches, with one $`\xi \in [0, q)^{1280}`$ and $`l = \xi \bmod 8`$ if $`A_0`$ is not void. (b) If a whole helper enters $`A`$, rounds 2b and 3 of $`A`$ never close. (c) Number the attempts by their first message of round 1 from a whole signer. An attempt that settles has a lower number than each later attempt of its chain that has one.<sup>proof</sup>

*Proof.* (a) Short of Again and Coll a helper joins a $`\mathsf{rid}`$ once. So it forms a mark that names $`A`$ once, and an entry moves this mark for good. A pass needs the echoes of all whole helpers on a digest that starts at $`\mathsf{rid}`$, which fixes the donors, so each of them took a task with these donors. Donors are distinct, a slot has at most one, and an entry follows the helper's pass of the donor's batch. The shows of rule 5 are relations of a sound batch, so they carry $`\xi`$ and $`l`$ on.

(b) The helper holds vouches of $`T`$ distinct holders, so of some $`i \notin C`$, on a label that names the $`\mathsf{rid}`$ and group of $`A`$. This $`i`$ took the label, and whole signers take at most one label on a group (step 3 of HG). It takes $`A`$ once, and it never both vouches and sends $`[\psi]`$. A round closes only after $`i`$ has sent it.

(c) Let $`A`$ have a successor and settle, perhaps late, when a signer that has not sent is corrupted. Then $`i`$ of (b) sent round 1. It did so before it vouched, so before the successor's batch began. $`\square`$

**Lemma 7 (a nonce moves down its chain).** Let $`A_0, \dots, A_t`$ be a chain whose last attempt is not void and is entered by no helper outside $`C`$. For all $`\xi, \xi'`$ there is a bijection from the tables that give the view with the nonce $`\xi`$ onto those that give it with $`\xi'`$, apart from the sums that close in $`A_0, \dots, A_t`$. It keeps all other values of attempts, and all halts.<sup>proof</sup>

*Proof.* By rule 3 no slot of the chain is void. By Lemma 3 fix for each $`A_n`$ a bijection from the valid constants for $`\xi`$ onto those for $`\xi'`$ that keeps $`(\mathbf{m}, \mathbf{m}', u)`$, and move the group of $`A_n`$ by the map in the proof of Lemma 1. The kept polynomial $`P_n`$ of $`\xi`$ in this group moves by $`\Pi = (\xi' - \xi)\Lambda_s`$, and that of $`l`$ alike. Helpers outside $`C'`$ read $`P_n`$ later only as $`W_PP_n`$, in a show of rule 5 and in its relation, and all that send under one $`\mathsf{rid}`$ use one $`W_P`$ for each group, since $`W_P`$ reads the donors alone and no opened value or void.

In the group of $`A_{n+1}`$ the message of this show moves by $`W_P\Pi - \Pi`$, since its mask moves by $`\Pi`$. This has degree below $`M`$ and vanishes on $`C'`$ and on all slots, so the proof of Lemma 1 holds with $`P_n`$ among the factors that fit. In each other group $`W_P(s) = 0`$, by Lemma 6 (a) for $`n \lt t`$ and by the premise for $`n = t`$, and at $`\kappa = 1`$ there is no such group. There $`W_P\Pi`$ vanishes on $`C'`$ and on all slots. So steps (i) and (ii) in the proof of Lemma 4 of HG keep all messages, whether the batch passes or not, and under each name of a split task. Moves of several $`P_n`$ in one batch add. A helper that enters and is corrupted later lies in $`C'`$, where nothing moves. Moves keep fits, relations and messages, and so the halts. $`\square`$

*Stage B4.* When an attempt settles, the challenger draws $`(\mathbf{m}, \mathbf{m}', u)`$ afresh, takes $`\xi`$ *from the slot*, forms $`\mathbf{x}`$ and $`E`$, and adds the offsets of section 8 of HQ. Call this game $`H_0`$. Lemmas 1 to 3 give each view at least its former chance. These moves keep $`\xi`$ and $`l`$, so no kept polynomial of either moves.

*Stage B5.* In $`H_k`$ the attempts with numbers up to $`k`$ are simulated as in step 6 of HG, and show their views round by round. Let $`L`$ be the event that round 2a of attempt $`k`$ closes on a false $`E^\ast`$, $`Y`$ the event that a helper outside $`C`$ enters it, and $`\mathsf{win}`$ a win. The middle game $`M_k`$ is $`H_{k-1}`$, but attempt $`k`$ draws its $`\xi`$ *apart* from the slot and answers uniformly on $`L`$. In these games each earlier attempt of its chain is simulated or never settles, by Lemma 6 (c), so by Lemma 2 the sums that close there read nothing of the slot. Attempt $`k`$ is not void, since signers drop void slots, and off $`Y`$ it has no successor. So by Lemma 7,

($`\ast`$) a view off $`Y`$ keeps its chance if attempt $`k`$ draws $`\xi`$ apart, whatever rule forms its answers from $`\xi`$, the view and fresh coins.

Hence $`\mathsf{win}`$ off $`L \vee Y`$ has one chance in $`H_{k-1}`$ and $`M_k`$. The solvers $`\mathcal{B}_1`$ and $`\mathcal{B}_2`$ make their own key, run all whole parties, and so know slots and halts. When attempt $`k`$ settles they put $`\mathbf{x} = 16(\mathbf{A}\mathbf{y}_0 - \mathbf{b} + \gamma_2) + u`$ for their sample $`\mathbf{b}`$, and then play $`H_{k-1}`$ and $`M_k`$. They output 0 at a halt, when the committee leaves its bounds, and once round 2b closes off $`L`$, which bars $`Y`$ by Lemma 6 (b). So they never need $`\mathbf{m}`$, which opens only on a true claim. At the end they know $`C`$, and output 1 on $`\mathsf{win} \wedge (L \vee Y)`$. On a true sample $`\mathcal{B}_1 - \mathcal{B}_2`$ is thus $`\Pr_{H_{k-1}}[\mathsf{win}] - \Pr_{M_k}[\mathsf{win}]`$.

On a uniform sample $`(\mathbf{w}_1, \mathbf{x})`$ is uniform given $`D`$, $`\xi`$ and all tables. On $`Y`$ only rounds 1 and 2a can close, so both solvers show uniform values that do not read $`\xi`$. On $`L`$ off $`Y`$, ($`\ast`$) lets $`\mathcal{B}_1`$ draw $`\xi`$ apart, and its answers are uniform too. So the two agree. In $`M_k`$ attempt $`k`$ reads only $`D`$ of its batch, so $`\mathcal{B}_0`$ of step 6 passes to $`H_k`$ unchanged. The game $`H_{Q_s}`$ reads the key only through the signing oracle, once for an attempt that has settled. $`\square`$

## 6. Limits

- The three forms cannot be mixed. A committee fixes one form for its key, and each theorem above holds only for keys of that form. Under band opening, reusing nonces discloses the key. [Section 7 of HG](gyre-helped.md#7-reuse-of-nonces) presents this case, and the script that accompanies it recovers the key on an ideal engine.<sup>[measured](../code/calc/security/attacks-gyre-helped-band-reuse.py) on an ideal engine</sup> [Table E of HG](gyre-helped.md#9-inputs-of-the-forms-with-no-code) explains the purpose of each rule of the three forms.
- The game never clones a process or resets one to an earlier state. [The results on state reset or cloning](gyre-helped-resets.md) apply to the base form only.
- Queries are classical.
- The terms in $`\mathbf{A}`$ (those of $`\varepsilon_s`$ in Theorems 1 and 3, and those of Lemma 5 and Theorem 2) are small in expectation over a uniform matrix. For a fixed ExpandA, a small expectation over $`\rho`$ is an assumption.
- As in the base, the terms of [the steps to FIPS 204 as written](gyre.md#6-reduction-to-fips-204) are added to the bound.
