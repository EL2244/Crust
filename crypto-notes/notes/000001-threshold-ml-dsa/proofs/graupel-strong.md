# Graupel: one signature for each released attempt

This file proves strong unforgeability of Graupel. It modifies the [signing proof](graupel.md) at the first and last steps only, and borrows that proof's model, notation and games, so the signing proof should be read first.

Graupel is strongly unforgeable: if $`k`$ attempts on a message have been released, at most $`k`$ valid signatures on that message can be shown, with signatures compared byte for byte. A nonce paired with a challenge makes an *attempt*. The setting matches the signing proof, with static corruption, a dealt key and classical queries. [Section 6](#6-with-no-dealer) puts key generation in the dealer's place, and [section 7](#7-quantum-queries-and-lean) turns to quantum queries. The proof ends in the same places as the signing proof: SelfTargetMSIS, or a key-only forgery of stock ML-DSA-65 (unmodified FIPS 204). On top of these comes one MSIS instance, the same one that already underlies the strong unforgeability of stock ML-DSA-65.

The bound of the signing proof says nothing about a second signature on a message that was already signed. That proof's last reduction writes the hash at all 16 ranked points of any attempt that will pass, and a signature at one of those points then gives it no solution to any problem. In this file's reduction only the picked point is written, and the true hash answers at the other 15. With good probability a second signature is then at a point left unwritten, or at the same point as another signature, and in that second case the two differ by an MSIS solution. The bound has one term more, with the same factors.

There is no table of inputs here: no step is added, and no party's inputs change. Parties carry out the steps of [the specification](../specs/graupel.md#12-the-protocol), under the tables for [a deal](graupel.md#13-the-dealer-its-reports-and-new-deals) and for [hosts](graupel-keygen.md#13-hosts-operators-and-readers). Most of the numbers are outputs of two scripts: [filter_rate.py](../code/calc/graupel/filter_rate.py) and [strong_quantum.py](../code/calc/graupel/strong_quantum.py).

## 1. The notion

The *point* of a valid signature on $`M'`$ is the string $`\mu \Vert \mathbf{w}_1`$ that Verify hashes. The *picked point* of an opened attempt is the ranked point at which its least honest signer reads $`\tilde{c}`$, and its message is the one that this signer approved. The adversary outputs a message $`M^\ast`$ and a list of at most $`Q_s + 1`$ byte strings. $`Q_h`$ counts the calls that verify them. The list is a *strong forgery* if it holds

- (a) a valid signature on $`M^\ast`$ whose point is the picked point of no released attempt on $`M^\ast`$, or
- (b) two different valid signatures on $`M^\ast`$ with one point.

Hence at most $`k`$ signatures can be shown on a message with $`k`$ released attempts: if there are $`k + 1`$ different ones, two of them share a point or one of them is outside the $`k`$ picked points. The case $`k = 0`$ is the forgery of the signing proof. Comparison is byte for byte, so a different hint or a different encoding makes a different signature.

Which signature a release leads to is not fixed by the notion, since corrupt signers add an unchecked part to $`\mathbf{w}`$ and the coordinator completes $`\mathbf{z}`$. The notion says only that they find at most one for each release. In the strong form of the [definitions](../specs/definitions.md) a signature is identified by $`\tilde{c}`$ and not by its point, and section 5 proves that this form follows.

## 2. The theorem

One problem joins the list of assumptions. $`\mathsf{Adv}_{\rm msis}`$ is the chance to find $`(\mathbf{a}, \mathbf{b}) \ne 0`$ with $`\mathbf{A}\mathbf{a} + \mathbf{b} = 0`$ and infinity norm at most $`\max(2(\gamma_1 - \beta), 4\gamma_2 + 2) = 1{,}048{,}184`$, for a uniform $`\mathbf{A}`$. This is the instance under strong unforgeability of stock ML-DSA-65 ([Kiltz, Lyubashevsky and Schaffner, 2018](https://eprint.iacr.org/2017/916), section 4.5). It therefore stands on rung 2, the lattice problems of ML-DSA-65 itself.

**Theorem 1.** Take the model and the correct-evaluation assumption (Hypothesis E) of the signing proof, and let $`\mathsf{bound}`$ be the right side of its Theorem 1, with $`F_5 = 2^{1.21}`$ and with either ending. Then

```math
\Pr[\text{strong forgery}] \le \mathsf{Adv}_{\rm msis} + \mathsf{bound} .
```

This also holds after the tampering of its section 8, if the correct-evaluation assumption covers each table that passes the abort there, and with its added term for a seeded key.<sup>[proof](#5-one-write)</sup> The solver for MSIS runs the real game once. The last reduction makes at most $`48Q_s`$ more calls of $`H`$ than the game. With several deals the factor of its section 13 multiplies the whole right side, $`\mathsf{Adv}_{\rm msis}`$ included.

For one deal, the loss on MSIS is zero bits and the loss on the other problems does not grow. If the proof ends in key-only forgery, the security of the core (the distribution of the signature itself) comes down to stock ML-DSA-65 and this one instance. That instance we [cannot derive](key-only.md#4-notions-that-count-releases) from stock strong unforgeability.

## 3. Two signatures at one point

**Lemma 1.** Case (b) has chance at most $`\mathsf{Adv}_{\rm msis}`$.<sup>proof; [Lean](../lean/Common/KeyOnly/Statement/OneMore.lean) for an ideal signer</sup>

*Proof.* This is Lemma 4.9 of [Kiltz, Lyubashevsky and Schaffner](https://eprint.iacr.org/2017/916), on bytes. One point gives one $`\tilde{c}`$ and one $`c`$. Put $`\mathbf{r} = \mathbf{A}\mathbf{z} - 2^{13}c\mathbf{t}_1`$. In each coefficient UseHint gives the high bits of $`\mathbf{r}`$ at hint 0, and these plus or minus 1 modulo 16 at hint 1. So $`\mathbf{r}`$ and $`\mathbf{w}_1`$ fix the hint. FIPS 204 decodes $`\mathbf{z}`$ one to one, and refuses each encoding of a hint but one (Algorithm 21). Hence two different signatures at one point have $`\mathbf{z} \ne \mathbf{z}^\ast`$. Both $`\mathbf{r}`$ and $`\mathbf{r}^\ast`$ lie within $`2\gamma_2 + 1`$ of $`2\gamma_2\mathbf{w}_1`$, and $`\mathbf{A}(\mathbf{z} - \mathbf{z}^\ast) = \mathbf{r} - \mathbf{r}^\ast`$. So $`(\mathbf{z} - \mathbf{z}^\ast, \mathbf{r}^\ast - \mathbf{r})`$ is a solution.

The solver plants its matrix at a uniform $`\rho`$ before the first query, draws all else as the dealer does, and plays the real game. This is exact, since the key test reads $`\mathbf{s}`$ alone. A seeded key is replaced first, once for both cases. $`\square`$

## 4. How often does a pick exist?

The new reduction needs a pick among the true values at the ranked points. A 48-byte string *passes* if its challenge under $`H`$ passes the filters. Call the values of $`H`$ on 48-byte strings a *good table* if a share of 1/25 or more of these strings pass.

**Lemma 2.** A string passes with chance at least 0.064. The table is good except with chance $`2^{-375}`$, and on a good table 16 uniform strings hold a pick with chance at least 0.479.<sup>proof, [computed](../code/calc/graupel/filter_rate.py); [Lean](../lean/Graupel/Filter/Main.lean) for the first claim, at 0.035 in place of 0.064</sup>

*Proof.* If its 256 bytes suffice, SampleInBall gives a uniform $`c`$ of weight 49. We bound each filter in exact arithmetic.

1. The sum $`\sum_{0 \lt k \lt 128}(cc^\ast)_k^2`$ has mean 1,171.39 and deviation 201.09. For the second moment, expand $`(cc^\ast)_k^2(cc^\ast)_l^2`$ and keep the products in which each place occurs an even number of times. Cantelli's inequality bounds the chance of 1,251 or more by 0.8646.
2. The terms of $`(cc^\ast)_k`$ are the edges of cycles on the 256 places. Edges between nonzero places carry independent signs, unless they fill a cycle. The exact distributions give 0.0044 for all $`k`$ together.
3. All roots give $`\lvert c\rvert^2`$ one distribution, and Newton's identities give its first 40 moments. A polynomial of degree 40 that lies above the indicator of $`[391.99, \infty)`$ has mean under 0.000521, so 128 roots cost under 0.0667.

These sum to less than 0.936. The $`2^{384}`$ strings pass independently, so Chebyshev's inequality bounds the chance of a share under 1/25, and $`1 - (24/25)^{16} \gt 0.479`$. $`\square`$

Sampling places the true probability at 0.69 or so.<sup>[computed](../code/calc/graupel/robust_losses.py)</sup> The proof uses nothing beyond a pick being at least as likely as a rejection.

## 5. One write

Let $`W`$ be case (a). Games 1 to 12 of the signing proof bound any event that is false at an abort and that each reduction can test. $`W`$ reads the list, the oracle $`H`$ at the calls of Verify, the picked points and the set of released attempts. Each reduction there computes these. It reads no unlock string, and it reads $`\mathbf{e}_\Gamma`$ only through verdicts. So it remains to bound $`W`$ in Game 13. Put $`p^+ = 0.5675`$.

**The simulator.** It draws $`\mathbf{e}_\Gamma`$ and aborts if its norm exceeds 1,000. Then $`p_0(v)e^{-\theta_\Gamma} \le p^+`$ for each $`v`$ and each filtered $`c`$, by Theorem 3(a) there. At each last opening with one view it tosses a coin $`d`$ that is 1 with chance $`p^+`$.

1. If $`d = 0`$, it draws the honest part of $`\mathbf{w}`$ uniformly and takes the 16 values $`u`$ at the ranked points. If they hold a pick, it draws $`v`$ from $`\mathcal{V}`$ and puts $`b = 0`$.
2. If $`d = 1`$, it draws 16 private uniform streams $`o`$. If they hold no pick, it draws the honest part uniformly and *writes* all of $`o`$ at the ranked points.
3. Otherwise let $`c`$ be the challenge of that pick. It draws $`v`$ from $`\mathcal{V}`$, and puts $`b = 1`$ with chance $`p_0(v)e^{-\theta_\Gamma}/p^+`$. It forms the honest part as Game 13 does, uniform for $`b = 0`$ and $`\bar{\mathbf{A}}\bar{\mathbf{z}}_h - c\mathbf{t}`$ for $`b = 1`$, and takes the values $`u`$ at the ranked points. If $`u`$ holds a pick, it writes the picked stream of $`o`$ over that point alone. If not, it writes all of $`o`$.

In *Game F* the values $`u`$ are fresh uniform streams, which the game programs first, as Game 7 does. In *Game R* they are read from the challenger's oracle. In both, a point is *written* if step 2 or 3 writes it. Let $`W^\circ`$ be the event that the first signature of the list that meets (a) has an unwritten point.

**Lemma 3.** (i) Up to the new abort, Game F is Game 13. (ii) $`\Pr_F[W^\circ] \ge (\Pr_F[W] - 2^{-300})/F_5`$ for $`F_5 = F_2^2/(1 - p^+)`$. (iii) $`W^\circ`$ has the same chance in Games F and R. (iv) In Game R, $`W^\circ`$ gives a solution of SelfTargetMSIS, or a key-only forgery if $`(\rho, \mathbf{t})`$ is a stock key.<sup>proof; one attempt [computed](../code/calc/graupel/strong_quantum.py) on a small model</sup>

*Proof.* (i) Let $`f`$ be the 16 values that stand at the ranked points after the writes. Among uniform lists that hold a pick, the picked value is uniform on the passing ones, and independent of its rank and of the other values. So in step 3 both branches give $`f`$ the distribution of a uniform list with a pick, given the picked value. A value that passes is written over one that passes, so the rank of the pick stays. In step 2, $`f`$ is $`o`$ itself. Hence $`f`$ is uniform for both values of $`d`$, and $`b = 1`$ has chance $`p^+ \cdot p_0(v)e^{-\theta_\Gamma}/p^+`$ given $`f`$ and $`v`$. The honest part reads $`f`$ only through $`c`$, as in Game 13.

(ii) Fix a smooth $`\mathbf{A}`$, a good table, $`\Gamma`$ and all blocks. Let $`g`$ be the bit that says whether $`u`$ holds a pick in step 3. A *lazy* game opens a uniform value with 16 fresh values, and draws $`v`$ if they hold a pick. It draws $`b`$ only when the lock is agreed with $`\delta = 0`$, and on $`b = 1`$ it draws $`\bar{\mathbf{z}}_h`$, averaged over $`\pmb{\epsilon}`$, given the opened value. It draws all other bits $`b`$, and all $`d`$ and $`g`$, at the end, from their distribution in Game F given $`f`$, $`v`$ and the bits drawn before.

No message reads $`d`$ or $`g`$. No other message reads $`b`$: they are uniform under pads, and a false $`v'`$ shuts the lock for both values of $`b`$. By Convolve and both sides of Coset, an opened value $`\bar{\mathbf{A}}\bar{\mathbf{z}}_h - c\mathbf{t}`$ is uniform within the factor that Lemma 8 there pays. So the two games give each history, with its hidden bits, the same chance within $`F_2^{\pm1}`$.

In the lazy game the released attempts are known before the last draws, and so is the signature that $`W^\circ`$ names. By the abort of Game 7 its point is ranked for at most one attempt. If there is none, the point is unwritten. Table 1 treats the other cases. Each chance is at least $`1 - p^+`$. The term $`2^{-300}`$ covers a matrix that is not smooth, a table that is not good and the new abort.

**Table 1.** The chance that the point is unwritten, given the history.

| The attempt | The point is unwritten if | Chance |
|-|-|-|
| has no pick | $`d = 0`$ | $`1 - p^+`$ |
| is not released, and $`b`$ is not drawn | $`d = 0`$ | $`1 - p^+`$ |
| is not released, and $`b`$ was drawn as 0 | $`d = 0`$ | $`(1 - p^+)/(1 - p_0(v)e^{-\theta_\Gamma})`$ |
| is released, so the point is not its pick | $`g = 1`$ | at least 0.479 (Lemma 2) |

A released attempt on another message has another $`\mu`$, by the abort of Game 2. An agreed lock with $`\delta = 0`$ and $`b = 1`$ is a release, by Lemma 1 there. The coin $`d`$ is independent of $`f`$ and $`v`$ by (i), and $`g`$ is independent of $`f`$, $`v`$ and $`b`$.

(iii) The abort of Game 7 ends the game if a ranked point was queried or programmed before. Otherwise the oracle's values there are unread, and so fresh and uniform.

(iv) Written points have 832 bytes and begin with a $`\mu`$ that is not $`\mathit{tr}`$. So Verify reads the challenger's values at $`\mathsf{pk}`$, at $`\mathit{tr} \Vert M^\ast`$, at $`\tilde{c}`$ and at the unwritten point. Section 5.7 there turns the signature into a solution. $`\square`$

*Proof of Theorem 1.* Lemma 3 gives $`\Pr_{13}[W] \le F_5\mathsf{Adv}_{\rm stmsis} + 2^{-300}`$, as Lemma 10 there does for the weaker event. The sums of the signing proof and Lemma 1 finish it. The tampering changes the drift of $`\Gamma`$ by a vector that the simulator knows, of norm at most 11,900, which Theorem 3(a) still covers. $`\blacksquare`$

*Marks.* Let a signature be marked by $`\tilde{c}`$. A signature whose mark no released attempt has meets (a). Two signatures with one mark meet (b) or (a), unless two released attempts have different picked points and one $`\tilde{c}`$. In Game 7 these values are fresh, so this adds $`(16Q_s)^22^{-385} \le 2^{-257}`$ to $`Z`$.

No part of the simulator can be dropped. The acceptance probability has a slight dependence on $`c`$, through $`\theta_\Gamma`$, which forces the coin $`d`$ to be drawn first and thinned. Picks would be too frequent without the write in step 2 and too rare without the last branch of step 3. The simulator adapts [condition (A4)](key-only.md#4-notions-that-count-releases), which draws a passing $`\tilde{c}`$ directly. The simulator's two branches that write all 16 values make a draw from 16 strings exact. [Moulin's strong form](moulin-strong.md) employs (A4) as it stands, with a search over 4,096 strings.

## 6. With no dealer

Take the model of the [proof for key generation](graupel-keygen.md). An attempt is *answered* there once all its honest signers have sent R3 on the same pad inputs.

**Theorem 2.** Theorems 1 and 3(a) of that proof bound strong forgery, with $`\mathsf{win}^\ast + \mathsf{Adv}_{\rm msis}`$ in place of $`\mathsf{win}^\ast`$, in two forms. (i) In case (a), read *answered* for *released*. (ii) Let each committee that runs key generation have $`T`$ or more honest parties. Let $`\mathsf{ok}'`$ be the value at 0 of the polynomial through the shares $`\mathsf{ok}^{(i)}`$ of the $`T`$ least of them, in the session that made the key. Read $`v`$ and $`b`$ by rounding the phases under $`\mathsf{ok}'`$ of the least honest signer's $`\mathsf{ct}_v`$ and $`\mathsf{ct}_{1-b'}`$, and keep *released*. With a share missing, nothing is released. Form (ii) also moves the ordinary notion of that proof to the release.<sup>proof</sup>

*Proof.* (i) Honest signers compute the pick in R2, so the event reads messages and honest views alone. A released attempt is answered, so after $`\mathsf{KG}^\ast`$ the event lies inside strong forgery. Lemma 0 there carries Theorem 1 over. The solver for MSIS draws $`\omega_1`$ itself and plants its matrix at $`\rho`$, which is exact.

(ii) From Game 1 on, all honest parties hold a share once one of them stores. Each reduction of Games 1 to 3 plays them all and holds these shares. A share reads messages, draws after the final check and streams of round 24 under honest pair keys. The engine reads none of these streams, by its fact (F4), so they count as draws after the final check. So do an uploader's own masks, which nothing reads before round 23. A share also reads streams under keys shared with corrupt parties, which keep their real code and which the engine's simulator reads too. So the proof of its Theorem C admits the event. In Game 5 item (v) is true at a store, so $`\mathsf{ok}' = \mathsf{ok}`$, and the event reads $`\mathsf{ok}`$ from there on. Lemmas 5 to 7 compare joint masses, secrets included. At Game 3 of the signing proof, the correct-evaluation assumption makes the rounded phases equal to the plaintexts, so $`\epsilon_E`$ is paid once. $`\square`$

Around half of the answered attempts fail the test,<sup>[computed](../code/calc/graupel/accept_rate.py)</sup> so that in honest runs form (i) excuses about twice as many points as a count of releases would, and under false values $`v'`$ it excuses points for which no release exists.

[Another file](graupel-release.md) takes both notions to the release for any number of honest parties, read on the key that the table holds, at an added $`2^{-344} + 2^{12}\mathsf{MLWE}_6`$ and with [slower reductions](graupel-release.md#7-time-and-limits).<sup>[proof](graupel-release.md#2-the-theorems)</sup>

## 7. Quantum queries and Lean

Against quantum queries, both theorems hold with the terms of [the quantum proof](graupel-quantum.md). Nothing changes in Lemmas 1 and 2 or in parts (i), (ii) and (iv) of Lemma 3, and part (iii) is now one more application of reprogramming.

The three general steps have Lean proofs for an ideal signer: the step to MSIS, the factor for a hidden verdict and the undoing of writes ([Common/KeyOnly](key-only.md#8-what-lean-covers)). On Graupel itself Lean proves the ordinary notion ([section 10 there](graupel.md#10-what-does-lean-cover)).

Using the simulator of this file, there is a Lean proof of the form with marks, counted at the last message ([StronglyUnforgeableAtLastMessage](../lean/Graupel/Statement/Strong/Claim.lean#L73 "Graupel.StronglyUnforgeableAtLastMessage")), for a dealt key and for classical and quantum queries. This form departs from the notion of section 1 in two respects.

First, an attempt is treated as answered also if the builds of its honest signers hold different ciphertexts, and the adversary wins by showing a valid signature whose $`\tilde{c}`$ was picked by no *answered* attempt on the message, or two valid signatures under the same $`\tilde{c}`$. Under this rule the mark of an answered attempt that failed is still excused, and one request can excuse up to 56 marks with no release.

Second, a term for collisions on 48 bytes enters the bound, which is then the bound of the ordinary notion at the last message, plus MSIS, plus this term. In contrast to the $`2^{-257}`$ of section 5, this term grows with the number of queries. For quantum queries it is near $`DQ^2/2^{378}`$. At $`Q = 2^{128}`$ and depth $`D = 2^{64}`$ this evaluates to $`2^{-58}`$, which exceeds the other terms of Lean's bound by two bits and the figure in the quantum proof by four.

[OneMoreUnforgeable](../lean/Graupel/Statement/OneMore/Claim.lean#L34 "Graupel.OneMoreUnforgeable"), a weaker form, counts signatures against the same answered attempts, so that each such attempt excuses one signature at an arbitrary point. [Corollaries](../lean/Graupel/Statement/StrongCorollaries.lean) bring LWE, MLWE and SelfTargetMSIS into both forms. A Lean proof shows that a string gets through the filters with probability 0.035 or more ([Rate](../lean/Graupel/Filter/Statement.lean#L17 "Graupel.Filter.Rate")). On tables with a share of 0.0349 this makes a pick occur with probability above $`1 - p^+`$, and the probability of a bad table is $`2^{-359}`$. The claims above work with 0.035 and set aside $`2^{-300}`$ for a bad table.

Through other reductions Lean also counts by releases, for a dealt key and for classical and quantum queries. For [the notion of section 1](../lean/Graupel/Release/Strong/Main.lean#L13 "Graupel.unforgeable_by_points") it proves, on decoded signatures, a bound in the form of Theorem 1, at a cost of 11 more hash calls for each listed string. This bound has no term for collisions on 48 bytes. The [one-more form](../lean/Graupel/Release/Strong/Main.lean#L9 "Graupel.one_more_unforgeable_at_release") and [a list with a mark that no released attempt has](../lean/Graupel/Release/Strong/Main.lean#L11 "Graupel.list_unforgeable_at_release") both go without such a term, and the [form with marks](../lean/Graupel/Release/Strong/Main.lean#L7 "Graupel.strongly_unforgeable_at_release") pays it. These games take $`v`$ and $`b`$ from the ciphertexts, and any one of them, read in the clear, [costs ε<sub><i>E</i></sub> once more](../lean/Graupel/Release/Strong/Main.lean#L15 "Graupel.strong_release_in_clear"). The key from seeds is brought into all of them by way of two more oracles ([by points](../lean/Graupel/Release/Strong/Main.lean#L23 "Graupel.seeded_by_points"), [the others](../lean/Graupel/Release/Strong/Main.lean#L25 "Graupel.strong_forms_seeded")). For quantum queries it is brought in through a root form that may double an advantage ([by points](../lean/Graupel/Release/Strong/Main.lean#L24 "Graupel.quantum_seeded_by_points"), [the others](../lean/Graupel/Release/Strong/Main.lean#L26 "Graupel.quantum_strong_forms_seeded")).

The notion of section 1 also holds [after the tampering](../lean/Graupel/Tamper/Strong/Main.lean#L4 "Graupel.by_points_after_tampering") and [after the ideal key generation](../lean/Graupel/IdealKeygen/Strong/Main.lean#L6 "Graupel.by_points_after_ideal_keygen"). These games depart from the written ones at listed points. In them, a list wins only if every row has short errors. In the game after the ideal key generation, five terms (MSIS among them) are non-vacuous only if the named sampler is a program, and there the notion also holds [with random functions](../lean/Graupel/IdealKeygen/Strong/Main.lean#L10 "Graupel.by_points_random_functions_after_ideal_keygen"), for classical queries and seeds drawn apart. [The one-more form](../lean/Graupel/Turns/Keys/Strong/Main.lean#L11 "Graupel.Turns.Keys.strong") holds after either game, for both classical and [quantum](../lean/Graupel/Turns/Keys/Strong/Main.lean#L12 "Graupel.Turns.Keys.quantum_strong") queries.

Across resharing, the notion of section 1 holds [from a dealt key](../lean/Graupel/Reshare/Strong/Main.lean#L26 "Graupel.Reshare.by_points"). After the ideal key generation it holds both [with real links](../lean/Graupel/Reshare/Strong/Main.lean#L33 "Graupel.Reshare.by_points_after_ideal_keygen") and [with ideal links](../lean/Graupel/Reshare/Strong/Main.lean#L36 "Graupel.Reshare.by_points_ideal_links_after_ideal_keygen"). All of these results are subject to [the limits of these games](graupel-keygen.md#11-what-does-lean-cover).

A coarser form of Theorem 2, (i) and (ii), [is in Lean](../lean/Graupel/Keygen/Joins/Forms/Main.lean#L11 "Graupel.Keygen.Joins.Forms.Main.lists") for one committee, by points and by one more, subject to [the limits of that game](graupel-keygen.md#11-what-does-lean-cover). Lean also contains it [across resharing](../lean/Graupel/Keygen/Joins/Forms/Main.lean#L19 "Graupel.Keygen.Joins.Forms.Main.resharing"), by points, for a variant with second ML-KEM keys, or [with one key](../lean/Graupel/Keygen/Joins/OneKey/Main.lean#L12 "Graupel.Keygen.Joins.OneKey.Main.resharing") at more terms, under the further limits named there.

Under adaptive corruption, the forms by points and with marks at the release are [in Lean](adaptive-quantum-graupel.md#10-time-and-lean), against calls in superposition. These results take the PRF as a random oracle and assume a dealt key or the game after the tampering, in which winning again requires short errors in every row. Classical calls get no sharper bound.

Lean does not cover the following:

- under adaptive corruption, the one-more form, the list with a mark, the count at the last message with no tampering, key generation and resharing;
- the static forms with marks after the tampering or the ideal key generation;
- the other forms across resharing;
- the step to one function $`H`$;
- the step from points to a count of signatures;
- the figures of Lemma 2.

## 8. What is left out?

- Every limit of the signing proof applies. A cloned or reset batch breaks that proof's Lemma 1 and can expose the key. [A test on the crate](../code/experiments/resets/tests/graupel.rs) forges from two signatures.
- The count covers attempts rather than requests. A request that names several attempts can release several, and each produces a separate signature. An approval cannot tie a message to a single signature. It names no attempt. The coordinator can report a pass as a failure and ask again. Other signer sets also sign independently.
- Since a party does not learn whether its attempt was released, it cannot keep this count itself. It can, however, count the attempts it answered.
- Identifiable abort and the robust form are not treated. The strong form under [adaptive corruption](adaptive-quantum-graupel.md#2-the-theorems) is proved in a separate file.

Lemma 1 and the MSIS instance at which it ends are due to [Kiltz, Lyubashevsky and Schaffner (2018)](https://eprint.iacr.org/2017/916). Their argument for standard ML-DSA applies byte for byte to Graupel's signatures.
