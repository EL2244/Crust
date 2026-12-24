# Glaze on a lasting engine key: four steps

Four steps support the proofs of [Glaze on a lasting engine key](../ideas/test-hidden/glaze-lasting-pool.md) and of [Glaze with commitments by one sample](../ideas/test-hidden/glaze-lasting-samples.md), and this file proves each of them.

- Theorem LT1: the bounds of the plain games hold even when the adversary changes the game in three ways. First, it sees each signer's records, or *marks* (the verdicts that a signer writes on a partner's digits), at the moment they are written. Second, it pauses a step right before its act on digits, or a set-up right before its last write. Third, it names the counts that starts hash.
- Proposition LT2: a party that has lost its log may draw a new root key and begin a new log.
- Lemmas LT3 to LT5: the tests on digits hold at 20 to 25 columns, even where marks are lost.
- Lemmas LT6 and LT7: the lemma on hints also holds from its second game back to its first, and with it many samples reduce to few, in the terms that Lemma I7 uses.

Theorem LT1 is proved from the theorem of each plain game, and Proposition LT2 from Theorem 1 of CF. The model of hashes, corruption and queries is stated in Section 1.

## 1. Setting

LP, LS, LX, LY and SM are the files on [sessions](glaze-lasting-pool.md), [the set-up](glaze-lasting-pool-setup.md), [samples](glaze-lasting-samples.md), [levers](glaze-lasting-levers.md) and [the set-up on modules](glaze-lasting-setup-modules.md). CF, LK, QF and LI are those on [the log](glaze-lasting-copies.md), [links](glaze-lasting-links.md), [quantum queries](glaze-lasting-quantum.md) and [instances](glaze-lasting-instances.md). Letters, rules and games are theirs. Lemmas 1 to 4, Theorem 5 and results Q are those of LP, results T, X, Y, SM, M and I those of LS, LX, LY, SM, LK and LI, Lemmas A those of [the joined form](glaze-joined.md), Lemmas F and C those of [Glaze's proof](glaze.md#the-pool-on-the-engine), Lemma J2 that of [the lean statement](glaze-lean.md#2-the-test-of-shortness), and Lemmas 8 to 11 and $`\mathrm{sm}`$ those of [the engine's proof](moulin-unaided-engine.md#3-tools). Results LT, game U and its changes (U1) to (U4) are those of this file. Hashes are random oracles. Corruption is static. Queries are classical, except in Theorem LT1 (b), which takes quantum queries. $`Q_h`$ counts distinct inputs, those of honest calls among them, since a repeated call returns the stored value.

## 2. The plain game under a log

A *base form* is a form that Theorem Q1, Q6, X15 or Y or Corollary Q7 covers, with the set-up of LS, LX or SM. Its *last write* is step 11 of LS or LX, or step 17 of SM. *Game U* is the plain game of the base form with four changes.
- (U1) *Marks show.* Each act on digits shows its list of marks once it is written, also if the step refuses.
- (U2) *A pause before the act.* A step of a pool that tests digits runs in two calls. The first makes the tests that the base form makes on this request before it reads a digit, keeps the message and shows its verdict. On rows these are the tests on pool, block and state, C2 to C4, forms, ranges and the tags of handed messages. On samples they also hold paths and the bound on $`\mathsf{z}`$. The second call is the act, which reads the marks, tests the digits and then makes all later tests, at a time that the adversary names.
- (U3) *A pause before the last write.* The tests on the last reply of a set-up show their verdict. The last write follows at a time that the adversary names, with its test that no store stands, unless a new start has ended the run.
- (U4) *Named counts.* The adversary names the count that a pool or a set-up hashes at its start, new or not. The cap $`R_{\rm s}`$ still counts starts.

A run takes no request in a pause. A failed first call ends the pool or changes nothing, as in the base form (Tables 1 and 5 of LP, Table 6 of LX). These are the changes that the reduction of [Theorem 1 of CF](glaze-lasting-copies.md#4-the-logged-form) makes. The number $`c`$ under which it files a set-up, and the value $`h'`$ under which it files the bytes of a call, are read by no step.

**Theorem LT1.** (a) For each base form the plain bound holds in game U, at the same counts. (b) Against quantum queries Theorem 1 of QF holds in game U on the forms that it covers, at the same counts.<sup>proof, given the theorem of each plain game, at its mark, and as changes to its proof</sup>

*Proof of (a). Games 1 and 2 run in game U.* A count is one field of the hash that turns the 64 fresh bytes of a start into its draws. No other step reads it but a test against the cap, which only refuses. Game 1 replaces the output by fresh bytes. The term $`\mathsf{Chan}`$, and for the later steps of a set-up the stop on bytes of draws in the proof of Lemma T or $`\varepsilon_{\rm stop}`$ of SM, price a query that holds the bytes of any one run, since tasks repeat. So they stand for all counts.

The other changes of Games 1 and 2 are the rest of Lemma F, the stop of Lemma A3 on collisions and held strings, the first steps of Lemmas A3 (c) and J2, the hop of Lemma 11 (a), the abort at an unsent call secret in the tossed form and the games of key generation. Each replaces a function under a hidden key, forms a value when it leaves, or stops at a query, a collision or a tag. Its reduction runs all steps by their code, so it forms marks and both verdicts. The chance of a stop is read in the later game, where marks read values of random functions, no key, and only samples and trials that were sent. A run still tests one list of tags on untagged inputs at most, since a failed test on tags ends it. (F1) to (F5) read the order of tests inside a run, which stays. Let Game 1 count a string as accepted at the act or at the last write, and let Game 2 refuse each tag of an honest pair that no served run has sent on this input. Neither reading raises a term.

*The pauses go.* Take an adversary $`A`$ in Game 2 with all four changes, and let $`A'`$ play it with (U1) and (U4) alone. When $`A`$ delivers a first call, or the last reply of a set-up, $`A'`$ forms the verdict. These tests read the order of steps so far, sent bytes, hashes of sent bytes and tags. For the last reply they are C2 to C6 on the opening of the check shares, or the tags of an echo in SM. A tag of a member of $`U^\ast`$ is under a key that $`A'`$ holds, and a tag of an honest pair passes just if a served run has sent it on this input.

At a failure $`A'`$ delivers nothing, and it sends nothing more to a run that has ended. At a pass it holds the message back until $`A`$ names the act or the write, and delivers it then. The run has taken nothing in between and a tag that was sent stays sent, so the tests pass again, in any order beside the read of the marks. The step then reads marks, or tests for a store, at the time of game U. If a drop or a new start ends the run first, the message never comes. $`A'`$ calls the oracles at the inputs and times of the tests in game U, so the list of oracle inputs, each at its first use, is the same. Hence both games give one distribution of views, stores and counts.

*Marks.* It remains to tolerate (U1) from Game 2 on. Read the list of marks as one more field of the reply. A mark of $`h`$ on $`j`$ is a function of sent bytes and of the digits and keys of $`h`$ toward $`j`$. Table 1 takes each later hop. $`\square`$

| Hop | What it needs | Why a shown mark leaves it |
|-|-|-|
| Lemma C on set-ups; Lemmas SM1 (b) and SM3 | nothing but the listed steps reads the draws of $`i_0`$ before a pass | Only sessions mark, and they read a set-up through its store. Each reduction runs them by their code. |
| Lemmas T2 and SM4 | ideal transfers, with the rest of the game as the environment | Digits are choices, which the environment gets. Keys of runs stand on other transfers, and no mark reads them. |
| the stops of Lemmas T4 and 1 and of section 4 of LX | one hidden node or leaf for each name | A mark reads the state of the verifier. Price the stop with this state handed out, as toward a corrupt verifier. On rows the tags of an honest pair stay hidden, since its marks are constant by Lemma 1 (e). |
| the aborts on known columns and on digits | digits are uniform on the set that fits the verdicts | Lemmas 1 (c) and X7 (a) take $`M`$ for each pair, given all verdicts of all pairs. A mark is one of these verdicts, and the messages of one prover in one act give one bit. |
| Lemmas T4 (b), T5, X1 (b), SM1 (a), SM2, SM5, and X5 in a set-up | fresh tosses beside new digits | A set-up writes no mark, and marks under other stores read other digits. |
| Lemma T3; part (a) of Theorem SM6 | a premise on the view up to the first honest store of a session | Up to then no mark reads a value of this session. After it each event is allowed. |
| Lemma X3 | only hints and samples read own secret and noise | The game holds all digits and long keys, and its part (d) forms each verdict from these. |
| Lemmas 1 (a), (b) | new covers, pads and hidden leaves | A column test reads none of them. |
| Lemmas 1 (d), 2, 3, X5, X6, Y4 and Y5 | a fresh toss or hash value, given the past | The past holds all earlier verdicts, pair by pair, and they read no later value. |
| Lemmas 4, 8 to 10, X9, Y1 and Y3, the hop on $`\mathsf{sk}`$, the simulator and Corollary 6 | a list of all readers of $`\mathsf{sk}`$, of the hard part and of $`a^{(0)}`$ | Lemma 4 forms each column test from digits and known values, apart from K4, K8 and K9. |
| Games 4 to 8, with Lemmas A8 (c), Q3 to Q5, X13 and X14 | refusals read no secret of the signing key | The simulator holds digits, keys and marks, and they join the past of Lemma Q3. |

**Table 1.** The hops after Game 2. In Lean the strategies of [Lemma 1 (c) and (d)](../lean/Glaze/Lasting/Statement/Columns.lean) and of [Lemma X7 (a)](../lean/Glaze/Samples/Statement.lean) see each verdict of each pair.

*Proof of (b).* Here the pauses stay. Run all steps of QF in game U, where verdicts, marks, counts and times are classical values. Each test makes its calls once, so the counts $`n`$ and $`\ell`$ stay. *Steps 1 to 6* read honest calls, classes of hidden strings and the times at which strings show, pairs and tosses close and lists complete. These are times of replies that leave, and a run sends no reply in its pause. The 64 bytes of a start form a level with the label as its class, beside a stop at equal bytes, so no step reads a count. The number of a start in [Table 2 on transfers](glaze-menu-quantum-transfers.md#4-proof-of-theorem-tr2) is its place in the order of starts. A tag under a hidden key passes only on a tagged input, off a stop that counts honest tests. So a first verdict follows from messages and from calls at cells that are not hidden, and it reads no value that Lemma C, Lemma T3 or Lemma 4 of QF keeps from the view.

*The side game* extracts the hash of a prover in the act. Lemma 3 (a) of QF reads digits pair by pair up to the first failure of the pair, which is what a mark shows. In its part (b) a history in the event has no mark on a pair that $`J`$ meets, and both games draw all other digits. *The main line* runs honest verifiers by their code. Its later hops are exact steps, ratios on draws of the game and solvers that hold all digits, so the reasons in Table 1 serve. $`\square`$

**A new log.** A log is *lost* if no read or write of any of its states passes from some time on. At a word of its caller, by a choice that reads public values and marks only, a party with a lost log draws a new root key from 64 fresh bytes, in an act that is not cloned. It writes this key into its store of $`g`$ and creates a log with no name of a store, no mark and all counts at zero. Under $`g`$ the new log names the signing key that the lost log named, and no drop under $`g`$ is open. The signing key is not one whose rests are checked when a set first meets.

**Proposition LT2.** Let each party outside $`C \cup E`$ take at most $`L`$ new logs, with $`(L + 1)R_{\rm s} \le 2^{10}`$. Read *intact* for each log up to its loss. Then Theorem 1 of CF holds with the plain bound at $`(L + 1)R_{\rm s}`$ starts, at the counts $`Q_a`$, $`Q_s`$ and $`Q_{\rm run}`$ over all logs, and with $`(L + 1)Q_h2^{-255} + Q_h^22^{-510}`$ for $`\varepsilon_{\rm L}`$.<sup>proof, given Theorem 1 of CF</sup>

*Proof.* A query now meets $`L + 1`$ root keys, each drawn apart from all else. Stop also at two equal root keys of a party. This costs under $`m(L + 1)^22^{-257}`$, inside the first term, since $`Q_h`$ counts these draws. Values $`v`$ under two root keys are independent, also at one $`c`$ and one $`r`$. A process under an older root key fails at its next read or write, on the lost log by the premise and on a later log by the tag, and a reply whose write had passed is a delayed message. So the reduction makes a drop when the new log is created, and it delivers nothing more to an open set-up. A new log names a store only by the last write of a set-up that it has noted, whose nonce, sid and name are new, so no older store file loads. Counts repeat from log to log, which Theorem LT1 bears. Each log allows $`R_{\rm s}`$ starts. The other lost fields are stops, which only a fault writes, and the count of attempts, for which $`Q_a`$ stands. $`\square`$

Having started a new log, the party resumes signing after a set-up among all $`N`$. The cap on attempts that its log keeps starts over with the new log, so its caller has to keep a count of new logs.

Proposition LT2 covers the *cores* of CF, which are the base forms with the set-up of LS or LX, with no anchor and no later link. No specification or crate performs the act that makes a new log.

## 3. Tests on digits

Take the setting of [section 4 of LX](glaze-lasting-samples.md#4-lemmas) with $`n`$ columns, $`20 \le n \le 25`$, joined over $`\mathbb{K}`$ as in LX at $`n = 20`$ and as in [section 4 of LK](glaze-lasting-links.md#4-lemmas-and-theorem) above it. So coordinate $`i`$ holds $`n_i \le 5`$ digits at the factors $`1, 2^{11}, 2^{22}, \dots`$ The trees have $`11n`$ levels, and Lemma X1 (b) is read with $`6n`$ for 120 and $`2nm`$ for $`40m`$. Its proof stands, since two vectors on over $`6n`$ levels each would take over $`11n`$.

Let $`h`$ hold keys on a corrupt $`j`$, off the event of Lemma X1 (b). They are stored, off the abort on digits before the store, or under test at step 8 of a set-up or step 5 of a link. Failed tests may leave no mark. Sets $`G'_c \subseteq G_c`$ that hold the digits $`\Delta_c`$ are *large* in the first sense if their product has over $`2^{6n}`$ points, and in the second if one has over 64 digits. For keys under test only the first sense counts, and the digits of a large set also meet the sums on the trees. The proof of Lemma X1 (b) reads these sums and no verdict, so it gives the form of the keys on such sets, with an $`\mathsf{os}_j`$ that is fixed before the weights. Put $`\kappa_1 = \binom{2047n}{2}/63n`$, $`\kappa_2 = \binom{2047n}{2}/63`$ and

```math
B_n = \max\Big(\lceil 2^{11n}/Q\rceil,\ 32\prod_{i \lt 5}\lceil 2^{11n_i}/P\rceil\Big) .
```

**Lemma LT3 (the column test reads sums only).** For one draw of weights and one $`h`$ let $`\mathcal{E}_s`$ be this event: for some $`\bar{u}`$ and some sums, there are large sets in the sense $`s`$ whose digits all meet the sums of their columns, while a place of the test is not straight on them or $`\bar{u}`$ is not true. It has chance at most $`\kappa_sp^{-n_{\rm u}}`$, given all digits and the past.<sup>proof; Lean at 20 columns for [the first sense](../lean/Glaze/Samples/Statement.lean) and [the second](../lean/Glaze/Links/Statement/Samples.lean)</sup>

*Proof.* Fix all digits. The weights are the value of a toss that holds an unopened piece, or of a hash at a new input. So off the stops on tosses and held strings they are uniform given the digits and the past. Points and their vectors are those of Lemma X5. There are $`2047n`$ points at most, and digits, long keys, samples and counters fix the vectors before the weights. If $`\Delta_c`$ and $`\Delta'`$ both meet the sums of column $`c`$, the vector of this point has the image $`\bar{u}`$. No verdict enters. Large sets leave $`A \ge 63n + 1`$ points in the first sense, by the inequality of means, and $`A \ge 64`$ in the second. If these hold one vector, all places are straight and $`\bar{u}`$ is true. Otherwise $`A - 1`$ or more pairs with two vectors meet, and Markov's inequality gives the bound. $`\square`$

**Lemma LT4 (claims).** Let all places of a claim be straight on sets $`G'_c`$. Then it passes at all points of their product or at $`B_n`$ points at most. A linear claim that passes at over $`B_n`$ points is true. A polynomial claim that does so and is fixed before its weights is true, but for $`P^{-5}`$ for each draw of its weights. For $`20 \le n \le 25`$ we have $`B_n = \lceil 2^{11n}/Q\rceil \lt 2^{11n - 131.99}`$ and $`B_n \le 2^{6n}`$.<sup>proof; [computed](../code/calc/variants/lasting_steps.py); [Lean](../lean/Glaze/Samples/Statement/Lost.lean) at 20 columns</sup>

*Proof.* On these sets each joined key is the joined digit times the value plus a constant. So the two sides of a linear claim differ by $`\bar\Delta`$ times its error plus a constant. If the error is zero, this vanishes at all points or at none. Otherwise it fixes $`\bar\Delta`$ modulo $`Q`$, and $`\bar\Delta`$ runs one to one over $`2^{11n}`$ consecutive integers. The sides of a polynomial claim differ by a polynomial of degree $`D \le 32`$ over the field $`\mathbb{K}`$. It is zero, and then its top coefficient $`\sum_l\chi_lf_l`$ is zero, as in Lemma X6 (b), or it has $`D`$ roots at most. Coordinate $`i`$ runs one to one over $`2^{11n_i}`$ consecutive integers, so a root comes from $`\prod_i\lceil 2^{11n_i}/P\rceil`$ points at most, with the factor 2 for four digits and 2,187 for five. $`\square`$

**Lemma LT5 (the stop).** Let the digits of $`h`$ meet the sums of all columns in a message, and let the sets that this message leaves be large in the sense $`s`$. Off the events $`\mathcal{E}_s`$ of all draws so far, each place that a test or a claim of this message reads is straight on these sets, be the verdict a pass or not.<sup>proof</sup>

*Proof.* By the row *claim* of Table 2 of LX such a place lies in the column test of this message or of an earlier one that $`h`$ passed. In the first case the sets that the message leaves are those of Lemma LT3. In the second case the sets after the earlier pass hold the present ones, so they were large, and the place was straight on them. For a tied place this is Lemma X8 (d), and on a later link Lemma M1 (b), which read Lemma LT3 on keys under test. A straight place stays straight on smaller sets. $`\square`$

So the stop in the proof of Lemma X7 (b) at a place that is not straight lies in the events of Lemmas X1 (b) and X5, read as $`\mathcal{E}_1`$, and its stop at a small $`\mathcal{G}`$ has $`M \ge 2^{100}`$, which that proof bounds. The same holds for the count of strings after it. No term is new, since Lemmas X8, X9 and X13 charge the event of Lemma X5 for each draw. In Lean [the game of Lemma X7 (b)](../lean/Glaze/Samples/Statement/Lost.lean) stops at a claim that passes at over $`2^{120} \ge B_{20}`$ points but not at all points, and by Lemma LT4 such a claim reads a place that is not straight.

Beside $`F`$ lost marks, the stop (Z2) of [the file on the state of samples](glaze-lasting-samples-state.md#2-lost-marks) lies in the events $`\mathcal{E}_2`$ or in those of the set-up, by Lemmas LT3 and LT5. An event $`\mathcal{E}_2`$ costs $`\kappa_2p^{-n_{\rm u}}`$ for a draw, as in the last column of Table 2, and Theorem 2 there charges it at 20 columns only. The stop (Z4) is the event at $`P^{-5}`$ of Lemma LT4, since 65 digits of one column give 65 joined digits. The proof of Lemma 1 there reads the number of columns in four places: the vector $`\mathsf{os}_j`$, fixed as above; the abort of a set-up, here at $`2^{6n} \ge B_n`$ points; the digits outside $`I`$; and the points of a false claim, which Lemma LT4 bounds by $`B_n`$. So on $`n`$ columns the three stops of that lemma have, for a pair, chance at most $`p_{n,F}`$,<sup>proof, as a change of that proof</sup> where

```math
p_{n,F} = 2^{-5n} + \sum_{i \le F}\binom{n}{i}\big(2^{-5(n - i)} + (F + 1)B_n2^{-11(n - i)}\big) .
```

| columns | $`B_n`$ | points of a polynomial claim | $`\kappa_1`$; $`\kappa_2`$ | $`p_{n,1}`$; $`p_{n,2}`$ | a proof; a tossed test, under $`\kappa_2`$ |
|-|-|-|-|-|-|
| 20 | $`2^{88} + 1`$ | 10.0 | 19.4; 23.7 | −90.6; −82.4 | −194.8; −240.3 |
| 22 | $`2^{110} + 1`$ | 30.2 | 19.5; 24.0 | −100.5; −92.1 | −194.6; −240.0 |
| 24 | $`2^{132} + 10{,}240`$ | 50.4 | 19.7; 24.2 | −110.3; −99.8 | −194.5; −239.8 |

**Table 2.** Exponents to base 2 but in the second column, rounded up.<sup>[computed](../code/calc/variants/lasting_steps.py)</sup> So 22 columns keep $`2^{-99}`$ for a pair at one lost mark and 24 at two, and by this bound 21 and 23 do not. Theorem M5 reads Lemmas LT3 and LT4 in the first sense, and its printed lines take 20 columns. Section 3 bounds tests on digits only, and fits no other constant of LX to more columns.

## 4. Hints in both directions, and many samples from few

**Lemma LT6 (from Game II back to Game I).** Take the games of Lemma 9 with a width $`h`$ for 3.2, and let $`\mathrm{sm}(\sigma_\flat) \lt 1`$. Each event has $`\Pr_{\rm II} \le \mathsf{f}'_{\rm H}\Pr_{\rm I}`$ with

```math
\mathsf{f}'_{\rm H} = \Big(\frac{1 + \mathrm{sm}(2.5)}{1 - \mathrm{sm}(2.5)}\Big)^{\sum_j\mathsf{r}_j}\Big(\frac{(1 + \mathrm{sm}(\sigma_0))(1 + \mathrm{sm}(\sigma_\times))}{1 - \mathrm{sm}(\sigma_\flat)}\Big)^{\mathsf{k}} .
```

Also, for the $`\nu`$ of Lemma I3 at $`j = 1`$, $`(U_\eta \ast \nu)(x) \le D_h(x)(1 + \mathrm{sm}(h))/(1 - \mathrm{sm}(h/\mu))`$.<sup>proof; [computed](../code/calc/variants/lasting_steps.py) on small widths</sup>

*Proof.* Both steps in the proof of Lemma 9 compare masses point by point. Write $`\phi_s`$ for the normal density of width $`s`$. A normal value of variance $`\varsigma^2 - 6.25`$, rounded by $`D_{2.5}`$, has at most the mass $`\phi_\varsigma(z)/(1 - \mathrm{sm}(2.5))`$ at $`z`$, and $`D_\varsigma(z) = \phi_\varsigma(z)/(1 + \mathrm{sm}(\varsigma))`$ with $`\mathrm{sm}(\varsigma) \le \mathrm{sm}(2.5)`$. Given the noisy values $`\mathsf{y}_j`$, take a coordinate $`\mathsf{x}^{\rm c} + \mathsf{c}z`$ and put $`t = (\bar{\mathsf{y}} - \mathsf{x}^{\rm c})/\mathsf{c}`$. Completing the square in the sum of hard and soft part bounds its mass in Game II by $`\phi_{\sigma_0}(z - t)(1 + \mathrm{sm}(\sigma_\times))/\mathsf{c}(1 - \mathrm{sm}(\sigma_\flat))`$. Its mass under $`D_{\mathsf{c}\sigma_0}`$ around $`\bar{\mathsf{y}}`$ is at least $`\phi_{\sigma_0}(z - t)/\mathsf{c}(1 + \mathrm{sm}(\sigma_0))`$. All else in both games is one function of $`\mathsf{x}`$, the $`\mathsf{y}_j`$ and fresh draws, and Lemma 8 (a) multiplies the ratios along a path. For the last claim, [Lemma 7 of the ladder](ladder-lemmas.md#changing-the-distribution-of-the-secret) gives $`D_h(x) = \mu p_x(U_\eta \ast \nu)(x)`$, and $`\mu p_x \ge (1 - \mathrm{sm}(h/\mu))/(1 + \mathrm{sm}(h))`$. $`\square`$

Take $`m`$, $`n = 256m`$, $`\mathsf{k} \le 64`$, $`\mathsf{E}`$ and $`\Pr'`$ as in [Lemma I7](glaze-lasting-instances.md#4-where-known-routes-to-rung-2-stop). Fix widths $`4 \le h \lt \tau \le 16`$, a number $`d \ge 1`$ and an order $`\alpha \ge 2`$. Put $`\bar\lambda = 1024\mathsf{k}`$, $`\varsigma^2 = \sigma^2 - \tau^2\bar\lambda`$, $`\mathsf{prec} = (1 + d)\bar\lambda/(\varsigma^2 - 6.25)`$, $`\sigma_0^{-2} = \tau^{-2} + \mathsf{prec}`$ and $`\delta = d\tau^2\bar\lambda/(\sigma^2 - 6.25)`$, with $`\sigma_\flat`$ and $`\sigma_\times`$ as in Lemma 9.

**Lemma LT7 (many samples from few, by the covariance).** Let $`200 \le \varsigma \lt \sigma \le 2^{150}`$, $`\sigma_\flat \ge 1`$ and $`\alpha\delta \le 0.01`$. On $`m`$ samples with a secret from $`U_2`$ and errors from $`D_\sigma`$ an event has chance at most

```math
128e^{-2\mathsf{k}(d - \ln(1 + d))} + e^{0.26n\alpha\delta^2 + \iota}\big(\Pr\nolimits' + (2m + 1)\mathsf{E} + \mathsf{k}n2^{-395}\big)^{1 - 1/\alpha},
```

with $`\iota = 2\mathsf{k}n\,(4\,\mathrm{sm}(h/5) + \mathrm{sm}(\sigma_\times) + 2\,\mathrm{sm}(\sigma_\flat) + 2^{-175})`$.<sup>proof; [computed](../code/calc/variants/lasting_steps.py)</sup>

*Proof.* Draw $`\mathsf{A}`$ uniform and $`\mathsf{e}`$ from $`U_2`$. Let $`\mathsf{H}`$ map $`(\mathsf{r}, \mathsf{f})`$ to $`\langle\mathsf{e}, \mathsf{r}\rangle - \langle\mathsf{s}, \mathsf{f}\rangle`$. The eigenvalue of $`\mathsf{H}\mathsf{H}^\top`$ at a root sums the squares of $`\mathsf{s}`$ and $`\mathsf{e}`$ there, which are $`4\mathsf{k}`$ orthogonal forms with the mean $`\bar\lambda`$ in all. Stop if it passes $`(1 + d)\bar\lambda`$ at one of the 128 pairs of roots. The tail in Lemma 6 of the engine's proof gives the first term.

*The covariance.* Draw each error as a normal vector of covariance $`vI`$, $`v = \sigma^2 - 6.25`$, rounded by $`D_{2.5}`$, as in Lemma 9. Change the covariance to $`(\varsigma^2 - 6.25)I + \tau^2\mathsf{H}\mathsf{H}^\top`$, whose eigenvalues are $`v(1 + \delta')`$ with $`\lvert\delta'\rvert \le \delta`$. In one coordinate the densities $`p`$ and $`p'`$ have $`\ln\int p^\alpha p'^{1 - \alpha} = \frac{\alpha}{2}\ln(1 + \delta') - \frac12\ln(1 + \alpha\delta') \le 0.26\alpha^2\delta^2`$. Hölder's inequality on $`n`$ coordinates gives the factor and the power.

*Game II.* Write the new normal vector as $`\mathsf{H}\mathsf{y}_j`$ plus one of covariance $`(\varsigma^2 - 6.25)I - \mathsf{H}\mathsf{H}^\top/\mathsf{prec}`$, for a normal $`\mathsf{y}_j`$ of variance $`\tau^2 + 1/\mathsf{prec}`$. Draw $`\mathsf{y}_j`$ as a value of $`D_\tau`$ plus a normal of variance $`1/\mathsf{prec}`$, at the factor $`(1 + \mathrm{sm}(\tau))/(1 - \mathrm{sm}(\sigma_0))`$ for a coordinate. Now error $`j`$ is the hint of Game II for a vector $`\mathsf{x}_j = (\mathsf{r}_j, \mathsf{f}_j)`$ of width $`\tau`$, which nothing reads yet. Lemma I3 puts stock values into its hard part, and Lemma 10 and a table make draws finite. In $`m`$ steps that hold $`\mathsf{s}`$ and $`\mathsf{e}`$ replace vector $`j`$ by $`\mathsf{A}^\top\mathsf{r}_j + \mathsf{f}_j`$, since hints read no hard part.

*Back to Game I.* Make draws exact again, and use both claims of Lemma LT6. Then $`\mathsf{x}_j`$ is drawn from $`D_\tau`$, error $`j`$ is $`\mathsf{H}\mathsf{x}_j + \mathsf{g}_j`$ for a fresh $`\mathsf{g}_j`$ from $`D_\varsigma`$, and sample $`j`$ is $`\langle\mathsf{r}_j, \mathsf{t}\rangle + \mathsf{g}_j`$ for $`\mathsf{t} = \mathsf{A}\mathsf{s} + \mathsf{e}`$. Drop the stop. Lemma I3 puts stock values into $`\mathsf{x}_j`$, and into $`\mathsf{g}_j`$ as in Lemma I7. One step makes $`\mathsf{t}`$ uniform, and $`m`$ steps the samples. The factors multiply to at most $`e^\iota`$, and under $`18\mathsf{k}n`$ draws change between exact and finite. $`\square`$

| slots $`n`$ | $`\tau`$; $`h`$ | $`\iota`$, nat | $`\sigma`$: bits lost at $`2^{-192}`$ | uses of $`\mathsf{E}`$ |
|-|-|-|-|-|
| $`2^{52.7}`$ | 8; 7.8 | 0.008 | $`2^{26}`$: 3.0; $`2^{27}`$: 0.8; $`2^{28}`$: 0.2 | $`2^{45.7}`$ |
| $`2^{80}`$ | 9.3; 9.1 | 0.04 | $`2^{33}`$: 3.2; $`2^{34}`$: 0.9 | $`2^{73}`$ |

**Table 3.** At $`\mathsf{k} = 50`$ and $`d = 2.8`$, where the first term is $`2^{-204}`$, and at the best order, rounded up.<sup>[computed](../code/calc/variants/lasting_steps.py)</sup> The first line is for $`2^{44.7}`$ samples. Lemma I7 takes the widths $`2^{44.3}`$ and $`2^{58}`$ for these counts.<sup>[computed](../code/calc/variants/lasting_instances_limits.py)</sup> The width $`\tau = 8`$ does not serve $`2^{80}`$ slots.

Lemma LT7 speaks of the samples of one store, and its widths have no constants of sessions fitted to them. When the lemma is applied store by store, its factor and its power enter once with each store.

## 5. Rules and limits

Table 4 puts each rule or premise that the results above use next to the result that uses it and to what goes wrong without it. In most rows, what goes wrong is an attack.

| Rule or premise | Used in | Without it |
|-|-|-|
| The act tests the message that the first call kept. | LT1 | The coordinator changes the bytes after the tags have passed, and an honest prover is marked. |
| A failed test on tags ends a pool or a set-up. | LT1 (a) | One run takes guesses at tags with no end, and the term for tags counts requests in place of runs. |
| The last write tests the note and that no store stands. | LT1 | A clone of the write names the same store again, with no mark. |
| The 64 bytes of a start are uniform and unseen, or coins under the log. | LT1, LT2 | Repeated bytes under a repeated count repeat all draws, which gives the engine key. |
| A new log takes a new root key, and the older log never returns. | LT2 | Equal $`c`$ and $`r`$ repeat $`v`$. In an older state the log has lost marks, as in [Limit 2 of CF](glaze-lasting-copies.md#6-limits). In its last state the party holds two stores at a time, which the plain game bars. |
| No key whose rests are checked when a set first meets takes a new log. | LT2 | Its marks start at zero, and each further check shows a verdict on a rest. |
| A claim reads places that this verifier has tested on these digits. | LT5 | The prover shapes its sample so that the claim passes on many digits but not on all, and no value is bound. |
| One joined digit serves 26 columns at most. | LT4 | At 27 a false linear claim passes at over $`2^{6n}`$ points, which the abort does not hold. |

**Table 4.** Rules and what each one stops.

## 6. The Lean model

The Lean files check Lemma LT3 in [the first sense](../lean/Glaze/Samples/Statement.lean) and in [the second](../lean/Glaze/Links/Statement/Samples.lean), and [Lemma LT4](../lean/Glaze/Samples/Statement/Lost.lean), only for 20 columns. The numbers in Table 2 are computed. In the Lean games, the strategies of [Lemma 1 (c) and (d)](../lean/Glaze/Lasting/Statement/Columns.lean) and of [Lemma X7 (a)](../lean/Glaze/Samples/Statement.lean) are shown each verdict of each pair.

## Credit

In Lemma LT7 the step on the covariance is the standard use of the Rényi divergence to move a bound from one distribution to a nearby one at the cost of a power: the divergence of order $`\alpha`$ between two normal densities is bounded in each coordinate, and Hölder's inequality then gives the bound for $`n`$ coordinates. The proof of Lemma LT3 ends with Markov's inequality and the inequality of means. Both the games of hints used in Lemmas LT6 and LT7 and the function $`\mathrm{sm}`$ are those of [the engine's proof](moulin-unaided-engine.md#3-tools).
