# Glaze with commitments by one sample under adaptive corruption

This file bounds the probability of forgery for Glaze [on samples](../specs/glaze-lasting-samples.md) and [with levers](../specs/glaze-lasting-levers.md) when up to $`T - 1`$ parties may be corrupted adaptively, including during key generation and set-ups. Queries are classical. The key comes either from a dealer or from key generation. It extends [the corresponding result on rows](glaze-lasting-adaptive.md), which should be read first. Two results come in addition to the bound. On a list of all sets, reductions that place their challenge in the signing key must guess the corrupt set, and sent samples exclude one class of simulators that draw late.

Guessing the corrupt set costs the reduction 21.0 bits at 17 of 25. For some events one honest verifier makes the decision, and these events stay rare even when all other parties are corrupt. Since their probability is bounded before the guess, the guess does not multiply it. The proof is a reduction to the static bound for these specifications.

The argument has two parts peculiar to samples. First, when all verifiers read the same own secret for a prover, a false proof needs a rare answer of the oracle. It then enters the count once for all verifiers together, not once per verifier. Second, the own secrets incur the guess anew at each start of a set-up, whether or not that start was stopped.

The counts in this paragraph are for 17 of 25 on ML-DSA-87's verifier with the narrower key (row 142 of Table 1). That is a different goal from ML-DSA-65's own verifier, since the key reaches ML-DSA-65's level by estimate. For one store and one run of key generation, measured in gates, the proof at the specified ranks keeps the level of ML-DSA-65 against 12 corrupt parties and approvers among 25 after one start, and against 7 after $`2^{10}`$ starts. After $`2^{10}`$ stores the level holds against 4. Moving to two higher ranks lifts these counts to 15, 15 and 14, in a game with whole writes and with no hashed projection. Those ranks, 35 for the engine key and 43 for the own secret, lie outside the specifications and add 5 MB to the set-up.<sup>[computed](../code/calc/variants/glaze_lasting_samples_adaptive.py)</sup>

## 1. The game and the results

RA is the file on rows, LX and LY are the proofs on [samples](glaze-lasting-samples.md) and [levers](glaze-lasting-levers.md), SB is [the static bound for their calls](glaze-lasting-samples-bound.md) and SS [the file on their state](glaze-lasting-samples-state.md#3-crashes). Lemmas X and Y are those of LX and LY, and Lemma LT3 is [the column test on sums](glaze-lasting-steps.md#3-tests-on-digits). All other names and letters are those of RA.

**The game** is that of [section 1 of RA](glaze-lasting-adaptive.md#1-the-game-and-the-results), with its corruptions, win, counts and factor $`\gamma`$, on the crash game of SS. A key serves this form alone, so there is no pool on session keys, and a history also shows own secrets, long keys and tags, noises and dithers. The set $`\mathcal{C}`$ of kinds of pool is fixed ahead, as in (P7) of SB. A party that starts a pool of another kind, or another form under the dealt key or a record of the description, against (P6) there, counts as corrupt from then on. Let $`\mathsf{B}`$ be the bound of Theorem 1 of SB at the counts that RA sets, where $`\mathcal{C}`$ gives the brackets [l] for levers and [d] for a dash and the error $`e_{\rm run}`$ of a run.

| row; $`T`$ of $`N`$ | Theorem 1 | Theorem 2 | at ranks 35 and 43 | largest $`j`$ at the level: gates | Core | Rough | at 35 and 43: gates, Core, Rough |
|-|-|-|-|-|-|-|-|
| 142; 17 of 25 | −11.1; −15.2; −18.0 | −7.9; −15.1; −18.0 | −3.2; −3.2; −3.4 | 12; 7; 4 | 11; 3; none | 10; 3; none | 14, 16, 15 |
| 147; 13 of 19 | −5.8; −9.5; −12.6 | −2.5; −9.4; −12.6 | +2.2; +2.2; +2.0 | 11; 7; 4 | 9; 3; 0 | 9; 3; none | 12, 12, 12 |
| 211; 7 of 10, ML-DSA-65 | −7.5; −7.5; −7.8 | the same | −7.5; −7.5; −7.6 | 0; 0; none | 2; 1; none | none | 0, 1, none |
| 149; 17 of 25, wider key | −11.1; −15.2; −18.0 | −7.8; −15.1; −18.0 | +5.5; +5.4; +4.6 | 12; 7; 4 | 11; 3; none | 10; 3; none | 16, 16, 16 |
| online error on row 142, no lever | −46.0 | −65.5 | the same | | | | |
| with a class among A to C | −43.2 | −62.8 | the same | | | | |
| with dashed classes only | −61.8 | −68.5 | the same | | | | |

**Table 1.** Margins in gates over one ML-DSA-65 key, rounded down, at $`j = T - 1`$, $`f_0 = 0`$ and one run of key generation, with no dash in $`\mathcal{C}`$: after one start of a set-up; after $`2^{10}`$ starts and one store; after $`2^{10}`$ stores. All columns after the second are for Theorem 2. The last column and the online errors, $`\log_2`$ at $`mQ_{\rm one} = 2^{64}`$ and rounded up, take the third case. Row 142 stands on a list with row 145. A dealt key costs up to 0.03 bit more, and the counts hold for both kinds of key.<sup>[computed](../code/calc/variants/glaze_lasting_samples_adaptive.py), on estimated [prices](../security/margins.md#instances)</sup>

Some of these counts are tight. Row 142 keeps 15; 15; 14 in gates at the higher ranks, with less than 0.2 bit to spare on each 15. With a generated key four cells go up by one, each with a margin below 0.03 bit: 14 in the last column, 12 on row 149, and both "none" entries in Core at 17 of 25. A dash in $`\mathcal{C}`$ costs Theorem 1 up to 2.5 more bits. Row 147 then keeps 3 in gates at $`2^{10}`$ stores, and the 4 at 17 of 25 has less than 0.05 bit to spare. With the dash, at the higher ranks, row 147 is at +1.6; +1.6; +1.5 and row 149 at +3.0; +2.9; +2.7, while row 142 keeps 14 in all three cases.<sup>[computed](../code/calc/variants/glaze_lasting_samples_adaptive.py), on estimated prices</sup>

After one start, Theorem 2 on ML-DSA-87's verifier has the engine key as its binding term. On row 142 the own secret takes over as the binding term from six starts onward, and each doubling of the number of starts costs at most a bit. A coordinator alone can stop set-ups, leave a store at one party or force another run of key generation, [as on rows](glaze-lasting-adaptive.md#1-the-game-and-the-results). For that reason the first case holds only through the callers' counts. At four stores or four runs of key generation the count 12 on row 142 drops to 11, and at $`2^{10}`$ to 4. Callers that never drop keep one store. One split store then ends the key, as the key is used for no other form. At ranks 35 and 43 a set-up among 25 sends 51 MB rather than 46 and stores 42 rather than 38, while sessions send the same bytes. At the caps, rank 42 puts row 149 at +3.7 in gates and +0.7 in Rough. With $`2^{32}`$ runs of each party and $`2^{10}`$ starts, the online error is $`2^{-80.7}`$, and it is $`2^{-61.8}`$ with the plain guess.<sup>[computed](../code/calc/variants/glaze_lasting_samples_adaptive.py), on estimated prices</sup>

## 2. The guess

**Theorem 1.** A win has chance at most $`\gamma\,\mathsf{B}`$. The same holds for Theorems X15 and Y in their own games.<sup>proof, at the marks and premises of the static bound</sup>

*Proof.* [The proof of Theorem 1 of RA](glaze-lasting-adaptive.md#2-the-guess) reads the static bound as a whole, hosts through public values and stores through their count. Take Theorem 3 of SS for crashes and Proposition 3 of SB for the count. $`\square`$

## 3. What one verifier decides

Take $`Q_h \lt 2^{192}`$. The opening steps of [section 3 of RA](glaze-lasting-adaptive.md#3-what-one-verifier-decides-is-paid-first) lead to game U, by Lemma 2 of SB and Theorem 3 of SS. Their reduction reads turns, public values and coins of disks, and it forms held digit tests from the history, as there. The first game, its writes, $`n_{\rm w}`$, $`n_{\rm su}`$ and $`\mathsf{Trap}^\circ`$ stay.

**The reading of** $`h`$ keeps its parts on the engine, on base transfers and on sessions, where $`\mathsf{ph}^{(h)}`$ is read after the quotients and *true* also reads products. Toward a partner $`k`$ the simulators of Lemmas T2, T4 and X1 give the leaves of 40 trees when $`h`$ takes the message of step 6. So they give each vector $`U_t`$, *joined* with its four mask values, the vector $`\mathsf{os}_k^{(h)}`$ that trees of over 120 levels hold, the keys of each tree at each digit, on $`\mathsf{os}`$ and on mask values, and the sets $`G_c`$. These values are kept if $`h`$ is corrupted later.

| | Event, while $`h`$ is intact | price over all $`h`$ | $`\log_2`$: under the guess; paid first |
|-|-|-|-|
| a | part (i) of event a in RA, on the labels that the stops of Lemmas X13 and Y5 and Theorem X15 cover, with sid, the names in tasks, the digests of set-ups and hashes of sums, and for both multipliers $`\beta`$ | $`\varepsilon_{\rm log}`$ | |
| b, e | as in RA | as there | for e −193.5; −209.8 a call |
| c | the abort on digits at $`h`$ | $`N_0(N - 1)n_{\rm su}2^{-100}`$ | −61.8; −80.7 |
| d | a run of $`h`$ passes K4 and is not good | $`N_0\big(Q_{\rm one}e_{\rm run} + Q_h([{\rm l}]\,Q^{-3} + [{\rm d}]\,2^{-193.5})\big)`$ | no lever −46.2; −65.7; A to C −43.4; −62.9; with a dash −172.5; −188.8 a call |
| f | $`h`$ accepts a Check with a false claim, in a good run | $`N_0Q_h2^{-219.4}`$ | −195.2; −214.7 a call |
| g | as in RA; or a call under sid holds a nonce of $`h`$ before it leaves | as there, and $`N_0Q_{\rm one}Q_h2^{-512}`$ | −174.9; −194.4 a call |
| t | a long tag of $`h`$ passes its bits | $`N_0n_{\rm su}2^{-105}`$ | −69.8; −90.3 |
| o | (i) $`h`$ passes the check of trees in step 6, and a leaf that it rebuilds, or a key of a tree on $`\mathsf{os}`$ or on a mask value, is not that of its reading at its choices; (ii) $`h`$ opens its piece of toss A, and two joined vectors of one prover with $`U_t \ne U_{t'}`$ have one image under the lanes $`\chi'`$ that it forms, where $`t`$ is a tree toward $`h`$, and $`t'`$ one toward $`h`$ or toward a party that opened earlier on this sid while intact | (i) in the stops of Lemma 2; (ii) $`N_0n_{\rm su}2^{-155}`$ | none; −140.3 |
| p | $`h`$ accepts a proof of $`k`$, and on the samples that it read a place has no value under $`\mathsf{os}_k^{(h)}`$, $`\mathbf{x}`$ is not short, or the values miss an equation for the statement of $`h`$ | $`Q_h2^{-195.8}`$ | −174.8; −195.8 a call |

**Table 2.** The events that make up $`\mathsf{Ab}`$, with exponents as in Table 2 of RA. All but a read keys with a write only.<sup>[computed](../code/calc/variants/glaze_lasting_samples_adaptive.py)</sup>

**Lemma 1 (one own secret).** (a) Off a, c and o, all parties that store under one name while intact read one vector $`\mathsf{os}_k`$ for each other party $`k`$. At each of them $`G_c`$ holds the true digit, and $`\Delta_c\mathsf{os}_k - \mathsf{lk}_c`$ is one vector for all digits of $`G_c`$. (b) In the first game p comes, with no other event up to and in the same act, with chance at most $`Q_h2^{-195.8}`$.<sup>proof; [computed](../code/calc/variants/glaze_lasting_samples_adaptive.py)</sup>

*Proof.* (a) Let $`h`$ store. Off o (i) its keys are those of the reading at its digits, so these digits fit each test that passed. It has passed step 8, so off c more than $`2^{120}`$ points are left toward $`k`$. At a tree whose image misses the listed value one number of a leaf fits at most, as in the proof of Lemma X1 (b). So the trees that meet it have over 120 levels. Off o (ii) they hold one vector, which is $`\mathsf{os}_k^{(h)}`$, and the other trees add a constant on $`G_c`$. Let $`h'`$ store under the same name. Off a both hold one chain of digests, so one sid, one input of toss A and one listed value of $`k`$. A tree toward each of them meets this value, and off o (ii) at the one that opened later both trees hold one vector.

(b) Draw ahead the tables of the vectors $`\mathsf{va}`$ and of all values under toss seeds, with the streams behind rotations. Take a first query for the matrix $`\mathsf{G}`$ of a trial, for the weights or for the lanes of the column test. If the log holds the inputs below it, down through $`\mathsf{pd}`$, statement, content, the chain, sid and the name in the task, they name a store, a prover $`k`$ and all samples that it weighs. If a party other than $`k`$ has stored under this name while intact, the reading of the first one gives $`\mathsf{os}_k`$, and Lemma X4 gives values that read no verifier. Else, and once another event has come, no answer is rare. Price the three kinds apart, since a table that is drawn ahead moves no chance.

An answer for $`\mathsf{G}`$ is *rare* if Lemma X11 excludes it on the values of leaf and first stage. For the weights draw also the tables for $`\mathsf{G}`$ and of SampleInBall ahead. The input holds that of $`\mathsf{G}`$ and the statement holds $`\tilde{c}`$, so all coefficients of the constraints are fixed, in whichever order the adversary asks. An answer is rare if Lemma X6 (b) excludes it. A query for lanes names a verifier. If it has stored under this name while intact, the game holds its digits and keys, part (a) gives the premises of Lemma LT3, and an answer is rare if it gives the event there. Each answer is uniform in the first game, whoever is corrupt, and the three shares sum to under $`2^{-195.8}`$.

Let $`h`$ accept a proof, with no other event up to and in this act. Its three inputs were first asked after their chains, off a, and after its nonce left, off g, so after it stored. By (a) the values are those under $`\mathsf{os}_k^{(h)}`$, its keys have the form that Lemmas X5 and X6 read, and off a its hash of sums has one input. So the proof of Lemma X13 (b) excludes p unless an answer is rare. $`\square`$

The lemma reads four fields of the specified bytes: the name of a store is the last digest of its set-up, rounds 12 and 20 are listed into this chain, toss A hashes digest and total, and content holds sid, toss seed and block. *Straight* means a line for the $`\theta`$ that long tag and counter of the column fix.

**Lemma 2 (local events).** In the first game $`\mathsf{Ab}`$ has chance at most $`\varepsilon_{\rm log} + \varepsilon_{\rm loc}`$, for $`\varepsilon_{\rm log} = Q_h2^{-195.8} + 2Q_h^22^{-384} + Q_h^2(Q^{-5} + [{\rm l}]\,Q^{-3})`$ and

```math
\begin{aligned}
\varepsilon_{\rm loc} = {} & N_0\big(\mathsf{Chan}_1 + 32n_{\rm w}\,\mathsf{MLWE}_6 + n_{\rm su}(2^{-130.7} + 2^{-155} + 2^{-105}) + 1.001\,(n_{\rm w}R_{\rm s}\mathsf{Eng}^\circ + \varepsilon_{\rm one})\big), \\
\varepsilon_{\rm one} = {} & n_{\rm su}\big((N - 1)(2^{-100} + 2^{-158} + 5Q_h2^{-216}) + 2^{-128.9}\big) + Q_{\rm one}e_{\rm run} + Q_{\rm one}^22^{-511} \\
& + Q_h\big(2^{-214.5} + 2^{-219.4} + [{\rm l}]\,Q^{-3} + [{\rm d}]\,2^{-193.5} + 2P^{-5} + 2^{-251} + Q_{\rm one}2^{-505} + Q_h2^{-508}\big).
\end{aligned}
```
<sup>proof, given the lemmas that it names</sup>

*Proof.* Event a is priced as in RA, where late preimages of accepted strings cost $`2^{-294}`$ a call at most, inside the room of $`2^{-195.8}`$. Lemma 1 (b) prices p. For the others fix $`h`$, count all others as corrupt and follow the proof of Lemma 2 of RA. [The remark after the proof of Theorem 1 of SB](glaze-lasting-samples-bound.md#4-proof-of-theorem-1) carries the lemmas below to the specified bytes.

*Before the trapdoor leaves the index of $`h`$,* price t and o (ii) as first events, since the reading of another party uses this trapdoor. Nonces, draws and commitments of $`h`$ are ideal. Stop at a call that $`h`$ did not make and that holds a key of draws, a node of a tree of $`h`$ before step 6 leaves, or a total before its piece opens. Then its leaves give new streams, and Lemma X1 (a) prices t. All vectors in o (ii) are fixed when the piece opens. No reading shows the piece, so $`\chi'`$ is uniform then, by [Lemma 4 on calls](glaze-lasting-calls.md#3-streams-tosses-and-walks), as section 3 of SB reads it. Two joined vectors with unequal $`U_t`$ meet with chance $`P^{-4}`$ at most. Off a and g each intact party has one run under a sid, so a run of $`h`$ has under $`1{,}600(N - 1)^2`$ pairs.

*The store.* Lemma T2 and the stops of section 4 of LX change the game only at their stops, which gives o (i). Only verdicts read digits, so Lemma X7 (a) prices c, pair by pair. Now stop also where two trees toward $`h`$ with unequal $`U_t`$ meet, which reads the reading of $`h`$ alone, and at the event of Lemma X5 in a set-up. Toss A holds a piece of $`h`$ that opens after step 6, so both cost under $`31\binom{40}{2}P^{-4} + 31 \cdot 2^{-244}`$. Let $`h`$ store, off c. Then all listed places are straight on values that were fixed before toss A, and each $`\rho_k`$ of step 10 is true by Lemma X6 (a). Toss B holds a piece of $`h`$, only its check share reads its MACs, and off b its opened values are true. So the proof of Lemma T5 runs with one candidate, at $`2/Q`$ for its polynomial. These three terms stay under $`4/Q`$, and the tie costs under $`2^{-128.9}`$ on the listed sizes. The tied values and the own share then sum to $`\mathsf{sk}^{(h)}`$ on each set.

*Sessions: d.* So $`\delta`$ is what K4 reads. The samples of Upload fix values under each $`\mathsf{os}_k^{(h)}`$, and reply and quotients fix $`\delta`$, before $`h`$ opens its piece of toss 1. The lanes of the column test come from a toss with a piece of $`h`$ that opens after this. So off c and $`31 \cdot 2^{-244}`$, Lemmas X5 and X6 (a) make the claims of step 5 true on these values. With a tossed $`\mathsf{G}`$ the proof of LP 2 then has one family. With $`\mathsf{e}`$ and $`\epsilon_1`$ as there and in Table 2 of LY, a run that is not good has $`\mathsf{e} \not\equiv 0`$ but for $`\epsilon_1`$, and with no lever toss 2 opens after $`\mathsf{z}`$ and meets the pads with chance $`1/Q`$. With the seeds of a run this stays under $`e_{\rm run}`$.

For hashed values draw the draws of $`h`$ ahead. A query for $`\chi`$ and $`\beta`$ holds the digest after step 3. Off a its chain stands in the log and names the run by the nonce, and it holds the openings of toss 1, so the piece of $`h`$ has opened. Then $`\mathsf{e}`$ and the values $`\zeta`$, $`\zeta'`$ of LY are fixed, and the proof of Lemma Y5 gives $`Q^{-3}`$. With a dash a query for a row of the projection $`\mathsf{G}`$ follows the digest after Upload, which holds $`\mathsf{ct}`$, the samples for $`\mathsf{y}`$ and the commitment of $`h`$. It fixes $`\mathsf{y}`$ and $`\delta`$ but for a late quotient, whose range keeps it in the room of the class, and $`h`$ projects once. This gives $`2^{-194.2}`$ for a call, and $`2^{-193.5}`$ with the terms of a run. The stops on the 64 bytes of toss 1 and on seeds of rows lie in $`Q_h(Q_{\rm one}2^{-505} + Q_h2^{-508})`$.

*Sessions: f and e.* After step 5 the places of Upload are straight, so each $`\omega_j`$ that passes is true, by Lemma X6 (a), and the first hash of Check prices f as in RA. For e read $`\mathrm{dg}_b`$ for dg and Lemmas Y2 and Y4 for Lemma Q2. By the proof of Lemma 3 of RA the slots $`a^{(h)}`$ of a good run follow from $`\mathsf{ct}`$ as the chain holds it, $`\mathsf{a}`$ and $`\mathsf{sk}^{(h)}`$, since both sides there stay under $`2^{76}`$ in all classes. So quotients and carries, which enter no digest, move no error. $`\square`$

## 4. The theorem

**Theorem 2.** Let $`\mathsf{B}^\circ`$ be $`\mathsf{B}`$ without the static terms of c, e and f and without $`Q_h^2Q^{-5}`$, $`Q_h^2Q^{-3}`$, $`Q_hQ^{-3}`$ and $`Q_h2^{-193.5}`$, with $`Q_h2^{-254}`$ for $`Q_h2^{-195.8} + 2Q_h^22^{-384}`$, $`Q_{\rm run}2^{-239}`$ for $`Q_{\rm run}e_{\rm run}`$, $`2^{-190}`$ for $`2^{-104}`$, and the changes of Theorem 2 of RA to the engine's term, the keys of runs and $`\mathsf{MLWE}_6`$. Then

```math
\Pr[\text{win}] \le \mathsf{Trap}^\circ + \varepsilon_{\rm log} + \varepsilon_{\rm loc} + \gamma\,\mathsf{B}^\circ .
```
<sup>proof, given Lemmas 1 and 2, Lemmas 1, 3 and 4 of RA, and at the marks and premises of the static bound</sup>

*Proof.* Follow [the proof of Theorem 2 of RA](glaze-lasting-adaptive.md#4-the-guess-after-the-local-events) on the chain of SB. Let $`\mathsf{Ab}^\ast`$ keep a as there, the events b, d, e, f and t at each $`h \in H^\ast`$, and c, g and p toward $`k \in U^\ast`$. Event o and the clause of g on nonces serve Lemmas 1 and 2 alone. Steps 2 to 4 stand as written, and the others gain these changes.

*Step 1.* Game 1 also leaves the matrix of a dropped trial out of the table, and no event reads this cell, since its samples never leave. Guesses of salts, seeds and dropped trials are left, under $`Q_h2^{-254}`$.

*Step 5.* After Lemma T2 the abort on digits is c. Where Lemma X8 charges a long tag and drops its test, t has not come, so drop both. Residues, mask values and a missed key are left, under $`2^{-190}`$ for a run. The aborts at the events of Lemmas X1 (b) and X5 keep their price in the tie, and they make $`\mathsf{os}_k^{(h)}`$ one vector on $`H^\ast`$. Each hop on $`\mathsf{MLWE}_{\rm own}`$ holds $`\mathbf{v}`$, all digits and long keys and the draws of sessions. Events d, e, f and p read these, messages and the log, and no secret, noise or dither behind a sample of $`H^\ast`$. So Lemma X3 bears them.

*Step 6.* Read Lemmas X9, Y1, Y3 and Y5 for LP 1 to LP 4. Their losses are d at $`i_0`$ and, by Lemma 3 of RA, f at a member of $`H`$. The events of Lemma X5 and the seeds of chains are left, under $`2^{-239}`$ for a run, and the stop of Lemma Y5 on seeds of rows keeps its term. Lemma X9 lets events read digits and keys, so it bears p.

*Step 7.* The abort at a false coin lies in e at $`i_0`$. Add the abort at p. Off a the samples of an accepted proof are those that Lemma X13 (a) reads from the log, so its part (b) holds with no error. The test reads log, digits and known values, and stays to the end. $`\square`$

The guess still applies to the terms over attempts ($`2^{-68.5}`$), the tie ($`2^{-94.7}`$), keys of honest pairs ($`2^{-194}`$ a call) and the $`R_{\rm s}m`$ hops on own secrets. Counting p verifier by verifier would cost row 149 0.8 bit at the higher ranks.<sup>[computed](../code/calc/variants/glaze_lasting_samples_adaptive.py)</sup>

**Corollary 3.** (a) At $`f_0 = j = T - 1`$ Theorem 2 holds with $`\gamma = 1`$ and $`N_0 = m`$, and false proofs and collisions on 48 bytes carry no factor $`R`$. (b) In game U on the steps of LX and LY, with the fields and classes of the two specifications, a rank up to 37 for the engine key and up to 45 for the own secret, Theorems 1 and 2 hold with $`2^{-13.1}`$ for $`2^{-13.2}`$ in $`\eta'`$ and both instances at these ranks.<sup>proof, at the marks of Theorems X15, Y (a) and LT1 (a) and of Theorem 1 of SB; conditions [computed](../code/calc/variants/glaze_lasting_samples_adaptive.py)</sup>

*Proof.* (a) Read the theorem. (b) Start at the first game. A sample is one coefficient at each rank, so no constant of a session or a proof moves. The conditions of the set-up hold as in Corollary 3 (b) of RA, those of Lemmas X1 to X7 hold up to rank 45, and the further samples of shares keep the exponent of a set-up under $`2^{-24.2}`$. $`\square`$

After one start, (a) lets row 142 keep the level in gates as far as $`2^{13}`$ runs of key generation, while $`\mathsf{B}`$ loses it at $`2^{10}`$.<sup>[computed](../code/calc/variants/glaze_lasting_samples_adaptive.py), on estimated prices</sup>

## 5. The guess is forced

**Proposition 4.** [Proposition 4 of RA](glaze-lasting-adaptive.md#5-the-guess-is-forced) holds for both specifications, on its rows and with its figures, if a false mark joins the event that (H′) excludes, and if pools with levers take class B or B′ and the blocks of a full pool on rows.<sup>proof, on (F) and (H′); sizes [computed](../code/calc/variants/glaze_lasting_samples_adaptive.py)</sup>

*Proof.* The adversary, the solver and the form read keys, cells, responses and masks, which are those of RA, and no proof of a score. The solver for $`\mathsf{MLWE}_{\rm own}`$ draws the key apart from $`\mathbf{A}`$. In the real game an honest prover may be marked. By Lemma X2, over $`2^{25.4}`$ pools of 680 places at most, this has chance under $`2^{-17}`$, inside the room of $`p_0`$. $`\square`$

[Proposition 6 of SS](glaze-lasting-samples-state.md#5-false-marks-and-progress) gives the rates behind (H′). So at $`j = T - 1`$ and $`f_0 = 0`$ the guess $`\gamma`$ lies at most 0.08 bit over the least factor that [reductions which embed](glaze-guess.md#4-the-lower-bound) reach on the instance of the signing key, on a list of all sets and if MSIS is hard.<sup>proof, on the estimates of $`R`$ and $`p_{\rm c}`$ in RA</sup>

*Late draws.* Pingo avoids the guess through [late binding](pingo-adaptive.md#1-results). Under its rules a simulator may put off drawing the private values of an attempt until their owner is corrupted. Here sent samples rule out one class of these simulators.

**Proposition 5.** Let a simulator send the samples of $`n`$ opened leaves of an intact prover under one store, and let the adversary read all their vectors $`\mathsf{va}`$ before the corruption. At the corruption let the simulator draw the rounded directions $`\mathbf{a}`$ of these leaves from a distribution whose largest mass, given its state before and these vectors, is $`2^{-nH_\infty}`$. Let the adversary test that the shown $`\mathsf{os}`$ is one of the $`2^{\ell_{\rm os}}`$ values of its sampler, and that each sample rounds to the shown value under it. The test passes with chance at most $`2^{\ell_{\rm os} - nH_\infty}`$.<sup>[Lean](../lean/Glaze/Falls/Statement/Samples.lean)</sup>

*Proof.* Samples and vectors are fixed before the corruption. Each $`\mathsf{os}`$ gives one list of values, which holds the vectors $`\mathbf{a}`$, so at most $`2^{\ell_{\rm os}}`$ lists pass. $`\square`$

A real history never fails, as noise and cut bits of a sample stay under $`\mathsf{ce}_p/2`$. At rank 39, $`\ell_{\rm os}`$ is below 82,700. One member of the class of Proposition 5 is a simulator that draws each direction afresh, uniformly among the directions whose rotation has a given cosine with $`(\kappa c, \mathrm{pad})`$, the vector that the score reads. For a cosine whose size is at most 0.8, such a draw has $`H_\infty \gt 2{,}360`$, while a uniform direction reaches this cosine with probability below $`2^{-192}`$. At these cosines, 36 or more proofs under one store (39 at rank 43) make the test fail, except with probability $`2^{-128}`$.<sup>[computed](../code/calc/variants/glaze_lasting_higher_ranks.py)</sup> The reasoning is [Nielsen's count](../references.md#nielsen02). It limits simulators of this class but no attacker, and a simulator that fixes its lists before their vectors are read is not in the class.

## 6. Limits

- *Work.* Beginning with the first hop, each reduction also forms keys at all 2,048 digits of each column for every message from a cheater. Under the guess, this work and the pick loops hold every claim at or above an advantage of $`2^{-78.9}`$, $`2^{-71.7}`$ and $`2^{-68.8}`$ in gates on row 142, in the three cases of Table 1, and of $`2^{-69.9}`$, $`2^{-63.3}`$ and $`2^{-59.8}`$ in Rough.<sup>[estimated](../code/calc/variants/glaze_lasting_samples_adaptive.py), on the heuristic that advantage grows with work</sup> The last two lie above the online error with no lever. In those two cases, then, the claim is determined by the reduction's work and not by the online error.
- *The guess applies to both long-term instances,* and the lower bound concerns only the signing key. Whether or not erasure is used, an own secret opens every sample that its holder has sent.
- *Kinds of pool.* The bound for the key is decided by the worst kind in $`\mathcal{C}`$, and this set is maintained only through the callers' approval. If there is a dash, each of $`N_0`$ verifiers incurs $`2^{-193.5}`$ on each call.
- *The higher ranks* need a new number of the form. Their columns are valid in game U, with whole writes. Both instances take at most $`Q_h`$ samples and are priced at eight samples for each unknown.
- *Counts and duties* come from RA, section 9 of the specification on samples and section 6 of the specification on levers. A party that breaks one of them, loses a mark, repeats a salt or a start, or has its state reset or cloned is counted among the $`T - 1`$ from that point on. Both hosts on samples write the salt with two numbers, and a salt written that way [does not repeat](glaze-lasting-marks.md#3-crashes) unless the disk is restored.
- *Other games.* The bytes are uniform and unseen, the queries classical, and the game has one description or one deal. [On chosen bytes](glaze-lasting-samples-state.md#6-chosen-bytes) Theorem 1 holds too, at the terms of the hedge. With whole writes, a plain guess handles [quantum queries](glaze-lasting-samples-quantum.md#2-the-theorems) and [second committees](glaze-lasting-samples-bound.md#6-second-committees).

Theorems 1 and 2 depend on [the static bound](glaze-lasting-samples-bound.md) and adopt its marks and premises unchanged.
