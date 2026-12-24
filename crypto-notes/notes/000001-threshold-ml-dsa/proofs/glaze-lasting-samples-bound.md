# Glaze with commitments by one sample: from the calls to one bound

This file states and proves one closed forgery bound for the calls of the specifications on [samples](../specs/glaze-lasting-samples.md) and on [optimisations](../specs/glaze-lasting-levers.md), under static corruption and classical queries, and also with second committees present. It reworks, line by line, the reduction of the files on [calls](glaze-lasting-calls.md) and on [the bound](glaze-lasting-bound.md) for rows, and takes both files as read. The step under which a digit may be chosen after a sample is [Lemma 9 of the unaided Moulin engine](moulin-unaided-engine.md#3-tools).

The theorems on samples are phrased in terms of steps in tables. The code offers calls instead. A call can be refused and retried, it makes lengths and counts visible, and its bytes depart from the tables in many small ways. Not one of these differences costs more here than for Glaze on rows. The forgery bound for the calls of the two specifications has the same form as [Theorem 1 on rows](glaze-lasting-bound.md#2-the-theorem), plus one added instance of module-LWE, $`\mathsf{MLWE}_{\rm own}`$, for each honest party and each set-up. This instance belongs to rung 3, MLWE at a distribution and size that we chose. Everywhere but section 6 on second committees, the model is static corruption, classical queries, and one dealt key or one description of the key. The key has the *plain* form, in which the challenges of a proof of a score are hashed and not tossed. The reduction programs the hash as a random oracle.

With all optimisations off, the errors are smaller than on rows, as a sample fixes its value. At 17 of 25, with ML-DSA-87's verifier and the narrower key (in ML-DSA-87's format, and by estimate at ML-DSA-65's level), the bound then leaves a margin of 5.6 bits in gates over a *stock* ML-DSA-65 key, the kind of key that unmodified FIPS 204 signs with, once key generation and set-up have each run one time, and 2.9 bits after $`2^{10}`$ stores. Stating margins in bits takes for granted [the linear rule](../security/margins.md#the-method), the heuristic that an adversary's advantage grows at most in proportion to its work.

A *host* is the machine or program, with its store and all processes on that store, that runs a party.

## 1. Setting and theorem

SX and SY are the two specifications, and LX and LY their proofs, on [samples](glaze-lasting-samples.md) and [optimisations](glaze-lasting-levers.md). CL, BD and SC are the files on calls, on the bound and on [second committees](glaze-lasting-second.md), and LT that on [game U](glaze-lasting-steps.md#2-the-plain-game-under-a-log). LP and LS are the proofs on [sessions](glaze-lasting-pool.md) and [the set-up](glaze-lasting-pool-setup.md). Lemmas X and Y are those of LX and LY, and all other letters and names are those of BD. $`\Pi`$ stands for the steps that the tables of LX and LY fix.

**The called game on samples** is [the called game](glaze-lasting-calls.md#1-model-and-theorem) of CL with these changes. Honest parties run the calls of sections 4 to 8 of SX and, on the same store, those of sections 2 to 5 of SY. The key has the plain form and, but in section 6, one deal or one description. Read *digit test* for column test. The adversary also sees the values of Lemma 2. Hosts keep [section 9 of SX](../specs/glaze-lasting-samples.md#9-what-the-host-must-ensure) and [section 6 of SY](../specs/glaze-lasting-levers.md#6-duties-limits-costs-and-test-vectors). The premises are (P1) to (P4) of CL, where chains of Gaussians are integer programs under (P1), (P5) of BD with the trial of Lemma X11, and one duty from each of these sections.

- (P6) *One form.* No honest party runs a set-up, load or pool of another form under the dealt key, or under any record of the description, at any time.
- (P7) *Kinds of pool.* A set $`\mathcal{C}`$ among SX, A, B, C, A′, B′ and C′ is fixed ahead, and the callers of honest parties approve pools of these kinds only, under each record.

Rows and counts are those of [section 1 of BD](glaze-lasting-bound.md#1-setting), with row 213 among the rows and $`Q_{\rm g} \le 64Q_{\rm run}`$. Both specifications take all 25 rows. Row 213 has a pool in the classes C and C′ only. Brackets mark terms that stand if $`\mathcal{C}`$ holds a class of SY [l] or a class with a dash [d]. Put $`e_{\rm run} = 2^{-128.4}`$ if it holds A, B or C, $`e_{\rm run} = 0`$ if it holds classes with a dash only, and $`e_{\rm run} = 2^{-131.2}`$ otherwise.

**Theorem 1.** In this game [Theorem 1 of BD](glaze-lasting-bound.md#2-the-theorem) holds for the plain proof, with $`R_{\rm s}m\,(\mathsf{Eng} + \mathsf{MLWE}_{\rm own})`$ for $`R_{\rm s}m\,\mathsf{Eng}`$ and with the lines of Table 1 for those of its Table 2. Its last sentence, on session keys, goes by (P6). No premise bounds $`Q_h`$ or the share of admissible challenges. The solver for $`\mathsf{MLWE}_{\rm own}`$ takes at most $`Q_h`$ samples. Each reduction from the hops on $`\mathsf{MLWE}_{\rm own}`$ onward also forms keys at all 2,048 digits of each column, once for each message of a cheater.<sup>proof, on (P1) to (P7), given Theorems X15 and Y, Theorem LT1 (a), Theorem 6 on the cap and the statements of CL and BD that the proof names, at their marks; figures [computed](../code/calc/variants/glaze_lasting_samples_bound.py)</sup>

| term | value |
|-|-|
| $`\varepsilon_{\rm store}`$ | $`R_{\rm s}m2^{-130.7} + 1.007\big(R_{\rm s}m((T - 1)2^{-100} + 2^{-104}) + R_{\rm s}\varepsilon_{\rm T} + Q_h(2P^{-5} + 2^{-253}) + Q_h^22^{-510}\big)`$ |
| $`\eta'`$ | that of BD times $`e^{\iota_{\rm X}}`$, for $`\iota_{\rm X} = R_{\rm s}m2^{-24.2} + Q_{\rm run}2^{-80.8} + Q_{\rm g}2^{-82.1} \lt 0.001`$ |
| $`\varepsilon_{\rm sess}`$ | $`Q_{\rm run}e_{\rm run} + (Q_{\rm run} + Q_a)2^{-299} + Q_{\rm run}^22^{-511} + Q_h(2^{-254} + 2^{-509} + [{\rm d}]\,2^{-193.5}) + Q_h^22^{-510} + \varepsilon_{\rm chk}`$ |
| $`\varepsilon_{\rm chk}`$ | $`Q_hm2^{-219.4} + Q_h^2Q^{-5} + [{\rm l}]\,\big(Q_hQ^{-3} + Q_h^2Q^{-3} + (100Q_{\rm run}Q_h + Q_h^2)2^{-512}\big)`$ |
| $`\varepsilon_{\rm pre}`$ | $`2^{-218} + \varepsilon_1 + Q_h(2^{-195.8} + 2^{-214.5}) + 2Q_h^22^{-384} + Q_a\big(P^{-4} + T'(2^{-169.9} + 2^{-405}) + h2^{-209}\big) + 2^{-590}`$ |
| $`\Lambda'_{\rm s}`$ | that of BD with the trials of Lemma X11, under $`0.022 \cdot 2^{-72}Q_a + 2^{-70}`$ |

**Table 1.** The terms that change. $`\mathsf{MLWE}_{\rm own}`$ has rank 39, degree 256, the modulus $`PQ`$, a secret from $`D_{3.2}`$ and errors from $`D_{185{,}000}`$.

## 2. Calls

[Table 1 of CL](glaze-lasting-calls.md#2-refused-calls-and-the-owed-write) sorts the refusals, with four changes. A start also refuses idly on the numbers of the row, the class and one block ahead, start and load do so on the form of the key, and no start tests the range of $`\kappa`$. Each refusal at Answer after those on head and state ends the pool, so after the write only a mark and K9 are left. Under SY a reply stays due until all blocks are ready, a refusal in the chain ends the pool with its open calls, and Prove refuses idly on a block that is not ready. Lines on the tossed form and on session keys go.

**Lemma 2.** Lemmas 1 and 2 of CL hold for these calls, with Theorems X15 and Y as cores, also if game U further shows each counter when it is formed, the second draws for $`\mathsf{G}`$ and the tries for $`\mathsf{y}`$ in each trial, and the kind of each refusal in step 6 of a set-up.<sup>proof</sup>

*Proof. What shows.* Up to Lemma X8 each reduction forms these values by the code. From there on the uniform game forms all counters from samples, digits, long keys and draws of its own, toward honest verifiers too, and $`\iota_{\rm X}`$ counts each set of counters that is formed, sent or not. Digits of an honest verifier toward an honest prover need not stay hidden, by Lemma X3 (d). Second draws for $`\mathsf{G}`$ follow a fixed rule, and Lemma X11 pays the tries.

Frames, lengths, unused bits, the form of counters, ranges of residues, quotients and carries, the word, C7, paths and the bound on $`\mathsf{z}`$ read sent bytes. In step 6 a prover refuses on a difference, which is the hint less other leaves by Lemma X1 (a), on a long tag, which is the event that Lemma X8 charges, and on the length of its counters. A verifier refuses on the check of trees or on a long key. Toward a cheater both are verdicts on digits, which $`G_c`$ holds, and a failure ends the run with its digits. Toward an honest prover Lemma X1 (a) forms them.

K4 has one kind for all lanes. The four kinds that CL treats apart follow as there, by Lemma 4 of LP as Lemmas X9, Y1 and Y3 to Y5 read it. With a dash $`\mathsf{z}^{(i)}`$ leaves before the first echo, so K2 and its bits are tested also in runs with no target run. There they read the digest, sent quotients, own draws and residues only, by the proof of Lemma Y5. At Prove the tests on entries add nothing to a failed witness: $`\lvert\kappa_t\rvert \le b/7 \lt 2^{13}`$ by (K3) of KeyCheck, an entry of $`\mathbf{a}`$ lies under its length, and $`r \le 23.6 \cdot 2^{10}`$. A load passes its test on the form, which reads public names, and its ranges, since a draw of the table for $`\mathsf{os}`$ lies within 155 and a digit in $`[-1024, 1024)`$. Parts (ii) and (iii) read the same member, digest and tags.

*From calls to game U.* Let the turn also hold the words so far, which fix the ready blocks and the length of each reply. The first call of (U2) is the reply to the early test or the request of Answer, whose tests up to the last tag read no digit. The act joins proofs and Check in one bit for each partner, as Lemma X7 counts it. While a write is owed or a verdict waits, rounds of the chain refuse idly like all other steps. A switch between pools of SX and pools of SY that reloads the store settles the write, ends the pools and gives up the load, which (P3) admits. A reply that comes twice is one more reply of the adversary. $`\square`$

## 3. The departures

Lemmas 3 to 7 of CL stand. Lemma 4 there also serves Lemmas X1 (b), X5 and X8, which read of tosses A and B only that the weights are new given the past at the opening of the verifier and equal at all who form them. The lines of [Tables 2 and 3 of CL](glaze-lasting-calls.md#4-the-departures) stay for all steps that SX and SY keep, and those on rows, covers, the spare word, merged blocks and hidden slots go with their steps. Below, 6a, 6b and 7a to 7d are the parts of Lemmas 6 and 7 there. The first reads no game. Beside the uses of a hash that the second lists, the games here add the hop of Lemma X3, which is like that of Theorem 5. Its label serves nothing else, and an input names one set-up, run, prover, use, block, number and entry.

| $`\Pi`$ | SX | Why the bound stays |
|-|-|-|
| $`\mathsf{va}`$ from one query of $`G`$ | 39 streams, one for each entry, in blocks of six numbers; a number of $`Q_2`$ or more is skipped | Prefix and name are one to one. The hop writes the 39 streams together at the first query on one of them, by Lemma 3 (b) of CL. |
| tweaks and labels name column and tree | two lists of trees, under the uses 0 and 3 | Use, column, level and index fix one node; 7a, 7b. So the stops of Lemma T4 keep their count for a call. |
| 220 transfers; uniform weights of toss A | 600 and 384 rows; draws modulo $`Q_2`$ with refusal | Spare rows serve nothing, as in Table 3 of CL; Lemma 3 (b) of CL. |
| samples beside the trees | listed in round 12, before the runs of transfers end | A cheater's step 6 still precedes toss A. A digit that is picked after a sample is a matrix that the past fixes, which [Lemma 9 of the engine](moulin-unaided-engine.md#3-tools) allows. |
| a tag on the string and all fields | cx1; the context of a proof; in a set-up dg, with the listed entry under the hash | 7c, 7d. Links after round 12 read a digest of all samples. A changed entry of rounds 20 and 22 changes the input of the hash, so the test fails off a collision and reads no digit. |
| a hash on the string | no key and no step | The tag names both. A pair meets a context in one test only, so no honest call gives a cheater the hash of a later test. |
| the party puts its own samples at its place | it tests them there | 6a |
| samples and counters are kept | keys are formed at the reply to Upload | Keys are a function of kept bytes, digits and long keys, and only digit tests read them. |
| handed parts | frames with a length in two bytes | The tag covers all bytes. A frame has 23,429 bytes at most, so only a set-up can refuse, by 6a on the values of Lemma 2. |
| streams under names | keys of draws and four seeds for a chain, with no name | 3,382 strings in a session, 18,994 in a call and 1,532 in a block at most, as Game 1 of Theorem X15 counts them. The strings above them name sid, party and block, and a query tests one secret, in $`\varepsilon_1`$ or $`\varepsilon_{\rm P}`$. |
| toss 2 under two labels | the lanes read the 64 bytes behind $`\chi`$ | The stop in the first step of Theorem 5 keeps this string out of all earlier calls, under each label. |
| a leaf gives $`r_x`$ and residues | one stream with a place for each | Places are independent, a draw takes 16 bytes with no refusal, and 48 bytes give a residue within $`2^{-208}`$, which Lemma X8 pays. |
| Table 5 of LX | places, limbs, roots and a list of constraints | Each line of the list is an equation of this table on one-to-one places, both cuts hold on the integers of the witness, and the limbs reach their ranges. |
| each range and equation is tested before the first trial | ranges and the link | Bits, products, top, roots, rests, pad, cuts and slack are formed so that their equations hold once the ranges do, and so are those on $`\mathsf{e}`$ and $`\mathsf{z}`$. Both steps refuse alike, and all constraints hold, as Lemma X3 (c) asks. |
| the signed test | two coins | With exact exponents their chances multiply to that of the test at $`\mathsf{M} = 2`$. The rounding is (P5). |
| | tests on the numbers of a row, on the $`\tau`$ signs of a challenge and on unused bits; wipes; form and ranges at a load | 6a; 6b; Lemma 2 |

**Table 2.** Samples, set-up and proof.<sup>[computed](../code/calc/variants/glaze_lasting_samples_bound.py) for lengths, counts, cuts and coins</sup>

| $`\Pi`$ | SY | Why the bound stays |
|-|-|-|
| six fields | four are always on | Read the task as that of Table 1 of LY with these fields set. sid hashes class, tree and one block ahead. |
| the label of $`\mathsf{a}_j`$ names store, class, sid and $`j`$ | values at the roots, under a label of its own | One to one, as in Table 2 of CL. The hop answers both labels and reads $`L`$ from the class, by Lemma Y3. |
| the digest for $`\chi`$ and $`\beta`$ holds the total of toss 1 | it holds commitments and openings | As in Lemma 4 of CL, all who pass the echo hold one list of openings, by (F1), C5, (S1) and (S2), and so one total. A later digest has its chain in the log, so while honest pieces are unopened some call holds the opening of the first of them at its place, 64 bytes that nothing has read once commitments are ideal. So the stop of Lemma Y5 keeps its price. |
| lanes from the total of toss 1 | from its first 64 bytes ts | the stop in Lemma Y5 |
| sums, squares, openings and words enter the digest | a fold under a label of its own | a link of the chain, by the proof of Lemma Y5; (S1) holds its label |
| $`\mathsf{G}`$ from a toss or a hash | one seed for each row, read by SHAKE256 | The stop in Lemma Y5 keeps the seeds new. SampleInBall may read the same inputs. No game writes there, and the stop of Game 4 comes later. |
| K2 with the factor of the class | the certificate on other constants | reading (d) of Lemma Q9, by Lemma Y3 |
| $`\mathsf{qu}`$ moves $`\mathsf{ct}^{(i)}`$ and the phase | it moves the phase | The rest reads $`\mathsf{ct}^{(i)}`$ less its pad as $`\mathsf{ax} + \mathsf{ph}`$. |
| $`\mathsf{X}`$, $`\mathsf{ps}`$, carries | integer formulas | They are the formulas of LY, and a party reads a carry as a free value in its range. |
| pads on products and squares read the digest | that after step 3; that of the round | Lemma Y5 reads the first. Where pads on squares cancel, all of $`H`$ share the earlier digest too. |
| pads by kind and receiver | one stream for a label, by rank | A place serves one value. |
| fours, units and places | formulas for positions | Each value has a slot of its own, no product comes twice, and there are $`2.5n`$ at most. |
| fields of degree 3 and 5 | $`X^3 - X - 4`$ modulo $`Q`$, $`X^5 - 2`$ modulo $`P`$ | Both are irreducible. |
| seeds of chains | 6,453 in a session | Lemma Y3 |
| after an empty round the reply waits for the word | a word 0 is refused | 6a |

**Table 3.** The optimisations.<sup>[computed](../code/calc/variants/glaze_lasting_samples_bound.py) for carries, layout, fields and counts</sup>

## 4. Proof of Theorem 1

*Game 0.* Follow the proof of Theorem 1 of CL with Lemma 2 and Tables 2 and 3. No line adds a term, changes an act on digits or the last write, or reads a hash in a further way. So $`\varepsilon_{\rm call}`$ and $`Q_ah2^{-98}`$ stay, and so does the $`\mathsf{PRF}`$ of the second key. The win lies in the game of Lemma 2 on $`\Pi`$, which has the bound of Theorem X15, or of Theorem Y (a) for the fields and classes of SY. By (P6) each key that can be won meets the duty on one kind of proof, and by (P7) each honest run has a kind in $`\mathcal{C}`$. Table 4 lists the lines of [the chain](glaze-lasting-bound.md#3-the-chain) that change.

| game | what changes | carried by |
|-|-|-|
| 1b | also: coins of honest blocks and calls and seeds of chains are fresh; the matrix of a trial is entered only if it is kept | proof of X15; [Lemma 5 on the cap](hash-query-cap.md#5-glaze-on-a-lasting-engine-key) |
| 3b | transfers and trees are ideal, with the stops of section 4 of LX; the abort on digits; stops at two vectors, at a place that is not straight and at a false tie; hints go; a hop for each own secret makes honest samples uniform; the signs of $`\mathsf{sk}`$ are drawn afresh | T1 to T3, T4 for its stops, T5; the lemmas on transfers and tweaks in this line of BD; X1, X3 to X8; Q9 (c) |
| 3c | ends at a long shift and at a false claim; hints go; a hop for each store; sessions are $`\mathcal{F}_{\rm last}`$ | LP 2 to 4 and Theorem 5 as X9 reads them; J1 and the engine's lemmas, as in BD; X5, X6 (a); Y1, Y3 to Y5; Q9 (d) |
| 5 | also: cheaters are read from their leaves; the event $`\mathcal{E}`$ prices the stop at a false total | X10, X12 to X14 for A2, A3; Y2, Y4 |
| 6, 7, 8 | also: the signed test; a failed honest witness; coins $`u`$ among the strings of a block | X11; X10 (d); X12, Y2, Y4 |

**Table 4.** Lines 3b and 3c replace those of BD, and the others add to theirs. All words on rows, merged blocks and the tossed proof go.

*The terms.* Write out Theorem X15 on the theorem for the key, as BD does for Theorem Q1. Lemma X8 gives $`\varepsilon_{\rm store}`$, where the tie stays under $`2^{-128.9}`$ and reading (b) has no term. Lemmas X9, Y3 and Y5 give $`\varepsilon_{\rm sess}`$, with the largest third term among the kinds in $`\mathcal{C}`$, and Lemma X14 gives $`\varepsilon_{\rm pre}`$. Its stop off $`\mathcal{E}`$ serves part (b) of Lemma X10 only. Drop it once the stop at a false total stands, which only adds wins, so no reduction tests it. For $`\iota_{\rm X}`$ sum the $`\iota`$ of Lemma X3. A party's set-up has 8,207 samples for 31 verifiers at most. A run of a pool has 99 listed samples and 648 for each partner at most. A proof has 557 listed samples for $`T - 1 \le 16`$ verifiers and 20 for each, and it takes a group of its run. [Theorem 6 on the cap](hash-query-cap.md#5-glaze-on-a-lasting-engine-key) lifts the cap on $`Q_h`$, and the three ways in which the proof of BD holds $`Q_h`$ inside a term stay, with $`Q_h2^{-485}`$ of Lemma X8 in the second.

*The pick loops.* [Lemma 2 of BD](glaze-lasting-bound.md#4-the-pick-loops) asks four things, and they hold in Game 8 of Theorems X15 and Y. The task holds sn. A pick is drawn first, when the list completes, before the coins $`u`$, the named products and all words. A block is complete on one content, which does not hold $`\mathrm{dg}_b`$, by Lemma A8 as Lemmas X14 and Y4 keep it. A list completes only after an honest secret has opened. No other step reads the lower bound in Lemma A9 (d). Lemma X10 (d) holds for each fixed $`\mathbf{k}`$, so for each admissible challenge by (K3). Lemma X11 reads no challenge, Lemma X12 reads $`\mathbf{k}^\circ`$ as a vector of length $`b`$ at most, and Lemma A8 (e) reads the upper bound. What Lemma 2 shows is formed in Games 8 and 9 from sent bytes, digits, long keys, counts and draws of the uniform game, which join the past by Lemma X14.

*Programs and the end.* [Lemma 3 of BD](glaze-lasting-bound.md#5-programs-under-the-widening) reads score, nonce and key check, which do not change. Store, samples and proofs read the signing key only through $`g`$, pair keys, the own key and $`\kappa`$, in Games 2 to 7. So the levelled map of Corollary D2 serves here too. $`\square`$

Tables 2 and 3 read of $`U^\ast`$ only which indices are corrupt. So, as in [the remark after the proof of Theorem 1 of CL](glaze-lasting-calls.md#4-the-departures), a lemma of LX, LY, LP or LS that prices an event at one honest party holds for the bytes of SX and SY, with the stops (S1) and (S2), beside each corrupt set for which it holds on $`\Pi`$.<sup>proof</sup>

## 5. Counts and figures

**Proposition 3.** (a) A pool of SX holds at most 342 attempts and 64 groups, and a party makes the digit tests of Answer on at most 51 attempts. Under SY these counts are 108, 23 and 16 at the cap of class A, 450, 64 and 64 at that of B, and 1,814, 64 and 64 at that of C. (b) If each honest party starts at most $`c \le 2^{54}`$ pools and set-ups under all its records, the caps on $`Q_{\rm run}`$, $`Q_a`$ and $`Q_s`$ hold with no count of attempts. (c) From Game 2 on, $`n_{\rm st} \le R_{\rm s}`$, and $`n_{\rm st}`$ is at most one more than the number of drops at honest parties.<sup>proof; (a) [computed](../code/calc/variants/glaze_lasting_samples_bound.py) on all rows</sup>

*Proof.* Follow [Proposition 4 of BD](glaze-lasting-bound.md#6-counts). SX keeps the layout, section 3 of SY gives the count of samples, and starts, echoes and the last write of a set-up are unchanged. For (b), $`9 \cdot 64 \cdot 2^{54} \lt 2^{64}`$ and $`9 \cdot 1{,}814 \cdot 2^{54} \lt 2^{72}`$. $`\square`$

| row; $`\mathcal{C}`$ | online error | margin in gates | Core | Rough | online error at $`2^{32}`$ starts |
|-|-|-|-|-|-|
| 142; SX | −67.1; −67.1; −67.0 | +5.6; +5.0; +2.9 | +9.6; +2.3; 0.0 | +8.7; +2.3; −1.3 | −92.6; −82.8 |
| 142; classes A to C | −64.3; −64.3; −64.2 | the same | the same | the same | −92.0; −82.8 |
| 142; all classes | the same | +5.5; +4.9; +2.9 | +9.4; +2.3; 0.0 | +8.6; +2.3; −1.3 | the same |
| 142; dash only | −89.5; −82.8; −82.8 | the same | the same | the same | −92.8; −82.8 |
| 147; SX | −67.1; −67.1; −67.0 | +5.6; +5.2; +3.0 | +9.6; +2.7; 0.0 | +8.8; +2.6; −1.2 | −93.3; −83.5 |
| 211; SX | −67.1; −67.1; −67.0 | +0.3; +0.2; −0.1 | +1.7; +1.3; −0.3 | −1.0; −1.0; −2.2 | −95.0; −85.3 |
| 213; class C | −64.3; −64.3; −64.2 | +0.3; +0.2; −0.1 | +1.7; +1.0; −0.5 | −1.0; −1.1; −2.2 | −92.0; −82.8 |

**Table 5.** Theorem 1 at $`R = 1`$ and the caps, on a list of one row: after one set-up; after $`2^{10}`$ starts that leave one store; after $`2^{10}`$ stores. The last column has the first and the third case, with full pools. "The same" is the line above. Errors, margins and rounding are as in [Table 4 of BD](glaze-lasting-bound.md#7-figures).<sup>[computed](../code/calc/variants/glaze_lasting_samples_bound.py); margins estimated, at [the prices of the instances](../security/margins.md#instances)</sup>

At the caps the largest part of the online error is the early test. If $`\mathcal{C}`$ is made up only of classes with a dash, the leading term is a failed honest witness after one set-up and the guess of digits after $`2^{10}`$ starts. In no line does the count of groups enter the online error. On these rows the loss on the core is bounded by 0.49 bit on one store and by 0.65 bit at the cap.<sup>[computed](../code/calc/variants/glaze_lasting_samples_bound.py)</sup> After one set-up on ML-DSA-87's verifier, collisions of 48-byte digests bind in gates, and the engine key binds in Core and Rough. When a coordinator stops set-ups it burns starts, and the own secrets then bind on row 142. With $`2^{10}`$ stores it is the engine key that binds, and Rough is under the level. With ML-DSA-65's verifier the signing key binds, save for Core and Rough at $`2^{10}`$ stores. Doubling $`R`$ never costs more than a bit.

The abort on digits takes under $`2^{31}(T - 1)`$ keys for a run, so $`2^{49}(T - 1)`$ gates at the price of a hash call for each. With the pick loops this work leaves the bound no claim under an advantage of $`2^{-99.9}`$, $`2^{-92.7}`$ and $`2^{-89.8}`$ in gates on row 142, in the three cases of the table, and $`2^{-88.1}`$ and $`2^{-86.7}`$ on rows 211 and 213 in the third. In Rough, where a call costs one step, these are $`2^{-90.9}`$, $`2^{-84.3}`$, $`2^{-80.7}`$, $`2^{-81.3}`$ and $`2^{-79.8}`$.<sup>[estimated](../code/calc/variants/glaze_lasting_samples_bound.py)</sup>

## 6. Second committees

Take [the games of lists and of deals](glaze-lasting-second.md#1-game-and-theorem) of SC, with the called game on samples under each protected key. Hosts keep (L) and (H1) to (H3), with the labels of SX, and (P6) and (P7) hold for each true string or entry. So the word for the form is kept for the member, and it outlasts each drop and each loss of a name, as section 9 of SX asks.

**Corollary 4.** Theorem 1 and Corollary 5 of SC hold with $`\mathsf{B}_0`$ of Theorem 1 here. Let keys on rows and keys on samples be protected together, also records of one description, where all honest parties set one word for a key before they run it and run this form alone on it, each under the premises of its file, with (P6) read for the one key. Then the bounds add, with each name or deal counted in both.<sup>proof, given SC</sup>

*Proof.* Lemma 2 of SC reads key generation only. Beside the test on the form, SX and SY form member, digest and tests on keys as on rows, and the tag of the store covers own secret, digits and all long and joined keys and tags. So Lemma 3 (a) to (c) holds, and part (d) is not read. An own secret and its noises and dithers come from draws of inside runs. An outside run reads vectors $`\mathsf{va}`$ as the adversary does, on a secret of its own, and the hop answers them by uniform values. The other lines of Table 2 of SC stand.

In part (a) the stop on seeds with no name counts calls alone, and salts and seeds of blocks name sid and party. In the sort of part (b) the errors of Lemmas X5, X6, X11 and Y5 read digits, long keys and tosses, which are drawn after the deal goes on, and a hashed one counts only at an input that reaches the nonce of an honest verifier (ii). The factor $`e^{\iota_{\rm X}}`$ bounds a ratio given the past (iv). The solver for $`\mathsf{MLWE}_{\rm own}`$ answers the label for all provers, with $`Q_h`$ samples at most, so it reads no name before the deal goes on (iii). The proof of Corollary 5 reads these steps at the guessed set, whose processes keep their code. For two forms split a win by the word of its key. The game for one form ends when the counted key takes the other word, and it runs all other keys by their code. $`\square`$

On row 142 after one set-up, 1, 8, 32 and 128 numbered names on new seeds leave +5.6, +4.1, +3.0 and +1.7 bits in gates, or +5.5, +3.6, +2.1 and +0.3 with all classes. At 32 names the online error is $`2^{-62.1}`$, or $`2^{-59.3}`$. A coordinator alone spends starts and names. At $`2^{10}`$ starts the level bears 32 names in gates and four in Core and Rough. At $`2^{10}`$ stores it bears four in gates (eight with no optimisation, at 0.01 bit of room), one in Core and none in Rough. On row 211 it bears one name in gates, and none at $`2^{10}`$ stores.<sup>[estimated](../code/calc/variants/glaze_lasting_samples_bound.py)</sup>

## 7. Limits

- No check enforces premises (P6) and (P7), which are left to hosts and callers. The record of a row has no word for this proof, the crates of the other forms accept the key, and a start gets its class from the request. For Theorem 1 there must be one form, the same word at all honest parties, and the line of Table 5 whose set $`\mathcal{C}`$ holds all kinds that any of their callers approves. The sample host stores one word for a folder, so a false deal under $`g`$ in the same folder can set the other word first and bar the form at this party.
- Rows 211 and 213 can go below the level. At the caps their margin is at most 1.7 bits in any measure, they are under the level in Rough from the first set-up, and at $`2^{10}`$ stores they are under it in every measure. On row 142 at $`2^{10}`$ stores, Rough is 1.3 bits short of the level, and Core reaches it with nothing to spare.
- The instance $`\mathsf{MLWE}_{\rm own}`$ is charged once for each honest party and each start of a set-up, with up to $`Q_h`$ samples, and the estimate of [its price](../security/margins.md#instances) is ours, for lattice attacks only, taken at eight samples for each unknown.
- Acts must read public values only. SX inherits this duty from [the specification on rows](../specs/glaze-lasting.md#11-what-the-host-must-ensure), and [section 5 of CL](glaze-lasting-calls.md#5-rules-and-limits) explains why. Time may show counters and counts, but must show no digit, key, tag, own secret, value, noise, dither or place that barred a shift.
- [Crashes, lost marks and chosen bytes](glaze-lasting-samples-state.md), [adaptive corruption](glaze-lasting-samples-adaptive.md) and [quantum queries](glaze-lasting-samples-quantum.md) each have a file to themselves, written for one deal or one description.
- Class W and the optimisations on rows are left out, and [the limits of BD](glaze-lasting-bound.md#8-limits) and SC still apply.

The proofs of Theorem 1, Lemma 2, Proposition 3 and Corollary 4 are on paper. The extent to which the Lean development checks the results they build on is recorded in [the coverage page](../security/coverage.md).
