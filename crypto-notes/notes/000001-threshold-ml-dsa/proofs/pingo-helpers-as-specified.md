# Pingo with helpers: the theorem for the specified form

The result of this file is that [Theorem 2 on helpers online](glaze-helpers-whole.md#4-the-theorems) holds for the seed-based form printed in [the specification](../specs/glaze-helped.md), in a game where the adversary also sees what leaks through running time. From there the bound passes to texts in Lean that are read with random oracles, and under named hypotheses [the crate](../code/glaze/helped/README.md) gives the replies of these texts at cSHAKE256 and SHAKE. That theorem, [section 1 on counts](pingo-counts.md#1-the-model-and-the-theorems) and [sections 1, 2 and 3 on the code's forms](pingo-code-forms.md#1-layouts) are used without restatement. Steps, games, lemmas and notation are inherited from [Pingo's proof](pingo.md) and [the keys](pingo-keys.md), and test names are as in the specification.

Theorem 2 speaks of the [printed programs](pingo-fixed.md#3-the-programs), of uniform bytes and of an adversary restricted to replies. A build differs from that setting in five respects. It runs tests that the printed programs do not, derives its secrets from short strings, reaches the same integers by different steps, takes its coins in another order, and leaks counts and verdicts through its running time. For Pingo on a ramp, the last three are dealt with in the files on counts and on the code's forms. The helper form hardly adds to them. Its new tests look at public values and nothing else, and a stock piece reveals which half-bytes it rejected, which is independent of the values it kept. This lets the proof apply those two files at twenty new parameter sets, once four preliminary steps are done.

## 1. The theorem

**The game** is that of Theorem 2, with gates from all idle signers and five changes.
- *Calls.* Honest parties run sections 4 to 6 of the specification, on one description under version 4, form 1 or 129, and their *hosts*, the machines or calling programs that run them, keep the duties of section 8. The adversary makes the choices that are left to a caller: the sets $`S`$ and $`A`$ for which a key is derived, the bounds on pools, Loads, closes, points taken ahead, and approvals of both kinds, with the names that (C14) and (A6) test.
- *Bytes.* Long-term keys and the values of a run are hashed from a long-term seed of 64 uniform, unseen bytes, which serves nothing else, and from 64 bytes for each run, which are uniform or never repeat under this seed. At Name 48 bytes are uniform and unseen, and the other 16 are fixed before them. All other fresh bytes are as in Theorem 2.
- *Programs.* Steps 3, 5 and 7 run as [layouts](pingo-code-forms.md#1-layouts), by (L1) to (L4), and [section 10 of the specification](../specs/glaze-helped.md#10-test-vectors) asks (L2) of each build. Twist and Matrix run as integer programs, or as the code runs them under [the premise on doubles](pingo-code-forms.md#5-twist-and-matrix-in-doubles). For ML-DSA-65, SampleInBall may stop after 256 bytes and an entry of ExpandA after 336 candidates, and the step then goes on by any fixed rule. Key generation and signing of ML-DSA-87 may refuse at bounds on loops, as in [the game on rejected tries](signer-tries.md#1-what-time-shows), and so may Verify. A refusal of key generation ends the game.
- *Time.* After each call the adversary gets its *trace*, which holds the values of Table 1, and in steps 3, 5 and 7 what (L3) allows. All else takes fixed time.
- *Early ends.* A call may end early and send nothing, at a point that the adversary picks or that the values shown so far fix. Its run, pool or block is then used up, or its process ends, and a Load, a derivation or Approve leaves nothing behind. A string is written whole or not at all. The call counts as run to its end, in all counts and in what Reveal and Approve bind.

| Row | What a trace holds | Source in `src` |
|-|-|-|
| 1 | each value that the call sends, gates of helpers and approval keys among them; at (C3) also the masked $`\kappa`$ of earlier turns | all calls |
| 2 | the digests of the leaves of a block | `session.rs` |
| 3 | each test and program that reads only requests, approvals, values of row 1, the description, public keys and calls on these, with the place where it stops: those of the plain form, (A1) to (A7) and the test of the level | all calls |
| 4 | one verdict for each value that (G2), (G4) or (N3) compares | `keygen.rs`, the engine |
| 5 | (C3), (C9) and (C10) | `session.rs` |
| 6 | (G9) at a Load; at a derivation for a signer set, the verdict of each draw and (K1) to (K3); the room of the pad in Score; the bounds on samplers when a long-term key is derived again | `keygen.rs`, `key.rs`, `session.rs` |
| 7 | in (G5) the verdict of each draw, and the first set and test that fail | `pieces.rs`, `keygen.rs` |
| 8, 9 | the tallies of the loops in steps 3, 5 and 7 | `nonce.rs`, `session.rs` |
| 10 | the places of rejected words in the masks of key generation; in round 3 and at each derivation, the places of refused half-bytes in each stock piece that the party holds, and the verdict on the half-byte after the last value | `keygen.rs`, `pieces.rs` |
| 11 | the rejected tries of the signature on kid, with hints tested after the low bits, and the places that ExpandS refuses | `keygen.rs` |

**Table 1.** The trace. Rows keep their numbers in [Table 1 on counts](pingo-counts.md#1-the-model-and-the-theorems), which gives rows 3, 8, 9 and 11 in full. The kind of a refusal follows from these values.

**Theorem 1.** In this game the bound of Theorem 2 holds for each $`Q_h`$, at the caps on the other counts and also for [the wider win on <i>M</i>′](pingo.md#game-10-and-the-end), with

```math
\varepsilon_{\rm once} = \varepsilon^{\rm K}_{\rm once} + N(R_0 + 1)Q_h2^{-512} + N^2(R_0 + 1)^22^{-512} + Q_n^22^{-257} + Q_h2^{-319.9} + 3Q_h^22^{-513}
```

and all other terms unchanged. K5 reads the specified key check. In $`\varepsilon^{\rm K}_{\rm once}`$ the advantage $`\mathsf{Adv}_{\rm EUF}`$ is against a signer that shows row 11. It is at most the advantage in the standard's game, at $`10^7`$ more signatures and the time of a solver, plus $`\varepsilon_{\rm tr} + 2^{-254.9}`$, by [Corollary 2 on rejected tries](signer-tries.md#2-the-theorem) at $`Q_s = R_0`$ and $`h = Q_h`$. A solver does a constant times the work of the honest steps more. A signature needs $`T_0 - f`$ honest approvals of its context and message under this kid.<sup>[proof](#4-signing)</sup>

In numbers, the loss on the core is unchanged at 0.44 to 0.64 bit. With up to 25 holders and $`2^{64}`$ runs of each, the terms in $`Q_h`$ that are paid once add up to less than $`Q_h2^{-249.7}`$, plus $`Q_h2^{-250.6}`$ for each key. The heaviest terms in this sum are three searches for 32 bytes under each identity key. The rest of $`\varepsilon_{\rm tr}`$ is smaller than $`2^{-123}`$ over all keys, as [for Pingo](pingo-counts.md#1-the-model-and-the-theorems), and smaller than $`2^{-220}`$ at $`2^{10}`$ runs.<sup>[computed](../code/calc/variants/helped_as_specified.py)</sup> The count of runs also enters as the factor $`R`$ and through ML-KEM. At $`R = R_0 = 2^{64}`$ the core loses 64 bits more, the terms in $`Q_h`$ for each key come to $`Q_h2^{-186.6}`$, and those that read no call, [under 2<sup>−90.5</sup> for one key](glaze-helpers-whole.md#3-the-rows), to $`2^{-26.5}`$. ML-KEM then counts $`n_{\rm e} \lt 2^{73.3}`$ times, which gives $`2^{-100.7}`$ for failures and $`Q_h2^{-182.7}`$ if it is priced as a search for 32 bytes, and equal ciphertexts cost $`2^{-114}`$. At $`2^{10}`$ runs each of these figures is smaller by 54 bits or more.<sup>[computed](../code/calc/terms/pingo_dealt.py)</sup>

## 2. First hops

**Lemma 1.** (a) *Public tests.* The adversary can itself play the caller's choices, each early end, and each added test that reads values of row 3 only and comes before its call reads a secret. This costs nothing. (b) *Seeds.* Uniform keys and values can take the place of those from a long-term seed, at $`N(R_0 + 1)Q_h2^{-512} + N^2(R_0 + 1)^22^{-512}`$. (c) *Name.* Game 1 holds with $`Q_h2^{-320}`$ in place of $`Q_h2^{-448}`$. (d) *Bounds.* SampleInBall and ExpandA with no bound can take the place of the bounded ones, at $`Q_h2^{-424}`$.<sup>proof; (d) [computed](../code/calc/variants/helped_as_specified.py)</sup>

*Proof.* (a) Let $`\mathcal{B}`$ run the adversary and stand between it and the parties. The added tests of this form are (C1) on the caller's sets and bounds, (C14) and (A6) on the names in an approval, (A5) at $`N = T`$, (C7) on the own sd of a signer that is no keeper, (G1) on did, the tests of Load on the name of a string, and a refusal of Verify at a bound in (G8). Each is of this kind, since the own sd of such a signer left in plain at Reveal. So $`\mathcal{B}`$ makes the test, with the calls of the oracles that the party would make, and it refuses itself. It hands on an approval with its request as the request of step 6, or of (H5). A derivation makes the tests of step 1 on $`S`$ and $`A`$, and it stays, as a Load does, a call that gives a trace.

At an early end it lets the call run, keeps the trace up to the point of the end and drops the rest. Where a refusal, a close or an end uses up a run, pool, block or process, or leaves a string unwritten, $`\mathcal{B}`$ hands on no later message for it and answers as the party would. The adversary's view stays the same, a certificate verifies in both games or in neither, and by the rule on early ends the complete contents and the counts agree.

(b) This is [the paragraph on values from one seed](pingo-keys.md#3-the-model-and-the-lemma). It asks that kind and index serve one value each. A party holds at most 2,704,156 seeds, so the index fits its four bytes. If the 64 bytes of a run only never repeat, the inputs under run still differ, and each holds the long-term seed. So the values run are again uniform and independent off the same events.

(c) Game 1 aborts if the call of an honest step 1 under fresh is not new. An earlier call must hold the 48 uniform bytes, which costs $`Q_nQ_h2^{-384}`$. Later games read only the 32 bytes that are sent.

(d) is the hop in [the paragraph on bounded samplers](pingo-code-forms.md#1-layouts), which reads no form. $`\square`$

## 3. Keys

**Lemma 2 (the same integers).**
- (a) *Parameter sets.* Tables 1 and 2 of the specification hold the twenty sets of the form o in [Tables 2 and 3 on keys](glaze-helpers-whole.md#3-the-rows). The derived numbers are the constants of the proof, and $`m + \mathrm{extra}`$ is the least length of [its section 1](pingo.md#1-setting-key-and-seeds) for each size $`m`$, also at $`T = 11`$.
- (b) *Level.* The test of the level passes on each description that passes (G0).
- (c) *Shares and rests.* The specified share and rest are $`D`$ times those of the proof. Each set that can be active gives a party a rest that (G5) has checked.
- (d) *Programs.* Parts (a) to (d) of [Lemma 4 on the code's forms](pingo-code-forms.md#3-the-same-integers) hold, for Table, Scan, Shape, Score and Entries.<sup>proof; (a) and the ranges [computed](../code/calc/variants/helped_as_specified.py); Lean: (b) and the last claim of (c) in [Levels, Covers](../lean/ties/Refine/PingoHelped/Statement/Heads.lean "Levels, Covers")</sup>

*Proof.* (a) is a comparison of tables and a run of the formulas. (b) A step forms roots for single parties, pairs, holders of pieces, groups of estimates, which are smaller than $`g'`$, and groups for signing. [Section 1 on keys](glaze-helpers-whole.md#1-the-keys) puts the level at or above all these sizes, and at or under $`N - f`$.

(c) A piece with $`k`$ holders in $`A`$ has the weight $`1/k`$, and $`k`$ divides $`L`$. In steps of $`2^{-10}`$ on Gaussian pieces, and in integers on stock pieces, $`D`$ times a sum is $`L`$ times the sum of the integers drawn. The last line rounds as [the rest of the keys](pingo-keys.md#1-seeds-pieces-rests-and-the-key-check) does. On a ramp (G5) runs on all sets. A member of a team or of a pair holds one piece and is its only holder in $`A`$, so its rest is $`L`$ times this piece. A corner holds two sides, and its rest reads only which other corner is active.

(d) That proof reads of a parameter set only $`B \le 0.17`$ and $`128D \lt 2^{62}`$. Lemmas S, I and B take any scale. Here $`B \lt 0.12`$ and $`D \le 61{,}440`$. On stock pieces a rest is at most 12 in size, so (K1) refuses none. $`\square`$

**Lemma 3 (the trace of keys).** Read the traces of runs, Loads, derivations and Approve as further replies. Then [Lemma 1 on keys](glaze-helpers-whole.md#2-the-lemma-on-keys) holds at its terms, for the specified check and with $`\mathsf{Adv}_{\rm EUF}`$ as in Theorem 1. In game $`(r)`$ each value of these traces is a function of the view, the log, known values, the long-term keys, the hedges and places that the game draws, and it reads no hidden draw.<sup>proof</sup>

*Proof.* We read [Lemma 2 on counts](pingo-counts.md#3-proof-of-theorem-1) on the lists of this form. Rows 1 and 3 are replies and public values. In round 3, $`\rho`$ and the salt are among these, since (G3) has passed on all coins. Approve shows these two rows only.

*Row 4.* Off (B6) (b), a test of (G2) or (G4) under an inner key passes exactly on the bytes that the other end has sent on an equal input, which the log shows. Toward a corrupt end it reads known values. On a ciphertext that is not inner the reductions for ML-KEM ask their oracle. The first test that fails ends the run, so the verdicts give its place.

*Row 6* is constant. A string is written whole, after (G5) has passed, and only its party writes it, so its tag holds, its draws pass again, and by Lemma 2 (c) so does the check. An idle signer of a named set makes the draws alone. A listed key has been derived once, so its samplers pass again.

*Row 7* differs from a pass only in a run that fails (G5). By Table 4 of the specification a run draws after (G3) and (G4), so its name is numbered, and steps 1 to 4 in [the proof of Lemma K](pingo-keys.md#4-proof-views-seeds-and-order) count its calls as before, with one input for each use. On another name than number $`r`$ it reads real values, which are independent of the hidden draws. On this name step 5 of that proof lets it go on and shows a pass, which is exact on wins for any check that the run makes.

*Row 10.* A mask and a stock piece are loops by rejection with no input. By [Lemma 1 on layouts](pingo-code-forms.md#1-layouts), read with no inputs, the values kept are independent of the places of refused words and of the half-byte after the last value, which is a spare word. So the game draws places and this verdict at the first honest read of a stream, and holders of one root show one list. It draws the values of a hidden piece at $`\tau`$, as step 6 of that proof does, and a mask stays uniform given its places. A derivation repeats the list of round 3. The stream is read as far as it takes, so no draw fails, and the loop ends with chance 1. The solver of K7 draws the places itself, and no honest root is ever shown.

*Row 11.* The reduction for (B5) takes it from its signer, with each refusal at a bound, and later games hold the identity keys and hedges. [The five premises](signer-tries.md#4-in-the-proof-of-a-design) hold. After Lemma 1 (b) the seed of a key and each hedge are uniform and serve nothing else. A run signs once, on the public string kid ‖ $`i`$, (B5) counts it from the call on, and both SHAKE functions are oracles of the model. $`\square`$

**The form 2.** Lemmas 1 to 3 also hold on [dealt masks](../specs/glaze-helped-dealt.md), with (G0), the level and $`V_2`$ as that specification reads them, apart from Lemma 2 (a) and the claim on Entries. The five rounds, Load and the duty on Name are the same. A party holds at most 134,596 seeds and has one rest, its piece, and steps name groups of at most $`a + 1 = g \le N - f`$ parties. Table, Scan, Shape and Score are the base's, at $`B \le 0.0463`$ and $`D = 2^{10}`$, and [Lemma W9 (a)](pingo-wider-check.md#36-the-programs) gives Lemma I.<sup>proof</sup>

## 4. Signing

**Lemma 4 (signing).** (a) After Game 2 the layouts can give way to the printed programs on a tape, with the printed trace and the spare words in view. This is exact. (b) With the traces of steps 1 to 9 in view, Games 1 to 10 of Theorem 2 hold at their prices, the first two on layouts.<sup>proof</sup>

*Proof. Games 1 and 2.* Under each kid a derived key gives regular inputs, so the rules on layouts apply. The aborts of Game 1 are unions over new calls. Lemma 1 on keys takes any signing code, under all keys, also code that forms traces. The stops of Game 2 ask that a seed, the fresh bytes under draw, the seed of a block and a string for Sample or the rounding serve as inputs of calls only. A trace reads requests, regular inputs and outputs of streams, and by (L2) and (L3) no position and no value that shows reads a bit of these strings. By (L1) a label meets the inputs of the printed programs, under $`2^{76.7}`$ in the mean by [section 3 on keys](glaze-helpers-whole.md#3-the-rows). So the stops keep their prices and give (P3). Pools under other keys keep their layouts, and all later games run them on real values.

(a) This is the hop in the proof of [Theorem 2 on the code's forms](pingo-code-forms.md#1-layouts), under static corruption. It reads three more facts. The streams under draw, sample and round are uniform and read by their own step only. This is (P3), since the own seed is that of a group of one, which K3 hides, and the second read at Commit is the same run of Fix, which takes no input. A stream meets one list of inputs. This is (P1), since pid hashes $`A`$ and so fixes turns, places and rests. And the inputs are regular. K5 holds for each set that can be active, and Steer gives an admissible pick or none on each $`\mu`$, also on a free one at a helper. No program reads $`V`$ or a role.

(b) from Game 3 on. *Tallies.* Game 6 takes the order of [the paragraph on counts that show](pingo-fixed.md#5-what-must-run-in-constant-time). It reads Lemma F, whose constants section 3 on keys gives for these sets. A latent waits until its state opens, in the sense of section 4 there. A helper draws, scores and proves with no approval, and $`Q_a`$ and $`Q_s`$ count these steps as they count those of an approver.

*Other rows.* Lemma 2 on counts treats rows 1 to 6 by Games 4 and 5, [Lemma C5 of the engine](pingo-coin.md#5-lemmas) and [Lemmas B and I](pingo-fixed.md#3-the-programs), which hold here. Its sum $`s_{\rm pool}`$ counts each masked $`\kappa`$, sent or not. What helpers add stands in Reveal. A gate is a sent value, and a keeper forms the gates and approval keys under its covers and tests none of them. (A2) to (A4), (C6) and (C14) read $`V`$, $`S`$, the approval and the own cm, which left in Commit. Steer and (C7) read $`\mu`$, the padded sum and the strings sd of the request, and the stops of [Lemma W2](pingo-wider-check.md#21-helpers) cover their calls. Only steps 5 to 9 read the bits $`b_U`$, after a pass, so the environment of [Theorem C](pingo-coin.md#6-the-theorem) keeps its rule. $`\square`$

*Proof of Theorem 1.* In the real game apply Lemma 1 (a), (b) and (d). Lemma 2 then puts the printed Shape with (K1), Score and Entries in place of the specified ones, and [Theorem 5 on the code's forms](pingo-code-forms.md#5-twist-and-matrix-in-doubles), which reads no parameter set, gives Twist and Matrix. Game 1 takes Lemma 1 (c), Game 2 takes Lemma 3, and Lemma 4 gives the rest. Table 2 lists what is left of the departures. The terms of Lemma 1 (c) and (d) sum to under $`Q_h2^{-319.9}`$. They and those of (b) are unions over calls, and $`\varepsilon_{\rm tr}`$ is stated for each $`h`$, so [the bound past the cap](hash-query-cap.md#4-pingo) stands. $`\square`$

| Departure | What covers it |
|-|-|
| fewer parameter sets; turns by pool, with the named set first; gates from all idle signers; the form 129 | Lemma 2 (a); choices that [section 4 on keys](glaze-helpers-whole.md#4-the-theorems) allows |
| blocks of one size; own entries put in by the signer | step 1 and the rule on own entries in [section 3 of Pingo's proof](pingo.md#3-the-protocol) |
| teams, $`V`$ and $`R`$ as sets of bits | one encoding, with no repeat |
| the streams coin-draw and coin-blind | [the paragraph under Table 1 of the engine](pingo-coin.md#2-bits-on-points) |
| sets, bounds, context, message and did from the caller; further tests | Lemma 1 (a) |
| values from one seed; a number in the bytes of Name; bounds on SampleInBall and ExpandA | Lemma 1 (b), (c), (d) |
| the test of the level; the tests of a Load and of a derivation | Lemmas 2 (b), (c) and 3 |
| (K1) and (K2); further tests in Entries and Score; Scan and Table | Lemma 2 (d) |
| the order of private draws, and four tries side by side | Lemma 4 (a) |
| doubles in Twist and Matrix | Theorem 5 on the code's forms |
| what time shows | Lemmas 3 and 4 (b) |
| points of $`\kappa`$, points taken ahead, a second program for Keccak | the same functions of values that the signer holds, in fixed time |

**Table 2.** The departures in [Table 10 of the base](../specs/pingo.md#11-where-this-form-departs-from-the-proof) and [Table 6 of the specification](../specs/glaze-helped.md#9-where-this-form-departs-from-the-proof).

### Known bytes at Name

Theorem 1 needs 48 unseen bytes at Name, and a stuck or predictable source does not supply them. In that case the bound relies on the number of [duty 8](../specs/glaze-helped.md#8-what-opens-and-what-the-caller-must-ensure), provided the adversary cannot steer the bytes.

**Lemma 5 (known bytes at Name).** Take the game of Theorem 1 with one change. Each honest party has a list of $`Q_n`$ distinct strings of 64 bytes, given by a public program from the start and fixed with no call under the label fresh. Each Name of this party takes a string of its list that the adversary picks and that no earlier Name on the same store took. (a) The bound of Theorem 1 holds with $`NQ_n^22^{-257} + Q_h2^{-424}`$ in place of $`Q_n^22^{-257} + Q_h2^{-319.9}`$, and with $`Q_h^22^{-512} + Q_h2^{-512}`$ more for each key. If each store has a list of its own, the first term is $`NR_0Q_n^22^{-257}`$. (b) For lists of $`M`$ strings read $`M`$ for $`Q_n`$ in the first term, or put $`Q_h^22^{-257}`$ in its place if that is less. If the adversary may choose the 48 bytes beside the number, the first term is $`Q_h^22^{-257}`$.<sup>proof</sup>

A simple counter, incremented only by calls of Name and with refused calls counted in $`Q_n`$, produces a list as in (a) alongside 48 bytes that are stuck or a function of the counter. Part (b) covers cases in which requests can steer the number or the 48 bytes, for example a clock, a per-process range of numbers, or a source shared with other calls. At $`2^{128.5}`$ calls and beyond, the term $`Q_h^22^{-257}`$ no longer gives a bound.

*Proof.* The games read the bytes of Name in three places. The first is (P1), and with it the clause of [(E4)](pingo-coin.md#1-setting-and-goal) on at most one run on a name. At step 1, Game 1 now aborts only if two runs on one store of an honest party send equal 32 bytes, and its aborts on digests stay. This needs two strings of one list with equal values under fresh. It is an event on the table at fixed inputs, of chance $`Q_n^22^{-257}`$ for each list. It reads no count of calls, so looking ahead does not raise it, and the bound past the cap takes it. Lemma 1 (a) stands, since a Name that $`\mathcal{B}`$ refuses itself only skips a string. A run finds its own bytes at its place in the list of step 1, and pid fixes kid, request and this list by (P2), so (P1) follows under the key of Game 2, where a party has one store under kid by (B1) and Lemma 1 (i) of [the keys](pingo-keys.md#4-proof-views-seeds-and-order). Equal bytes at two parties do no harm, since each reads its own place. For steered or chosen bytes the event is also a collision among the calls under fresh, which gives (b).

The other two places are [Lemma 4 (a) of the base](pingo.md#5-lemmas) and the third part of [the event B<sub>1</sub>](pingo-coin.md#5-lemmas) of the engine. They use the bytes only to show that a name on which honest signers run was hashed after the seeds were fixed. The identifier of the key gives this. [Step 2 on keys](pingo-keys.md#4-proof-views-seeds-and-order) splits the event by the number $`r`$ of a name sid. The roots of all honest runs on it are fixed at the numbering, and the salt is drawn after it. A name pid holds kid, and kid is the digest of a record that holds the salt. At the end of Game 2, for the number $`r`$, abort when the first honest party signs a kid on this name if a call under pool that was made before the numbering holds this kid. The test comes before any pool under the key and reads the log, so it belongs to the environment of Theorem C, Game 3 keeps it, and it is dropped after Game 4. The event $`\mathsf{B}_1`$ loses its third part. The call under id on this record is made after the numbering, unless an earlier call held the salt, at $`Q_h2^{-512}`$. A new call under id returns a string that was held earlier with chance $`Q_h2^{-512}`$, so $`Q_h^22^{-512}`$ in all. Off this abort, draw ahead the values under sigma on the fixed roots for every kid. Then each call of a folding or of the engine's chain that the view of an honest signer holds names one kid through (P2), and so all seeds, before its coins are drawn. This is all that the two proofs ask, and their terms $`Q_hQ_n^22^{-512}`$ fall away.

No other game reads these bytes. Streams are hidden by their seeds (P3), draws by the own seed, leaves by salts, commitments by sd, and Game 7 rests on the cells of honest signers. $`\square`$

## 5. The code

Theorem 1 is stated with random oracles, and the refinement proofs are about fixed functions. Lean texts bridge the two.

**Corollary 2.** (a) Read the texts of Table 3 with the oracles in place of cSHAKE256 and SHAKE, on ML-KEM-1024 and on ML-DSA-87 at the code's bounds on loops, and with the traces of section 1. Then they are honest parties of Theorem 1, with the same bound. (b) Take a build of the crate with no feature, on words of 64 bits and under the premise on doubles, and four more premises.
- The compiler, the translation to Lean and its models of library calls keep the values that the source computes.
- Calls into ML-KEM-1024 and ML-DSA-87 compute the functions of the standards, at the code's bounds on loops.
- cSHAKE256 meets [Prompt](../lean/ties/Refine/Pingo/Statement/Draws.lean "Prompt"), a bound on steps: the waiting line of the rounding ends within $`2^{56}`$ turns, for all strings of 64 bytes and all centres below $`2^{110}`$.
- Time and addresses show only functions of the values that row 3 names and of those that the source marks as open.

Then the calls of the build for key generation, Load, `Store::key`, `Store::approve` and `Pool`, but for `stored`, give the replies of these texts at cSHAKE256 and SHAKE, on any bytes, and they show no more than these traces.<sup>proof, on the refinement proofs below</sup>

| Part | Texts and claims in Lean |
|-|-|
| descriptions, level, lists | [Planning](../lean/ties/Refine/PingoHelped/Statement/Heads.lean "Refine.PingoHelped.planning") |
| long-term keys and did, by `enrol` and `digest` | [Loads](../lean/ties/Refine/Pingo/Statement/Keys.lean "Refine.Pingo.keying, Refine.Pingo.stored") |
| five rounds and Load | [the rounds](../lean/ties/Refine/PingoHelped/Statement/Rounds.lean), [Keying](../lean/ties/Refine/PingoHelped/Statement/Keys.lean "Refine.PingoHelped.keying") |
| seeds, shares, rests, Approve | [the pieces](../lean/ties/Refine/PingoHelped/Statement/Pieces.lean), [Stored](../lean/ties/Refine/PingoHelped/Statement/Store.lean "Refine.PingoHelped.stored") |
| Shape, for $`D`$ from 2 to $`2^{16}`$; Nonce; Score, Entries, Fold and Point | [KeyCheck](../lean/ties/Refine/PingoHelped/Statement/Shape.lean "Refine.PingoHelped.keyCheck"), [Nonces](../lean/ties/Refine/PingoHelped/Statement/Nonce.lean "Refine.PingoHelped.draws"), [the parts](../lean/ties/Refine/PingoHelped/Statement/Parts.lean "Refine.PingoHelped.parts") |
| the engine, on places in any order and on one named set | [Engines](../lean/ties/Refine/PingoHelped/Statement/Engine.lean "Refine.PingoHelped.engine") |
| Steer, Twist and Matrix; Fix, Latent and Nonce as calls of a step | [OwnRest, Joined](../lean/ties/Refine/PingoHelped/Statement/Draws.lean "Refine.PingoHelped.ownCalls"), with Glues in Stored; [Twists](../lean/ties/Refine/Pingo/Statement/Steering.lean "Refine.Pingo.rotating") |
| the steps of a signer, on a loaded key and the crate's own calls | [the steps](../lean/ties/Refine/PingoHelped/Statement/Steps.lean), [Refines](../lean/ties/Refine/PingoHelped/Statement/Calls.lean "Refine.PingoHelped.session"), [Composes](../lean/ties/Refine/PingoHelped/Statement/Whole.lean "Refine.PingoHelped.composed"), [Families](../lean/ties/Refine/PingoHelped/Statement/Opened.lean "Refine.PingoHelped.opened") |

**Table 3.** The texts, and the refinement proofs from the translated code to them.

*Proof.* (a) The texts are sections 3 to 6 of the specification, with the sections of the base that these name, by reading, and they compute in exact integers. They leave out the test of the level, which passes by Lemma 2 (b). The text of the steps takes engine, Steer, Twist, Matrix and draws as parameters, and we put in the programs that the two rows above it name. Roots, Commit and Score read their draws in the order of the plain form, on the turns and slots of this form, and Fix, Latent and Nonce are the programs of the claims on the base. So they are the layouts of [Table 1 on the code's forms](pingo-code-forms.md#2-the-layouts-of-the-code), and the two paragraphs under it give (L1), (L2) and the bound on spare calls, with Lemma 2 (d) for Lemma 4 there. The texts bound SampleInBall and ExpandA as the game allows, SampleInBall at [256 bytes read](../lean/BOUNDS.md#s3): Steer takes a short challenge as not admissible, Answer goes on with it, and missing values of the matrix are zero. A text gives no value where a line passes $`2^{56}`$ turns, which is an early end at a point that tallies fix.

(b) *Replies.* By the premise on compiler and translation, the claims on the translated code hold for the build. Refines takes engine, rotation, steering and draws as any functions that the crate's calls compute, and Composes gives such functions for each loaded key. A call of the crate is itself a function, so on the inputs of a step these are the ones that Engines, Twists, OwnRest and Joined name. The texts form estimates by group, as the specification does, so the claims also cover the code's sums by piece and its words that wrap. Their premises Proposes and Matrices are Theorem 5 on the code's forms. They take an allocator that never refuses, and a refusal is an early end, since sizes follow from public values and tallies.

*Time.* Table 1 holds each value that the crate, and the parts of `pingo`, `glaze`, `mldsa` and `kem` that it calls, mark as open, but for the verdicts of lanes with no place, which are spare words. ML-KEM expands its matrix again in rounds 1 and 2, from a seed that the listed key holds, which is row 3. Checks for overflow read secrets, and by the claims of no panic they always pass. $`\square`$

[The remark after Lemma 3 on the code's forms](pingo-code-forms.md#2-the-layouts-of-the-code) shows that, for a random oracle, Prompt fails with probability less than $`2^{-2^{56}}`$.

## 6. Rules and limits

A verdict that leaks through running time can depend on a secret if the adversary picks the input under test. The order of steps follows three rules that prevent this.

- *Supplied challenges are not tested.* Score tests $`\lVert\kappa c\rVert`$ on the challenge the party picked, where it passes. If the challenge came from a request instead, this verdict would depend on $`\kappa`$. An idle signer puts $`\tilde{c}`$ into its points and runs no test on it.
- *A signer takes its own sd from the request.* At Score it tests this sd against its cm by (C7), as it does all others, and steers on the cells that these open. Steer need not run in constant time. If a keeper steered on the sd it kept, it would leak a function of its cells before its gates open.
- *Run and derivation share a check.* A rest that (G5) does not cover would [leak its verdict under a live key](pingo-keys.md#7-rules-and-limits). To rule that out, a corner checks both of its rests.

The result has the following limits.

1. *Timing.* That a build leaks nothing beyond its traces is a hypothesis about the compiler, the processor and the ML-KEM crate. [A check](../code/ct.sh) looks for other branches and addresses along the paths it executes, and [the README](../code/glaze/helped/README.md) lists those paths. In the ML-KEM crate it [reports such places without failing on them](../code/common/ct/README.md), and thus does not test Decaps, which row 4 of Table 1 rests on.
2. *Lean texts.* They are matched to the specification by eye, and no game on them is played in Lean. Prompt, the premise on doubles, ML-KEM-1024 and the link to [the refinement proof for ML-DSA](../lean/ties/Refine/Mldsa/Main.lean) are hypotheses.
3. *Model.* The model is unchanged from Theorem 2: static corruption, classical queries, one description, no state reset or cloning, and no repeated bytes at Name. Known bytes at Name are covered by [Lemma 5](#known-bytes-at-name), and bytes that the adversary steers cost up to $`Q_h^22^{-257}`$. The model leaves out keys and coins from a dealer, which tests use. Extensions of Theorem 1 to [adaptive corruption and the strong form](pingo-helpers-notions.md#5-the-specified-forms-and-limits), to [quantum queries](pingo-helpers-quantum.md#1-the-game-and-the-theorems) and to [several descriptions on one seed](pingo-helpers-committees.md#1-the-game-and-the-theorems) are in other files.
4. *Approvals.* An approval counts as soon as the call is made. A host has given it even if the host saw Reveal or Approve end early, and the signature on kid counts the same way. If a run ends in round 5, a certified key can be left for which this party holds no string. The duty on naming a kid guards against using such a key.
