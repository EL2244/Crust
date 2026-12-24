# Unaided Moulin: failed key generations and refused words

This page extends [the proof of unaided Moulin](moulin-unaided.md), itself built on [the proof of the signing layer](moulin-signing.md), and assumes both. Two results are added. The first is that key generations that end before the late seed, or that fail C10, barely raise the core term of unaided Moulin if the others are capped. The second is Lemma 4: a draw from a stream may reveal which words it refused, and the theorems the lemma names need no change.

In the proof of unaided Moulin, one of $`Q_{\mathrm{kg}}`$ key generations is guessed, and each doubling of this cap weakens every term apart from those of the channels by one bit. Even honest key generation sometimes fails. An honest run fails C10 with probability 0.04, and a lopsided key raises this to 0.11.<sup>[computed](../code/calc/moulin/keys.py)</sup> To get a key except with probability $`2^{-20}`$, the cap has to be 5 or 7. Our response is to separate the key generations that can affect security from those that cannot. Two kinds go uncounted in the core term: key generations that end before an honest party sends its share of the late seed, and key generations that fail C10 on checked values at every honest party that sent it. If the rest are capped, the core term is multiplied, in total, by one factor under 1.21. The core term then counts keys that may be valid, and the ring-LWE and statistical terms count committees. In the module-LWE and ML-KEM terms, each key generation is still counted once. Static and adaptive corruption, classical and quantum queries, late approval, the strong form and key sets 1 to 3 all fall within the result. No claim is made under state reset or cloning, since either can roll back a record of a trial.

Lemma 4 is needed by the code when it tests whole blocks ahead, because each draw from a stream may then show the pattern of its refused words.

The two proofs above fix the symbols used here. *Static* lemmas are those of the first of them (the proof of unaided Moulin), *adaptive* lemmas those of [the adaptive proof](adaptive-moulin-unaided.md), and *quantum* lemmas those of [the quantum proof](adaptive-quantum-moulin-unaided.md). The proofs are paper proofs, and nothing on this page is checked in Lean.

## 1. Counts

A *trial* is a key generation, named by its $`\mathsf{sid}`$. It is *open* at an honest party from the step in which this party sends its share of the late seed $`\mathsf{sd}`$. The party *clears* it if it passes C5 and C6 on the call that reveals the test bits and $`\tilde{\mathbf{t}}`$, and the values that passed fail C10. Three counts take the place of $`Q_{\mathrm{kg}}`$, and $`Q_c`$ still counts the key sessions of one history.

| Symbol | Counts |
|-|-|
| $`Q_{\mathrm{fc}}`$ | first committees: those named ahead (static), or those with a first pass of the echo of toss 1 in a trial (adaptive, quantum) |
| $`Q_c^+ \le 2^{22} + 1`$ | key sessions, trials among them, in all histories that start at one first committee, counted as $`Q_{\mathrm{rs}}`$ is |
| $`Q_{\mathrm{val}}`$ | a bound on the sum of the caps on open trials |

Each first committee has such a cap, fixed when it is named or before that first pass. The adversary loses if an honest party holds more trials that are open and not cleared.

**The game of trials.** $`\mathcal{B}`$ queries the oracles at any time, names a number $`j`$ before its first call of an instance, and calls up to $`Q_c^+`$ instances of $`\mathcal{F}_{\mathrm{sign}}`$ on common oracles. Each takes at most $`Q_c`$ calls of Convert, all together take at most $`Q_s`$ of Open, and $`Q_h`$, or $`Q`$, $`D`$ and $`n`$, count $`\mathcal{B}`$, all instances and the test for a win at instance $`j`$. An instance takes Block, or a second Convert, only once it has shown a valid key. Number the instances with a valid key in the order in which their first seeds show. $`\mathcal{B}`$ wins if it wins the signing game at instance number $`j`$. The late and [the strong game](moulin-strong.md#2-the-theorems) are read alike, and $`\mathsf{Adv}^{\mathrm{tr}}`$ is the chance of a win.

## 2. Results

**Lemma 1 (valid keys).** For a table of $`\mathsf{Xof}`$ let $`p`$ be the chance that a fresh draw of $`(\mathsf{sd}, \mathbf{s}, \pmb{\kappa})`$ is valid. Then $`p \ge p_{\mathrm{v}}`$ for all tables but a share $`e^{-2^{215}}`$, with $`p_{\mathrm{v}} = 0.89`$ for the standard key and 0.83 for both sets of the lopsided key.<sup>proof, [computed](../code/calc/moulin/restarts.py)</sup>

**Theorem 2 (trials).** Let $`\mathsf{Bd} \ge 2^{-139}`$ bound the signing, late or strong game for one key, for classical or quantum queries, at these counts with $`30Q_c^+`$ more classical calls. Then $`\mathsf{Adv}^{\mathrm{tr}} \le 1.0002\,(\mathsf{Bd} + 2^{-367})/p_{\mathrm{v}}`$.<sup>proof, [computed](../code/calc/moulin/restarts.py)</sup>

**Theorem 3 (protocol).** On the counts of section 1, static Theorem 1 holds in the form

```math
\Pr[\text{forgery}] \le \mathsf{Chan} + Q_{\mathrm{fc}}\Bigl((Q_c^+ + 1)\mathsf{Trap} + \Sigma_1 + \mathsf{gr}\bigl(Q_{\mathrm{run}}\mathsf{Eng}^+ + \Sigma_2^+\bigr)\Bigr) + \mathsf{gr}\,Q_{\mathrm{val}}\mathsf{Adv}^{\mathrm{tr}},
```

with $`\mathsf{gr} = e^{Q_{\mathrm{run}}2^{-75.78}}`$, $`\mathsf{Eng}^+ = 5\,\mathsf{RLWE} + 256(Q_c^+ + 1)\mathsf{MLWE}_{38} + 2^{-300}`$ and $`\Sigma_2^+ = (Q_s + 2Q_{\mathrm{run}} + 3Q_c^+)P^{-3}`$. In adaptive Theorem 1, and in the term $`Z`$ of quantum Theorem 1, put $`Q_c^+`$ for $`Q_c`$ and $`Q_{\mathrm{fc}}`$ for $`Q_{\mathrm{kg}}`$ on all terms but the last, and $`Q_{\mathrm{val}}\mathsf{Adv}^{\mathrm{tr}}`$ for $`Q_{\mathrm{kg}}\mathsf{Adv}^{\mathrm{sign}}`$. Quantum Corollary 3, late approval and the strong form take these bounds. At [key sets 1 to 3](moulin-key-sets.md#2-the-theorems) take the premises of Theorem 2 there, $`\mathsf{Bd}`$ from that file and the least $`p_{\mathrm{v}}`$ of the sets that are served.<sup>[proof](#3-proofs)</sup>

For one committee and a cap of 1, failed trials in any number up to $`Q_c^+`$ cost the core term 0.17 bit, or 0.27 bit on a lopsided key. If the sampled probabilities 0.96 and 0.89 replaced $`p_{\mathrm{v}}`$, the two figures would be 0.06 and 0.17 bit.<sup>[computed](../code/calc/moulin/restarts.py)</sup> Theorem 2 is the counterpart, for this functionality, of [the step on failed tests](many-keys-runs.md#2-failed-tests), extended to quantum queries. This page does not change the bound for [late naming with a standard PRF](late-key-generation.md#2-the-theorems), which counts every key generation.

## 3. Proofs

*Proof of Lemma 1.* The chance $`p`$ is a mean over $`\rho`$ of values in $`[0, 1]`$ that are independent over $`\mathsf{Xof}`$, with weights below $`2^{-255.9}`$ (Lemma 11 on the signing layer). By Hoeffding's bound it lies within $`2^{-20}`$ of $`\bar{p}`$, the chance for a uniform $`\mathbf{A}`$. We bound $`\bar{p}`$ by the chance of the range test less the chances that a test bit is 0.

*Range.* Put $`a_i = (\bar{\mathbf{A}}\mathbf{s})_i`$, with $`\lvert a_i\rvert \lt mq`$ for $`m = 2{,}561`$ or 9,601. Since $`P \gt (2^{20} + m)q`$, exactly $`\lvert\lfloor a_i/q\rfloor\rvert`$ values of $`\kappa_i`$ are refused. So given $`\mathbf{A}`$ and $`\mathbf{s}`$ the test passes with chance at least $`\exp(-\sum_i\lvert\lfloor a_i/q\rfloor\rvert/(2^{20} - m))`$, and Jensen's inequality moves the mean into the exponent. By symmetry the mean of $`\lvert\lfloor a_i/q\rfloor\rvert`$ is at most $`\mathbb{E}\lvert X\rvert + 4/q + \frac12`$, where $`X`$ sums 1,280 independent terms $`Us`$ with $`U`$ uniform on $`[-\frac12, \frac12]`$: adding a centred uniform term to each entry of $`\mathbf{A}`$ can only raise the mean size. The polynomial of degree 23 in $`y`$ that meets $`\sqrt{y}`$ twice at each of 12 points lies above it, since the even derivatives of $`\sqrt{y}`$ are negative. Its mean at $`y = X^2`$ follows from the exact moments. The test passes with chance at least 0.967, or 0.895.

*First bit.* An exact count gives at most 0.0051.

*Second bit.* Let $`\mathsf{sm} = \sum_{0 \lt j \lt 128}\Gamma'^2_j`$. Expand $`\mathsf{sm}^k`$ into monomials in the coefficients of $`\mathbf{s}`$. Each has a nonnegative mean. So the mean of $`\mathsf{sm}^k`$ can only rise if all signs turn positive, which is the ring $`X^{256} - 1`$, and if normal values of the same variance, whose even moments are larger, replace the coefficients. There Parseval's identity gives $`\mathsf{sm} \le \frac1{512}\sum_r(\mathsf{G}_r - \mathsf{c})^2`$ for each constant $`\mathsf{c}`$, where $`\mathsf{G}_r`$ is the value of $`\Gamma'`$ at root $`r`$. These values are equal at conjugate roots and else independent: weighted sums of 11 exponential values at 127 pairs, and of 11 squared normals at $`\pm1`$. Markov's inequality on the best moment gives 0.067, or 0.056. $`\square`$

*Proof of Theorem 2.* Call the first output of an instance's first Convert its *head*. It is $`\mathbf{s}_1 - \mathsf{wm}`$, and nothing else reads this $`\mathsf{wm}`$.

1. Draw each head from $`D_{\sigma_W}`$ with no term in $`\mathbf{s}_1`$. As in Lemma 4 on the signing layer, samplers cost the factor $`e^{2^{-88.5}}`$ for each head. For fixed keys, Hölder's inequality at the order $`2^{20}`$ costs $`e^{2^{20}\mathsf{hr}}`$ for each head and the power $`1 - 2^{-20}`$, where $`\mathsf{hr} = \lVert\mathbf{s}_1\rVert^2/2\sigma_W^2`$ is below $`2^{-60.4}`$, or $`2^{-56.5}`$ for any lopsided key. Jensen's inequality takes the mean over the keys.
2. Now nothing reads $`\mathbf{s}`$ or $`\pmb{\kappa}`$ before the first seed, so draw them with it. Fix all tables. If this draw is valid and $`j - 1`$ valid ones came before, the instance is the *target*: drop the draw, and draw again given that the result is valid. This is exact.
3. Let the second draw be a plain one, and let $`\mathcal{B}`$ lose if it is not valid. Off the tables of Lemma 1, domination costs $`1/p_{\mathrm{v}}`$.
4. A caller $`\mathcal{B}'`$ draws all heads by finite samplers, at $`2^{-390}`$ each, makes and tests the first draw of each instance, on 30 calls of $`\mathsf{Xof}`$, and plays all instances but the target on these draws. At the target it calls KeyGen and Convert on the identifier that $`\mathcal{B}`$ named, ignores the head that it gets, and passes all later calls on. This is a play of the game for one key, with the same win.

The factors and the power stay below 1.0002 from $`2^{-139}`$ on. Steps 1 to 3 change only the game's draws, so they hold against [the shadow](quantum-lift.md#2-the-shadow), and $`\mathcal{B}'`$ passes each query on by one call. $`\square`$

*Proof of Theorem 3.* Let Game 4 fix a first committee, and let the target be all histories that start there. Give each committee as many fresh numbers as its cap, in the act that names the sets $`C`$ (static) or at its first pass. Up to that time the games for different committees agree, so for each of the $`Q_{\mathrm{val}}`$ numbers one $`\mathcal{B}`$ takes the committee that gets it and names its place $`j`$ there.

*Static.* All trials have one set $`C`$ and one $`i_0`$, so one write serves the unseeded matrices, and at most $`Q_c^+`$ seed openings follow. Static Lemma 4 and facts (F1) to (F5) of [the engine's proof](moulin-unaided-engine.md#1-setting-and-statement) hold history by history, and a run still knows after round 0 whether it is served. Only the guess in engine Lemma 17(c) reads that there is one trial. Let it name the unseeded matrix of $`i_0`$ or one of $`128Q_c^+`$ seeded ones. Game 6 treats each history with an instance of its own, and $`i_0`$ makes at most $`Q_{\mathrm{run}} + 2Q_c^+`$ calls. A resharing or batch passes only on a stored share, whose key is valid and was shown (static Lemmas 2(d) and 6), so $`\mathcal{B}`$ keeps the order of the game of trials. A seed shows when $`i_0`$ sends its share, which opens the trial there. Before Bad, $`i_0`$ passes C6 only on true values, so it never clears a valid trial. Hence a win lies at a place $`j`$ within the cap of the committee.

*Adaptive and quantum.* Number the committees by their first pass. The hops on an unseeded matrix now give up before any read of its trapdoor. On the event $`A_{m,\varrho}`$ no such read comes: a redraw reads trapdoors only at corrupt parties of the target, and in all its trials this index is the host $`h`$. All else in adaptive Lemmas 6 to 8 and in quantum Lemma II counts runs, calls and writes. All trials have one survivor, a seed shows at a closing, so after the survivor has sent, and adaptive Lemma 8 bars its clearing of a valid trial.

*The other forms.* In quantum Corollary 3 the guess names the unseeded matrix or one of $`128Q_c^+`$ pairs of a closing and an index, and late naming takes $`Z`$ at the adaptive counts. Static Corollary 2 and Theorem 3 on the strong form read only the time of Release, and change only the approval that Open needs and the win of $`\mathcal{B}`$. The trials of a committee share one key set, the caller names it in KeyGen, and the changed steps read no key set (Table 3 there). $`\square`$

## 4. The count that a host keeps

Theorem 3 takes the cap as a premise, but neither [the specification](../specs/moulin-unaided.md#1-model) nor the code keeps a counter. A host enforces the cap through the first two of the rules that follow, and the third serves progress.

- **Record.** A party takes its cap from its application, stores it with the hash of the committee at its first pass of C1 there, and never raises it. Before it sends its share of $`\mathsf{sd}`$ in a trial, it stores a record of the trial durably, in one act with the test that its records stay within the cap. This act is atomic over all sessions of the place.
- **Strike.** It removes the record when its own run clears this trial. Nothing else removes a record while the keys of the place are on the disk.
- **Finish.** The coordinator completes the call also for a key that fails C10.

The cap of a committee is the largest cap of its honest parties, so none passes it. At $`T = N`$ no smaller value serves, since the adversary can corrupt all others. A first pass needs tags of all honest parties, so the caps are stored before it. Under static corruption they must not pass those of the act that names the sets $`C`$, which is a premise. These steps read messages and verdicts alone, so Theorem 3 holds with them, and no honest party passes the cap.<sup>proof</sup> No rule counts $`Q_c^+`$, $`Q_{\mathrm{fc}}`$ or $`Q_{\mathrm{val}}`$, which stay premises.

Strike removes a record in one case only: the party's own run has cleared the trial. If a party instead tested C10 on the first reply of the call, before its check, or removed a record on a time-out, on a restart or when the coordinator said so, the coordinator could return a false bit, or nothing, for each valid key it dislikes. No record would survive, and at a cap of 1 the coordinator would choose among up to $`Q_c^+`$ keys. An exact game has eight keys, one weak and two invalid, and seven trials. At 3 of 3 with caps of 1, when the rules are followed, the best adversary holds the weak key with probability 0.167, the same as the bound. If records of valid keys are removed too, as above, it is 0.607. Under the rules, with caps of 1, 1 and 3, it is 0.420, so the least cap does not bound it.<sup>[computed](../code/calc/moulin/restarts.py)</sup> In the code, a party refuses a key only after its check has passed, which makes that refusal a clearing. A refusal from the coordinator does not count as one, because it involves no C6 and no party relies on it.

In the absence of Finish the cap must still be 5 or 7. [In the code](../specs/moulin-unaided.md#10-checks), a key that fails C10 gets no last reply from the coordinator, and then no party clears. Under Finish too, an abort after the seed uses up one place of the cap permanently, no matter whether the coordinator, one party or one lost message caused it. Key generation at this committee stops when even one party is at its cap.

An abort after the seed must cost something. The adversary sees $`\rho`$ first and $`\mathbf{t}`$ after, and can keep dropping trials until it gets an instance it likes. With a fraction $`\varepsilon`$ of valid keys weak, the adversary would hold one with probability $`1 - (1 - \varepsilon)^{Q_{\mathrm{val}}}`$, so each doubling of $`Q_{\mathrm{val}}`$ would still cost up to a bit. A retry after a failed last echo is run with a new committee, and it counts toward $`Q_{\mathrm{fc}}`$ and $`Q_{\mathrm{val}}`$.

## 5. Refused words

| Loop | Stream | A word is refused with chance |
|-|-|-|
| zero-shares, encryptions, dealt coefficients | $`\mathsf{PRF}`$ under a secret key | 0.063 modulo $`P`$, $`2^{-10}`$ modulo $`q`$, under $`2^{-26}`$ modulo a prime of the engine |
| $`\mathsf{gm}`$, $`\mathsf{hw}`$, interval masks | $`G`$ under a key $`\mathsf{dk}`$ | as above; $`7/16`$ and $`1/4`$ |
| reference string, tosses 2 to 4, ExpandA, SampleInBall, the filter of Pick, the matrix of ML-KEM | $`G`$, $`\mathsf{Xof}`$ or $`H`$ on public inputs | |

Gauss, strings, keys, tags, toss 1 and the weights $`\mathsf{cw}`$ refuse nothing. The *pattern* of a draw lists the places and the bytes of its refused words. On a stream that all readers read under one modulus it also lists those among the words that are tested after the last kept one, if their number reads only public counts and patterns.

**Lemma 4.** Let each step also show the patterns of its draws. Then the static, adaptive and quantum theorems, those [under state reset](resets-moulin-unaided.md#2-the-theorem) and [their lift](resets-lift-moulin-unaided.md#2-the-theorems), and Theorem 3 hold with no change.<sup>proof</sup>

*Proof.* A party reads a stream of the last row on a total, seed, sum or key that the coordinator has, so the pattern follows from calls that are counted. For the first two rows, each word is kept or refused by its own bytes, and a later draw starts after the last word read. So on a uniform stream with no cap the kept values are uniform and independent of all patterns, and the caps are lifted where the proofs lift them. Treat a pattern as one more field of the message. The steps on channels, commitments and oracles take contents as arbitrary strings, and their reductions get each stream whole from their oracles.

Once a stream is uniform and hidden, let the game draw its pattern at the first read and its kept values where the proof draws or sets them. It extends the pattern at each longer read. This is exact, and a write at an exposure joins both, with uniform values at kept words that no draw took. Beside its key, the input of such a stream holds a label or name, numbers, a digest, $`\mathsf{sid}`$ or $`\mathsf{lw}`$, and no secret value. So the game knows when a peer or a clone reads the same cell, and it shows the same pattern. A stream under a key toward a corrupt party is a known value in each proof, and so is its pattern. $`\square`$

The code takes these refused words as public. [Its sampler for zero-shares](../code/moulin/core) modulo $`P`$ or $`q`$ tests whole blocks ahead, to the extent that the count and the patterns of four streams require, each stream using one draw and one modulus. [Its other loops](../code/moulin/mpc) over secrets read one word at a time, Gauss scans whole tables, and the own checks open one bit. Lemma 4 does not extend to the four cases that follow.

- *A test whose time reads a kept word,* such as a comparison that stops at the first byte that differs, or a scan for Gauss that stops early. It shows bits of a secret.
- *A test on words ahead of the draw,* on a stream that changes its modulus: an encryption, the pad of the key step and $`\mathsf{gm}`$.
- *The own checks* E2 to E5, which read secrets beside the stream. The engine's proof lets one bit show for each, and it says nothing on the place or value that failed.
- *Refused attempts.* A refused candidate for the mask shows as one opened bit, and a rejected response must not show at all.
