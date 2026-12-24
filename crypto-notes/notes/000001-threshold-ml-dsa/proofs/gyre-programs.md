# Gyre's engine for good programs, and secret tests on it

The proof that majority Gyre's engine realizes the box covered the two circuits of its part A, and we extend it here to any *good* program. A good program acts on held values exclusively through public linear maps, branches solely on public and opened values, and performs all its multiplications before it reads key or message. The values it prepares are, given what it opens, a fixed function of public data and a uniform draw. The proof for part A uses no property of its circuits beyond these. When a program is good, Theorem A reduces security on the engine to that program's *middle game*, where a stock key runs the program's Finish. Next we show that the textbook circuit, in which the standard's rejection tests are applied to secret values, is good. On the engine it makes exactly one core assumption (Theorem B): the stock ML-DSA signer, for a typical matrix, with FIPS 204's hash untouched.

We reuse the model and forgery of [Gyre's Theorem 3](gyre.md#8-engine). Theorem A applies in the following cases:

- static corruption with classical queries, over ideal links and real ones;
- quantum queries by way of [Theorem 5](gyre-links.md#3-quantum-queries), with the 32 in $`\ell`$ replaced by $`\max(32, 22 + n_r)`$;
- adaptive corruption where the program meets G5.

In the case of ordinary forgery, Theorem B bounds each middle game by [the stock game](exact-tests.md#1-model) plus $`Q_s 2^{-299}`$ plus $`Q_s/2`$ times a sum in the matrix, the two terms of [Theorem 1 on secret tests](exact-tests.md#2-results). For a uniform matrix that sum has mean under $`2^{-395}`$, and for SHAKE128 the same bound on its mean is a premise. The proofs use [section 8 of Gyre's proof](gyre.md#8-engine) and [the proof for the ideal attempt](exact-tests.md) as their base.

## 1. Programs and the engine

A *program* $`\Pi`$ on [the box](../specs/gyre.md#a2-the-box) has two deterministic parts, Prepare and Finish. It is *good* if it meets G4, and G1 to G3 on each branch, for true and false openings alike. Both circuits of part A are good, A.9 with an empty third round where it stops early.<sup>[Lean](../lean/Gyre/Engine/Main.lean#L36 "Gyre.Engine.Main.gyreIsGood"), [Lean](../lean/Gyre/Band/Engine/IsGood.lean#L6 "Gyre.Band.Engine.bandIsGood")</sup>

- **G1.** It touches held values by public linear maps alone, and only public inputs and opened values steer a branch or an index.
- **G2.** Prepare reads $`\mathbf{A}`$ and a tape of fixed length, and no key or message. It takes at most $`n_r`$ rounds and $`n_c`$ opened values. It ends void or with *ready* values and a public part $`\mathit{pub}`$, and the openings fix both the verdict and $`\mathit{pub}`$.
- **G3.** Finish reads $`H`$, $`\mathbf{A}`$, $`\mathbf{t}`$, $`\mu`$, $`[\mathbf{s}_1]`$, $`\mathit{pub}`$ and the ready values, and has no gate. It runs $`J`$ *joint* rounds, $`1 \le J \le 251`$, and on some branches a nonempty *last* round, whose openings give a signature.
- **G4.** Given the true openings of a Prepare that is not void, the ready values are distributed as $`\mathsf{ready}(\mathbf{A}, \mathit{pub}, \delta)`$, for a fixed function and a uniform $`\delta`$ in a finite set $`\Delta`$.
- **G5** (for adaptive corruption). The distinct forms that Finish opens in a run have an order in which each reads a place of the tape, its *pivot*, that no earlier form reads.

**The middle game,** as Lean names it, draws $`\rho`$ and a stock key, and shows $`\rho`$ and $`\mathbf{t}`$. A query $`(\mathit{pub}, M')`$ starts Finish on $`\mathsf{ready}(\mathbf{A}, \mathit{pub}, \delta)`$ for a fresh $`\delta`$, with $`\mu`$ formed from the key and $`M'`$ as in FIPS 204, and here further queries show its rounds one by one. An attempt is *released* once its last round is asked for. A valid signature on a message that was never sent wins the ordinary game, and a valid pair that no released attempt gave wins the strong one.

**The engine on** $`\Pi`$ is part B with three changes.

- **M1.** The setting names $`\Pi`$, by a value of its own in the byte for the form of masks. Key generation is A.4.
- **M2.** B.3 runs Prepare for the $`B`$ attempts of a batch, and step 5 of B.2 stops a batch with $`Bn_c \gt 16^6`$.
- **M3.** In B.6 a set of attempts runs the $`J`$ joint rounds as robust openings, one vector a round, also an empty one, and round $`k \gt 3`$ has the kind of statement $`4 + k`$. A member forms $`\mu`$ itself, and finds the forms to open from the values that it has accepted. It sends the coordinator its shares of the last round for the first attempt of the set that reaches this round in its own run of Finish.

Model and forgery are those of [Theorem 3](gyre.md#8-engine), with its two premises on records. An attempt *opens* once an honest member has formed a share of its first round, and is *released* once an honest member has sent a share of its last round (under adaptive corruption, honest at that time). A *strong forgery* is a valid pair under a key that an honest party stored, which no released attempt gave. What an attempt gives is read as [for the circuits of part A](gyre-joins.md#2-strong-forgery-on-real-links), with the last round in place of $`\mathbf{m}`$. A member answers only the last message of a delivery (B.10), so it can form its share of this round and never send it. So the ideal game gains a move that passes the last round and shows nothing.

## 2. The engine realizes the box

**Theorem A.** Let $`\Pi`$ be good, and let $`\mathsf{mid}_g`$ be the chance that an explicit $`\mathcal{B}_g`$ wins the middle game, where it starts each attempt that opens under the key of key generation $`g`$. Items (a) to (d) hold for forgery with the ordinary game and for strong forgery with the strong one. Keys in further good settings add the sums of their own games, at the largest $`n_r`$.

- (a) On ideal links, for static corruption and classical queries, $`\Pr[\text{forgery}] \le \sum_{g \lt N_G} \mathsf{mid}_g + Q_G\varepsilon_0`$, with [the ε<sub>0</sub> of links](gyre-links.md#1-model-and-counts).<sup>proof; [Lean](../lean/Gyre/Engine/Main.lean#L15 "Gyre.Engine.Main.goodCircuit") for one committee and ordinary forgery</sup>
- (b) On real links [Theorem 4](gyre-links.md#2-classical-queries) holds with all its terms, and ends in the game of (a).<sup>proof</sup>
- (c) For quantum queries [Theorem 5 and the lift for ideal links after it](gyre-links.md#3-quantum-queries) hold with $`\mathsf{mid}_g`$ for the online game and $`\max(32, 22 + n_r)`$ for the 32 in $`\ell`$.<sup>proof</sup>
- (d) If each setting in use meets G5, the theorems on adaptive corruption, [classical](adaptive-gyre.md#2-gyre-with-a-coordinator) and [quantum](adaptive-quantum-gyre.md#2-the-theorem), hold with the same changes, in [their game](adaptive-gyre.md#1-the-game) and under their premises.<sup>proof</sup>
- (e) Fix $`g`$, and let $`\mathcal{E}`$ be an event on the view, the releases and the key of generation $`g`$, with an efficient test on real links. The key is read through the first $`f + 1`$ honest members that lock, and as none if no such generation names $`\Pi`$. Each bound above holds with $`\Pr[\mathcal{E}]`$ for the forgery and the chance of $`\mathcal{E}`$ in the run of $`\mathcal{B}_g`$ for the sum.<sup>proof</sup>

*Proof of (a).* Steps 1 to 3, 5 and 7 of Theorem 3 do not read the circuit, step 4 reads G1, and step 6 the cap of M2. No step before a use reads a key (G2), so the reduction runs these steps as they are, disclosures too.

Step 8 needs a bijection $`(\tau, \delta) \mapsto (\tau', \delta')`$ on pairs of a tape and a draw, where $`\tau'`$ has the openings of $`\tau`$ and the ready values $`\mathsf{ready}(\mathbf{A}, \mathit{pub}, \delta)`$. Fix the openings, with their set $`F`$ of tapes, and a value $`x`$. By G4 the pairs in $`F \times \Delta`$ whose draw gives $`x`$ are as many as those whose tape gives $`x`$. So the bijection exists, and no reduction computes it.

In step 9 the guess of $`g`$, the planting of $`\rho`$ and $`\mathbf{t}`$ ([Theorem 2](gyre.md#7-circuit) (i)) and resharing stand unchanged. The rounds after an echo go by induction. Two sets of $`T`$ echoes share an honest member, so each place has one message and one $`V`$. Honest members on one $`V`$ hold the same $`\mathbf{A}`$, $`\mathbf{t}`$, $`\mu`$ and opened values, so they form points of the same forms at degree $`f`$ (G1, G3, M3). A member goes on only with $`2f + 1`$ tags on its own $`V`$ and on one family of polynomials, $`f + 1`$ of them honest, so it absorbs true values. Hence all honest shares of a use lie on one chain, each attempt meets one $`\mu`$, and its rounds come in order on the branch of true values. $`\mathcal{B}_g`$ asks for a joint round when its first honest share is formed, and for the last round when the first one is sent. It interpolates each honest share from the answer and the points at $`C'`$. So it sends only messages with $`T - \lvert C \rvert`$ honest echoes, and releases agree in both games.

*Proof of (b) to (e).* No game of Theorem 4 reads the circuit. Its simulator takes each share from an ideal move, and passes an unsent last round by the new move, which is exact since no tag, test or $`V`$ reads that share. Theorem 5 reads steps 3 to 9 and the count of entries in the chain below $`V`$ before a lock, which gains one for each round past ten. Each simulator and each $`\mathcal{B}_g`$ reads from the numbers and lengths of a delivery's messages (B.10) whether a share is sent.

Steps 4 and 5 of the adaptive proof read G1 to G3. The induction above stands with members that are never corrupted, of which two sets of $`T`$ echoes share one and $`2f + 1`$ tags hold $`f + 1`$. So the use is a masked program with linear openings on agreed values, for which [Theorem 4 on masked programs](adaptive-tools-active.md#42-the-theorem) keeps the invariant of [Lemma L3](adaptive-tools.md#4-linear-shares-do-not-bind). The third row of [Table 1 of the adaptive proof](adaptive-gyre.md#2-gyre-with-a-coordinator) draws the points of a corrupted member among the solutions of its openings, which G5 solves pivot by pivot for each share of $`\mathbf{s}_1`$. The convention that a computed answer counts as sent is dropped for the last round, which opens at its first honest send, and then whole. Before that its forms that no joint round opened stay out of the third row, and a formed share follows from the points drawn. From then on each member's point of it, sent or not, is an equation. Step 6 ends in the middle game by G4, and a corruption needs no query. The quantum theorem reads these steps and the count of entries in [its Lemma 2](adaptive-quantum-gyre.md#4-the-proof), which grows alike, and no honest call of the hash reads a share of the last round.

For (e), each step is a stop, which we count as $`\mathcal{E}`$, a change that keeps view, releases and key, or a step of hiding or of ML-KEM, which holds for each event that its solver can test. The solvers hold all honest points, so they test $`\mathcal{E}`$, and a fixed $`g`$ needs no guess. $`\square`$

## 3. The textbook circuit is good

$`\Pi_T`$ is Algorithms 2 to 5 of [the circuit](../specs/exact-circuit.md#3-the-circuit-over-an-arithmetic-black-box), in its names, with $`[\mathbf{s}_2] = \mathbf{t} - \mathbf{A}[\mathbf{s}_1]`$. Algorithm 4 takes $`23 \cdot 4{,}376 + 20 \cdot 1{,}280 = 126{,}248`$ bits, $`29 \cdot 4{,}376 + 20 \cdot 1{,}536 = 157{,}624`$ products and $`199 + 1{,}536 = 1{,}735`$ openings in 13 rounds, and Algorithm 5 takes $`54 \cdot 1{,}536 + 36 \cdot 1{,}280 = 129{,}024`$ products.<sup>[computed](../code/calc/bounds/exact.py)</sup>

Bits come from 126,251 squares by [A.3](../specs/gyre.md#a3-bits-trits-and-slots), and each product ahead takes a fresh mask. An attempt is void if too few bits or masks stand, or if an opened pack of flags is no string of bits. Prepare also makes 129,024 *triples* $`([\phi], [\phi'], [\phi\phi'])`$ on fresh values, one for each product $`[x][x']`$ of Algorithm 5. That product opens $`d = x - \phi`$ and $`d' = x' - \phi'`$, and is $`dd' + d[\phi'] + d'[\phi] + [\phi\phi']`$ ([Beaver's trick](../references.md#beaver)). So $`n_r = 13`$ and $`J = 7`$: the digits $`E`$, the values $`o`$, four levels of comparisons, and the marks. The last round opens $`\mathbf{z}`$. The tape has $`126{,}251 + 157{,}624 + 3 \cdot 129{,}024 = 670{,}947`$ values, and $`n_c = 126{,}251 + 157{,}624 + 1{,}735 + 129{,}024 = 414{,}634`$, so $`B \le 40`$.

**Lemma 1.** $`\Pi_T`$ meets G1 to G5. A forger in its middle game gives one that meets [ideal attempts](exact-tests.md#1-model) *in steps* ($`\mathbf{w}_1`$ at the message, then the marks, then $`\mathbf{z}`$), with the same messages, releases and forgery.<sup>proof</sup>

*Proof.* G1 to G3 hold by construction, since each comparison runs its full tree. For G4 let $`\mathit{pub} = \mathbf{D}`$, and let $`\delta`$ hold $`\mathbf{y}`$, the 2,816 masks $`R \in [0, q)`$ of Algorithm 5 and all pairs $`(\phi, \phi')`$. An opened square leaves its bit uniform, a gate fixes only its own mask, a flag leaves a kept mask uniform on $`[0, q)`$, and each $`D = s - R`$ fixes only its own $`R`$. So $`\delta`$ is uniform given the openings. Held products are true, and $`E \in [0, 15]`$ has $`D + E \equiv s \equiv \mathsf{HighBits}(w) \pmod{16}`$, so the ready values are a function of $`\mathbf{A}`$, $`\mathbf{D}`$ and $`\delta`$.

In Finish, $`\mathbf{E}`$ and $`\mathbf{w}_1`$ fix each other given $`\mathbf{D}`$. Each $`o`$, $`d`$ and $`d'`$ is uniform under a mask of its own, given $`\mathbf{y}`$, the key and all earlier openings, so the reduction draws them itself. The marks are those of the ideal attempt. For $`u = \kappa + e`$ lies in $`[-196, 2\gamma_2 + 196]`$, and $`r_0 = \gamma_2 - u`$ passes exactly if $`197 \le u \le 2\gamma_2 - 197`$ ([Lemma 4](exact-tests.md#3-one-coefficient)). Then $`v = 16u`$ is an integer in $`[a, b)`$, and else it lies in $`[-3137, 3136]`$ modulo $`q`$. A passing $`r_0 + e'`$ leaves its cell exactly if $`u \lt e'`$ or $`u \ge 2\gamma_2 + e' + [w_1 = 0]`$, the two ranges of line 6. The range for $`z`$ is that of FIPS 204.

For G5 take $`\mathbf{z}`$ first and then the rounds in order. The pivots are the value behind the lowest bit of $`U`$, the mask of the last product of Algorithm 4 in a pack's first digit, the value behind the lowest bit of $`R`$, then $`\phi`$ and $`\phi'`$, and for a pack of marks the mask of $`[\phi\phi']`$ at the root of a comparison of its first mark. $`\square`$

**Lemma 2 (stops).** A forger that meets at most $`Q_s`$ ideal attempts in steps gives one in the game with attempts, with the same ordinary chance. The strong chance, on released signatures, is smaller by at most $`Q_s 2^{-17920}`$.<sup>proof</sup>

*Proof.* The reduction takes the whole answer at the message and shows it in steps. It loses a strong win only if the forgery is the signature of an accepted attempt that was not released. Fix $`H`$, the key and all coins but the nonce of this attempt. Short of a release, the run reads the nonce only through the view, which is one of at most $`2^{6144 + 1536}`$ pairs $`(\mathbf{w}_1, \mathbf{h})`$. Each fixes $`c`$ and the forger's $`\mathbf{z}`$, and so one nonce among $`2^{25600}`$. $`\square`$

**Lemma 3 (quantum forgers).** [Theorem 1 on secret tests](exact-tests.md#2-results) and Lemma 2 hold for a forger with any access to $`H`$ and $`\mathsf{ExpandA}`$ that gives its messages classically, with the stock game read for such forgers.<sup>proof</sup>

*Proof.* For fixed functions the forger is a randomized strategy on classical messages. [The hybrid](exact-tests.md#7-from-one-message-to-the-game) changes one classical answer at a time within a statistical distance, and $`\mathcal{R}`$ runs the forger once and reads none of its calls. The bound holds for each pair of functions, so also in the mean over a random oracle, which $`\mathcal{R}`$ passes on. $`\square`$

## 4. Secret tests on the engine

**Theorem B.** Run the engine on $`\Pi_T`$, and let at most $`Q_s`$ attempts open under a key.<sup>proof</sup>

- (a) *Forgery.* For all $`H`$, $`\mathsf{ExpandA}`$ and $`L \ge 1`$, Theorem A holds with $`\mathsf{mid}_g \le \mathsf{Adv}^{\mathsf{euf}}(\mathcal{R}_g) + \mathbb{E}_\rho \min(1, Q_s\varepsilon(\mathbf{A})/2) + Q_s 2^{-299}`$, for [the stock game](exact-tests.md#1-model) with at most $`Q_s`$ requests. Strong forgery has $`\mathsf{Adv}^{\mathsf{suf}}`$ and adds $`Q_s 2^{-17920}`$. In $`\ell`$ the 32 becomes 35. [The mean of ε](exact-tests.md#2-results) is under $`2^{-395}`$ for a uniform matrix, and a premise for SHAKE128.
- (b) *Robustness.* Let the coordinator follow B.7, of which this part reads the rules that [the proof on progress](gyre-progress.md#1-model) calls R1, R2 and R6, with a decoder D as there. Let $`T`$ honest members have locked, take deliveries from it alone and answer in time, and let premise A there, on approvals, hold for them. Outside the stops that Theorem A pays, each echo and joint round closes at all of them, whatever the others send, and the coordinator decodes the $`\mathbf{z}`$ of an accepted attempt. The signature verifies wherever $`\mathsf{SampleInBall}`$ ends.
- (c) *Distribution.* Fix a message, and in the middle game the key and all that was shown before. A strategy that always spends up to $`r`$ attempts on it in order and releases the first accepted one gets the answer of the stock signer with $`L = r`$. For any strategy that gives it at most $`r \le Q_s`$ attempts, a released signature lies in a given set with at most $`r`$ times the chance that one stock pass signs inside it, which bounds no distribution given release. On the engine both hold jointly with the key of generation $`g`$ and the view before the message's first echo under it, up to the terms of Theorem A (e) for an event and for its complement. The first needs the premises of (b) in the batch up to this echo and on each branch after it, for members that are never corrupted, and $`r`$ counts the attempts left in the batch that are not void.

*Proof.* (a) joins Theorem A, Lemmas 1 to 3 and Theorem 1 on secret tests. For (b), the $`T \ge 2f + 1`$ members hold one $`V`$, their tags pass at each other, and their vectors lie on the true polynomials. Any $`2f + 1`$ agreeing vectors hold $`f + 1`$ honest ones, so the coordinator decodes the true polynomials, in the last round too, and relays only vectors on them, and each of these members counts $`T`$ tags. Validity and (c) in the middle game are Lemma 1 and [Lemma 5 on secret tests](exact-tests.md#3-one-coefficient), with a union over $`r`$ attempts. The lock, the one $`V`$ of these members and $`r`$ are fixed before the echo, and the engine then spends attempts in the order of B.6. So $`\mathcal{B}_g`$ is the first strategy up to a stop or a give-up in the step on ML-KEM, after which it finishes alone. Item (e) applies to an event on the engine's answer, and to the complement of that event on $`r`$ fresh stock passes. $`\square`$

## 5. Which rule meets which duty

The table lists the duties that [the circuit](../specs/exact-circuit.md#3-the-circuit-over-an-arithmetic-black-box) and [its proof](exact-tests.md#9-toward-an-engine) impose on an engine. It pairs each duty with the rule of the engine that discharges it and with the place in the proof that uses it. Steps refer to Theorem 3, and † marks a duty that the engine discharges by other means.

| Duty | Rule | Proof |
|-|-|-|
| one message before $`\mathbf{w}_1`$ | the echo of $`T`$ members on $`M'`$ | step 9 |
| one view before each later opening or product † | $`2f + 1`$ tags on $`V`$ and one polynomial fix true values, in place of $`T`$ echoes; no product follows | step 9 |
| one view ahead of the message; products under pads | pads read $`V`$ and a group of $`2f + 1`$; at most $`T + f`$ members; the echo of B.4 | steps 4, 5 |
| dealt points tested before a part leaves | B.2, step 4 | step 2 |
| stock distributions of key and nonce; nobody chooses $`\rho`$ | extraction; A.4, opened after the lock | step 3, Theorem 2 (i), G4, the factor $`N_G`$ |
| other openings independent of nonce and key, given the view; each mask once; restarts read no secret | disjoint tapes (B.2); a void reads openings alone | Lemma 1 |
| one $`\mathbf{A}`$, $`\mathbf{t}`$ and sharing; $`\mu`$ formed | $`\mathit{sid}`$ holds the task, $`V`$ holds $`\mathbf{A}`$ and $`\mathbf{t}`$, and both match the store; M3 | steps 5, 9 |
| approvals name message and sharing † | a caller's word names record and name, and the echo names both; a signed approval names record, key and $`M'`$ | step 9 |
| one sharing a name, from its true source † | one share for each pair of name and record, from the own run or own decoding (B.1) | the premises on records |
| values made ahead checked in an extension field | B.4; only a locked member echoes a use | step 6 |
| a failed check voids all; disclosure on $`T`$ votes, never beside a use | B.4, B.5 | steps 7, 8 |
| an attempt is spent once, also after a restart | one process and a fresh hello for a batch; one echo a place | step 9, [Game 1](gyre-links.md#2-classical-queries) |
| a failed check after the message ends the attempt † | there is none: false shares are dropped | Theorem B (b) |
| $`\mathbf{z}`$ on the own verdict; nothing shown later | M3; a locked member never votes | steps 7, 9 |
| values erased with the attempt † | not needed: a later read is a corruption, and shows one point | Theorem A (d) |

## 6. Limits

Since the box has no inner products, programs that use them are not covered. A process that is faulty or has been cloned is treated as corrupt ([B.8](../specs/gyre.md#b8-faults-outside-the-model)). The counts in section 3 for Algorithms 4 and 5 are computed by [a script](../code/calc/bounds/exact.py), which executes Algorithms 2 to 5 in the clear. No code runs $`\Pi_T`$ on shares.

**Lean.** Both circuits of part A are proved good in Lean ([Gyre.Engine.Main.gyreIsGood](../lean/Gyre/Engine/Main.lean#L36 "Gyre.Engine.Main.gyreIsGood"), [Band](../lean/Gyre/Band/Engine/IsGood.lean#L6 "Gyre.Band.Engine.bandIsGood")). Lean also verifies Theorem A (a), for one committee and ordinary forgery ([Gyre.Engine.Main.goodCircuit](../lean/Gyre/Engine/Main.lean#L15 "Gyre.Engine.Main.goodCircuit")). The remaining items of Theorem A, and the results of sections 3 and 4, are proved on paper.

**Credit.** The triples used in section 3 are [Beaver's trick](../references.md#beaver). We take the circuit and its secret tests from [its specification](../specs/exact-circuit.md#3-the-circuit-over-an-arithmetic-black-box) and [its proof](exact-tests.md). The engine is [Gyre's](gyre.md), as are the theorems extended here.
