# Glaze on a lasting engine key: the specified steps against quantum queries

For the steps of [the specification](../specs/glaze-lasting.md), left exactly as they are, this file bounds forgery against queries in superposition. The argument uses results from [the quantum proof for this key](glaze-lasting-quantum.md), [its join to generated keys](glaze-lasting-quantum-keys.md), [the file on three tables](quantum-three-tables.md) and sections 1 to 5 of [the quantum lift](quantum-lift.md).

The quantum proof for this key works with complete hash inputs and a tossed session name. The specification deviates from that proof at two points, and we bound the cost of each deviation.

The first concerns hashing: where the quantum proof hashes complete inputs, the specification hashes digests of them. By Theorem 1, this adds under 1.2 bits to each of three small terms of the bound for $`n \le 2^{120}`$, and under a tenth at the counts of Table 4 of [the join to generated keys](glaze-lasting-quantum-keys.md). The reason the cost is small is that an honest verifier computes each chain of digests itself.

The second concerns session names. The specification forms each name from nonces, and the name is therefore the adversary's choice, made after it has seen the honest nonce. According to Theorem 2, the terms in queries all have the sums of a tossed name, for up to $`2^{64}`$ runs and $`2^{64}`$ further classical calls for vectors. The reduction answers every vector of a session with a sum of three entries of hidden tables, so that a sample at any name is a sum of three samples of its challenge. For one of the solvers this has two consequences:

- its instance becomes module-LWE whose errors have width 1.7 or 2, down from 3.2, putting it on rung 3 (MLWE at other distributions or sizes);
- it loads $`3M`$ samples, with $`M`$ at least three times the count of queries, into memory readable in superposition.

Corollary 3 of [the join to generated keys](glaze-lasting-quantum-keys.md#5-corollaries), GK for short, fixes the model: static corruption, queries in superposition and generated keys. Lemmas 3 and 4 (b) also serve [Glaze with commitments by one sample](glaze-lasting-samples-quantum.md).

The narrower errors are where the cost arises. Margins take the level of ML-DSA-65 as reference, at the circuit depths $`2^{40}`$ and $`2^{64}`$. In [the method of the margins](../security/margins.md#the-method), the work counted is the worst from one call on. Measured this way, the specified steps miss the level by 46 and 44 bits on one store, with a shift in core-SVP pricing the narrower errors. The worst case arises at a single call, where the bound is $`2^{-125}`$. Where the bound reaches 1, the margins coincide with those of a tossed name, about −27 and −32, and the narrow constants of the specification set them. On one store the margins stay at these values for all advantages above the online error. At $`2^{64}`$ runs the tables offer no claim under $`2^{-73.5}`$ on one store, nor under $`2^{-63.5}`$ at $`2^{10}`$ stores, a value above the online error of the plain proof.

The method credits a tossed name with 19 and 12 bits, and the wide constants hold the level over all work only if the name is tossed. If names come from nonces and key generation runs once, the wide constants hold the level on one store of ML-DSA-87's verifier for advantages above about $`2^{-68}`$, and drop below it at $`2^{10}`$ stores. That verifier is a distinct goal: it runs on the narrower key, which has ML-DSA-87's format and which estimates place at ML-DSA-65's level. For advantages above $`2^{-60}`$ and at the depth $`2^{64}`$, both kinds of names miss the level on one store of ML-DSA-65's verifier by under a bit.

Every margin appears in Table 2 and in the readings that follow it, and the limits appear in section 6.

## 1. Setting

SP is the specification, LP and LS the files on [sessions](glaze-lasting-pool.md) and [the set-up](glaze-lasting-pool-setup.md), LQ the quantum proof, GK its join to generated keys, TQ [the quantum proof for the tossed form](glaze-tossed-quantum.md), JQ [that for the joined form](glaze-joined-quantum.md) and TT [the file on three tables](quantum-three-tables.md). Lemmas T are those of LS and rules W those of LQ. Lemmas F and Q, the lemmas of [the engine](moulin-unaided-engine.md#3-tools) and the tests C2 to C5 and K9 are those that LP names. Steps 1 to 11 and the words stop, level, symbol, class, placed and fresh values are those of [the proof in GK](glaze-lasting-quantum-keys.md#4-proof-of-theorem-2). Model, keys, counts, duties and terms are those of [its Corollary 3](glaze-lasting-quantum-keys.md#5-corollaries): static corruption, one description, $`Q`$ queries in $`D`$ layers, $`s = Q + n`$, $`\delta_0 = 2^{-512}`$, and $`Q_0`$ for the modulus of LP. A list *completes* at the last opening of a secret of Toss by $`H`$ on one digest after List. A *target run* is a run of a pool on a store, under the counted key, at the least member of its set in $`H^\ast`$. The *fields* of a task are its bytes and the values that the name in it hashes, the name of the store among them.

This corollary speaks of [the named form](glaze-lasting-quantum-keys.md#1-two-forms), which adds four rules to the steps of SP. Table 1 lists what SP does in their place. Its key generation is the bare form.

| Rule | SP | Here | Price |
|-|-|-|-|
| N1, a tossed name | sid hashes task and nonces | Lemmas 5 and 6 | $`2x_{\rm tab}`$, a factor, and $`3M`$ samples with narrower errors |
| N2, both hashes of Check under the plain proof | they read cx, which hashes $`V_2`$, group and claims | Lemma 4 (a) | a chain for a search |
| N2, weights of a lane | they read $`V_1`$ | Lemma 4 (b) | a chain for a search |
| N3, weights of tosses A and B | they hash the digest after the echo, with the openings in it | Lemma 3 | none |
| N4, a version | versions 2 and 3, and the form (1, 32, 11) | read as bytes under did and in the task | none |

**Table 1.** The rules that SP lacks.

## 2. The theorems

Let $`n_{\rm g}`$ bound on each branch the inputs under the label vector that classical calls of anyone read. A run reads 64 at most, so $`n_{\rm g} \le 64Q_{\rm run} + q_{\rm g}`$, where $`q_{\rm g}`$ counts those that only the adversary reads. For witnesses of $`w`$ entries and a whole number $`M`$ put $`s_{\rm g} = \max(2^{20}, Q + n_{\rm g})`$ and

```math
\begin{aligned}
\mathrm{ch}_w(\epsilon) &= \Big(A_w + \sqrt{n\epsilon + 2A_w\sqrt{n\epsilon}}\Big)^2, \qquad A_w = 2\big(\sqrt\epsilon + \sqrt{(2w + 2)s\delta_0}\big)\sqrt{DQ} + n\sqrt{3s\delta_0}, \\
x_{\rm tab} &= \sqrt{s_{\rm g}/M^3}\,\big(6.2\sqrt{DQ} + 3.5\,n_{\rm g}\big) .
\end{aligned}
```

The proof of Lemma 1 of TT reads its $`s`$ as a bound on filled cells and ends on the true count, so it serves $`s_{\rm g}`$. $`\mathsf{MLWE}^\ast_{\rm last}`$ has the ring, rank, modulus and secret of $`\mathsf{MLWE}_{\rm last}`$, and $`3M`$ samples (rung 3). It lists a vector $`\mathsf{a}'`$ by the values of $`PL\mathsf{a}'`$ at the roots, which is a fixed bijection, and its advantage is read for this form. In *form (a)* its errors come from $`D_2`$, $`\varepsilon_M = 3 \cdot 2^{11}Q_{\rm run}^2/M`$ and $`\eta_M = e^{Q_{\rm run}2^{-54}}/(1 - \varepsilon_M)`$. In *form (b)* they are normals of deviation 1.7 on [the grid of TT](quantum-three-tables.md#2-the-hop), $`\varepsilon_M = 9 \cdot 2^{17}Q_{\rm run}^3/M^2`$ and $`\eta_M = 1/(1 - \varepsilon_M)`$.

**Theorem 1 (a tossed name alone).** Let the steps of SP take N1 and N4, and neither N2 nor N3. Then Corollary 3 of GK holds, with $`\mathrm{ch}_5`$ for $`\mathrm{sr}`$ in both terms under $`\varphi_{\rm q}`$ in $`\varepsilon_{\rm dig}`$ and the factor $`1 + 2^{-140}`$ on $`\mathrm{col}(\delta)`$ under the plain proof, and with $`\mathrm{ch}_{17}`$ for $`\mathrm{sr}`$ on the weights of a coin under both proofs. No solver holds a further database. With the same changes [Theorem 2 of GK](glaze-lasting-quantum-keys.md#3-the-theorem) holds for the wide form without N2, N3 and the clause on W4 (i) in rule T3 of TQ, so that these hashes read as in SP.<sup>proof, given GK and TQ</sup>

**Theorem 2 (the steps as specified).** Let the steps be those of SP, and take either form with $`M \ge 3s_{\rm g}`$ and $`\varepsilon_M \lt 1`$. The bound of Theorem 1 holds with

```math
Y_2 = \eta'\eta_M\Big(\sqrt{n_{\rm st}\mathsf{MLWE}^\ast_{\rm last} + Q_{\rm run}2^{-300} + 2^{-218} + \big(\sqrt{Y_3} + x_{\rm ext}\big)^2} + 2x_{\rm tab}\Big)^2 .
```

So does the bound for the wide form of Theorem 1 with nonces in place of N1 and of W3 in rule T3. The solver for $`\mathsf{MLWE}^\ast_{\rm last}`$ holds its $`3M`$ vectors in memory that is read in superposition, answers a query under vector by three look-ups and two calls of private functions, and holds the database of a bare opening as in GK. One triple of tables serves all names of stores, but each hop fills it with samples on its own key, so the factor $`n_{\rm st}`$ stays. All other solvers are those of Theorem 1, with no list of vectors. Corollaries 4 and 5 of GK, on adaptive corruption, pools on session keys and dealt keys, hold with the changes of Theorem 1 and this $`Y_2`$.<sup>proof, given GK, TQ and TT</sup>

*Terms in queries.* In Theorem 1 a chain raises each of its three terms by under 1.2 bits for $`n \le 2^{120}`$, and by under a tenth at the counts of Table 4 of GK, where each lies over 15 bits under its sum. In Theorem 2 take form (b), $`2^{64}`$ runs and $`q_{\rm g} = 2^{64}`$. Then $`4x_{\rm tab}^2`$ is $`2^{-94.2}`$ and $`2^{-72.7}`$ at $`Q = 2^{96}`$, $`M = 2^{112}`$ and $`D = 2^{32}`$, $`2^{64}`$, and $`2^{-94.7}`$ and $`2^{-62.7}`$ at $`Q = 2^{128}`$ and $`M = 2^{130}`$. The sums of row 142 in [Table 4 of GK](glaze-lasting-quantum-keys.md#6-figures) stand, at narrow and at wide constants and under both proofs, and so do its void points at $`M = 16(Q + n_{\rm g})`$. For $`\varepsilon_M \le 0.04`$ at $`2^{36}`$, $`2^{46}`$, $`2^{55}`$ and $`2^{64}`$ runs, $`\log_2M`$ is 67, 82, 95 and 109 in form (b), and 90, 110 and 128 at the first three in form (a). The factor on noise in form (a) is under 0.01 bit at $`2^{46}`$ runs and 2.9 bits at $`2^{55}`$, and it voids the bound at $`2^{64}`$.<sup>[computed](../code/calc/variants/glaze_lasting_quantum_steps.py)</sup>

| form; runs | plateau: one store; $`2^{10}`$ | new terms over the line of a stock key below $`Q`$, one store | margins over all work, one store | the same, $`2^{10}`$ stores |
|-|-|-|-|-|
| (a); $`2^{36}`$ | −95.1; −85.1 | $`2^{91}`$, $`2^{99.5}`$ | −45.4, −43.4 | −53.1, −51.1 |
| (a); $`2^{46}`$ | −75.1; −65.1 | $`2^{96}`$, $`2^{99.5}`$ | −49.4, −47.5 | −59.6, −57.7 |
| (b); $`2^{36}`$ | −101.1; −93.6 | $`2^{92.5}`$, $`2^{100.5}`$ | −45.9, −44.0 | −53.6, −51.7 |
| (b); $`2^{46}`$ | −93.6; −86.1 | $`2^{92.5}`$, $`2^{100.5}`$ | the same | the same |
| (b); $`2^{55}`$ | −86.5; −77.0 | $`2^{93}`$, $`2^{100.5}`$ | the same | the same |
| (b); $`2^{64}`$ | −73.5; −63.5 | $`2^{98}`$, $`2^{100.5}`$ | the same | the same |

| constants, proof; row; stores | online error | where the bound reaches 1 | above the online error | above $`2^{-60}`$ | tossed name |
|-|-|-|-|-|-|
| narrow, plain; 142; 1 | −65.4 | −26.8, −32.3 | −26.8, −32.3 | −26.8, −32.3 | −26.8, −32.3 |
| the same; $`2^{10}`$ | −64.1 | −26.9, −32.6 | −43.2, −41.3 | −26.9, −32.9 | −26.9, −32.6 |
| narrow, tossed; 142; 1 | −64.1 | −27.3, −30.1 | −27.3, −30.1 | −27.3, −30.1 | −27.3, −30.1 |
| the same; $`2^{10}`$ | −62.9 | −27.4, −30.4 | −27.4, −32.3 | −27.4, −30.7 | −27.4, −30.5 |
| narrow, plain; 211; 1 | −66.7 | −26.1, −32.3 | −26.1, −32.4 | −26.1, −32.3 | −26.1, −32.3 |
| wide, plain; 142; 1 | −65.4 | +8.6, +4.6 | +8.6, +2.6 | +8.6, +4.2 | +12.9, +4.6 |
| the same; $`2^{10}`$ | −64.1 | −1.6, +0.3 | −43.2, −41.3 | −1.6, −6.2 | +2.7, +3.5 |
| wide, tossed; 142; 1 | −64.1 | +8.6, +4.9 | +8.6, +3.4 | +8.6, +4.4 | +12.9, +4.9 |
| wide, plain; 211; 1 | −66.7 | +1.1, −0.2 | +0.9, −1.0 | +1.0, −0.4 | +1.0, −0.3 |
| the same; $`2^{10}`$ | −65.3 | −1.8, −1.1 | −43.2, −41.2 | −1.8, −6.3 | +0.5, −0.5 |

**Table 2.** The load charged, at the best $`M`$ for each work, one gate for each loaded bit ($`2^{21.7}M`$ in form (a), $`2^{21.9}M`$ in (b)), a list of one row, one run of key generation, $`q_{\rm g} = 0`$ and free databases. The price is [that of the instance](../security/margins.md#instances) with a quantum sieve, 204.8 bits, less the shift in quantum core-SVP, 1.1 in form (a) and 1.6 in (b). Pairs are for the depths $`2^{40}`$, $`2^{64}`$, and margins are rounded to the nearest tenth. *First part,* on row 142: $`\log_2`$ of the new terms with one query and starts that cost nothing, where they cross the line, and the margins by [the method of the margins](../security/margins.md#the-method), which charges a call for each start. They are the same at narrow and at wide constants. *Second part,* in form (b) at $`2^{64}`$ runs: the method's figure for terms under a root, two readings that leave out small advantages, and the margins of a tossed name over all work.<sup>[estimated](../code/calc/variants/glaze_lasting_quantum_steps.py)</sup>

*The second reading.* A term under a root is worst for small work, where the bound is far under its online error. So the fourth column leaves out the work at which the bound lies under this error, and the fifth takes one mark over all plateaus and online errors of the table. Neither cut is part of the method. The narrow constants hardly read the cut: on one store, in form (b), they keep −26.8, −32.3 above the online error from $`2^{36}`$ to $`2^{64}`$ runs. Wide constants do read it. On row 142 and one store they have +8.6, +4.6 above $`2^{-50}`$, +8.5, +0.8 above $`2^{-68}`$ and +7.9, −1.0 above $`2^{-70}`$. Fewer runs lower the online error, and above it they have +4.7, −5.3 at $`2^{55}`$ runs, −4.2, −14.2 at $`2^{46}`$ and −10.1, −20.2 at $`2^{36}`$. A cut under the plateau gives −43, −41 or less, as at $`2^{10}`$ stores under the plain proof and in form (a) at $`2^{46}`$ runs. Above $`2^{-60}`$ form (a) gives +9.3, +4.3 up to $`2^{46}`$ runs. The new terms cross the line of a stock key under $`2^{-68}`$ on one store. At $`2^{10}`$ stores they lie over it at all work for the depth $`2^{40}`$, and cross it at $`2^{-52.4}`$ for $`2^{64}`$.<sup>[estimated](../code/calc/variants/glaze_lasting_quantum_steps.py)</sup>

*Factors.* A factor on the whole bound, $`R`$ or the guess of Corollary 4, raises plateau and online error by its bits. It lowers the margins over all work by as much, and those where the bound reaches 1 by as much at most. At a fixed cut it can cost more, and once the plateau passes the cut the margins drop to those under a plateau. On wide constants, row 142 and one store, $`R = 2^4`$, $`2^{10}`$ and $`2^{14}`$ give +4.6, −0.8, then −2.1, −11.0, then −47.0, −45.1 above $`2^{-60}`$. The guess at 17 of 25 gives −66.9, −65.0 over all work. Above $`2^{-39}`$, the mark raised by the 21 bits of the guess, it gives −37.4, −53.2 at the narrow constants and −12.3, −16.8 at wide ones, where a tossed name has −37.4, −53.3 and −8.1, −16.4 above $`2^{-60}`$. Databases as circuits give −61.5 and −59.5 on row 142, as in GK.<sup>[estimated](../code/calc/variants/glaze_lasting_quantum_steps.py)</sup>

## 3. Digests in place of inputs

**Lemma 3 (tosses A and B).** Change the steps so. *Step 1* logs the calls by which C5 tests an opening at a place of $`U^\ast`$, as in GK. *Step 2* hides the strings rnd of these two tosses under the label view too, where a field is tested on the strings of the member of its place alone. View is the part of SHA3-512 under its prefix, on inputs longer than those of ML-KEM.

*Step 5* gives each cell under the engine's label commit, not that of key generation, a second value $`\mathsf{v}`$ of 4,096 bits, which joins the part that is answered from name and digest. Let a digest *close* for a toss when the last member of $`H^\ast`$ sends its echo of this toss on it. Take the inputs under view that hold this digest and a list of $`N`$ openings with the symbols that these echoes of $`H^\ast`$ open at their places. From the closing on, answer them by a private entry at the digest and at the values $`\mathsf{v}`$ of the other fields. *Step 6* gives fresh values, at the closing, to all cells under toss-a or toss-b that hold the total. Then, up to a stop, each honest party that forms the weights of a toss reads one cell, which the state at the closing names and whose value is uniform and independent of this state. No term moves.<sup>proof</sup>

*Proof.* An input meets $`n`$ strings at most, and its label is its class, so the level on rnd keeps its price. The named inputs hold a symbol that is hidden until the closing. So the change of their answers is exact, unless two values $`\mathsf{v}`$ under one name agree, inside the $`2^{-900}`$ of $`e_1`$. Such an input reads 31 cells under commit at most, as $`\mathrm{rng}(31)`$ counts. A run sends one echo for a toss, so a session has one closing for it at most. All of $`H^\ast`$ then hold the digest, whose chain fixes the list of commitments. So the game reads the total, which is a one-to-one function of the last piece, and the entry $`\mathsf{dg}'`$ at the values $`\mathsf{v}`$ that the listed first parts fix. A cell names one total, so the write has the mass $`\delta_0`$, as under N3.

A party forms weights after C4 and C5. By C4 each member of $`H^\ast`$ has tagged the digest of this party with the opening that stands at its place, so the digest has closed. The common part of rounds 19 and 21 is the list of openings alone. By C5 and step 5 each other field has the value $`\mathsf{v}`$ of its listed first part. So the party forms $`\mathsf{dg}'`$ and the total that the game read. The entry lies in a table apart from the written cells. $`\square`$

The same tests on the last echo give one name to all honest stores of a set-up, since step 1 stops at two openings of one first part.

At each completion let step 6 give fresh values to all cells under content that hold the toss seed. A cell names one seed, so this joins the write under the seed at no further mass, and no write on cells of N2 is made. Let the fresh value of such a cell $`x`$ be the entry of a table at $`(x, \Sigma)`$, for a string $`\Sigma`$ that the game knows at the completion. A seed comes once, so this only renames fresh cells.

| Last point | Its chain | Entries | A value is rare if | Share |
|-|-|-|-|-|
| lanes, at cx | cx, $`V_2`$, $`V_1`$, content | 5 | the run in $`\Sigma`$ is good, a claim under cx is false on the slots, and all lanes meet K9 at $`h`$ for $`Y^J`$ and $`\zeta^J`$ of the group under cx | $`P^{-5}`$ |
| second, at cx, $`j`$, $`h`$, $`\omega_j`$ and 18 differences | the same | 5 | $`\omega_j`$ misses the claim on rows, and both combinations meet the sums $`\sigma^J`$ of the covers | $`Q_0^{-2}`$ |
| lane, at $`V_1`$, the five cells as one | $`V_1`$, content, and $`R_{\rm p} + 2`$ entries under view from dg down | 17 at most | the replies in these entries give coin $`k`$ an error $`e \ne 0`$, and each lane weighs it to $`\mathsf{ss} - \mathsf{ss}^\ast`$ | $`(2/(P - 1))^5`$ |

**Table 3.** Three chains. Here $`R_{\rm p} \le 12`$ counts the rounds of the program, and the entries hold the replies to rounds 6 to $`7 + R_{\rm p}`$.<sup>[computed](../code/calc/variants/glaze_lasting_quantum_steps.py)</sup>

**Lemma 4 (chains).** (a) Under the plain proof, in the side game of step 7b, a party $`h`$ records a rare value in the first two lines for a family $`J`$, and then passes column tests at which $`J`$ is the family of the known columns, with chance at most $`\varphi_{\rm q}(\mathrm{ch}_5(P^{-5}) + \mathrm{ch}_5(Q_0^{-2}))`$ in all. Off this event, the stop on binding of the side game, and the stop (S0), the guess of digits and the loss of Lemma 2 of LP, which $`c_0`$ holds, no honest party accepts a Check beside a false claim. (b) Under both proofs the abort at a release with a false coin costs $`\mathrm{ch}_{17}((2/(P - 1))^5)`$.<sup>proof</sup>

*Proof.* Each line is a game of [Hash chain](quantum-lift.md#55-hash-chains) with one part, which holds the last points. The oracle joins the tables of the labels in the line, with the points $`(x, \Sigma)`$ for all $`\Sigma`$ and the entries of Lemma 3 among its points. The head of a value is its label with its 64 bytes, and for a last point 64 further bytes that no query shows. A point under first-view names its content and dg, a point under content or an entry of Lemma 3 names nothing, and each other point names the one digest that its line follows. So a point names two heads at most.

A witness is a last point with a rare value and the entries of its chain. In a database with no two equal heads a named head has one entry at most, so a new last point has one chain at most. This chain fixes $`\Sigma`$ and all fields that the line reads, and it reads no message. A point under a symbol is read with its string, which is data drawn ahead, and a call of a pool meets an entry of Lemma 3 only at a digest of a set-up, where step 1 has stopped. If a field does not decode, no value is rare. No other step writes under these labels or measures them, and the host passes a query on by one call. Theorem 8 of the lift gives $`\mathrm{ch}_w`$.

(a) Let $`\Sigma`$ hold the fields of the task, $`\mathsf{sk}`$, $`\delta`$, the slots, the vectors $`\mathsf{a}_j`$ and, for each member of $`H`$, its phase, rest, masks and pads, the streams of all leaves toward it and the vectors of all long-term and fresh rows toward it. Each member opens its secret of Toss in round 2, after the reply to round 1 and with all differences in hand. So all of these stand at the completion, and none reads a digit. In the second line the table of lanes is data. The shares are those in the proof of [Lemma 3 (b) of LP](glaze-lasting-pool.md#4-lemmas-and-theorem), where under reading (a) the vector of a cover follows from the streams and the differences in the point. Now follow [Lemma 3 (b) of LQ](glaze-lasting-quantum.md#3-three-lemmas) with Hash chain for Search in each game $`\mathcal{G}^J`$, where $`\Sigma`$ names the store. A party that accepts has passed the echo that opens the secrets of Toss, so its list is complete. It has formed content on the drawn seed, $`V_1`$, $`V_2`$, cx and both hashes by its own calls, so these are recorded and form the chain. All of $`H`$ hold its digest after round 1, and their tags stand on its cx. So the cited proof makes each claim true unless a recorded value is rare.

(b) Price the abort in Game 5, with the fields of the task and the slots as $`\Sigma`$. As in [Lemma Q4 of LP](glaze-lasting-pool.md#lemmas), $`\mathcal{F}_{\rm last}`$ draws the shares of $`i_0`$ when its run starts, and the totals are named at its reply of round 1, before its secret of Toss leaves in round 2 or 4. The fields give the layout and $`R_{\rm p}`$, content gives the block, and $`V_1`$ gives $`k`$ and the group. Opened squares, masked openings, spare sums and last openings lie in the common parts of the $`R_{\rm p} + 2`$ replies. Formulas have factors that read these and the fields, so $`e`$ and $`\mathsf{ss} - \mathsf{ss}^\ast`$ are functions of the chain, and Lemma Q2 (c) gives the share. At a release $`i_0`$ has made all calls of the chain and has accepted a Check, so by Lemma Q2 (b) a false coin makes its value rare. Undo the index. The test of the abort reads slots and messages. $`\square`$

## 4. Names from nonces

**Lemma 5 (names; in place of Lemma 2 (c) of LQ).** From step 1 on end the game at two equal nonces of honest runs, and count this end as a win. It costs under $`n^2\delta_0`$, inside the term in $`n^2`$ of $`e_1`$. Up to it no two runs of one party have one sid, and no two target runs do.<sup>proof</sup>

*Proof.* Nonces are messages, so each game tests the end. The label nonce joins level 5 of step 2. Starts differ in their 64 fresh bytes with no sid, so after this level a nonce is a uniform draw of the game, and the end is priced there. A run finds its nonce at its own place by C2, and step 1 logs each sid. So two runs of a party hash different inputs and have different names. A sid fixes the task, so the set and its least member in $`H^\ast`$. $`\square`$

**Lemma 6 (the hop; in place of Lemma 2 (a) and (b) of LQ).** Step 7c ends in the game that it reaches in GK, with a uniform table under the label vector, and it replaces $`Y_2`$ by the $`Y_2`$ of Theorem 2.<sup>proof, given [Theorem 2 and Lemma 3 of TT](quantum-three-tables.md#2-the-hop); figures [computed](../code/calc/variants/glaze_lasting_quantum_steps.py)</sup>

*Proof.* Apply Lemma T3, the engine's Lemma 8 and Lemma 4 of LP as in GK. They hold for all vectors $`\mathsf{a}_j`$, and the tails of Lemma T3 stay in $`c_0`$, since they arise before the first move. In [the proof of Theorem 5 of LP](glaze-lasting-pool.md#4-lemmas-and-theorem) read Lemma 3 of TT for the engine's Lemma 9, where $`\sigma_0 \gt 3.878`$ at three, five and six lanes. In form (a) the brackets of a run add $`2^{-54}`$ to the exponent, and in form (b) each lies under that of Lemma 9.

*Cells.* A cell is an input (name of a store, sid, $`j`$) of the label vector, with a value $`\mathsf{a}' \in \mathcal{R}'^{32}`$ modulo $`Q_0`$. SP reads the values of $`\mathsf{a}_j`$ at the roots by rejection, from the low 132 bits of words of 17 bytes. So the paragraph *Streams* of TT forms the stream of $`\mathsf{a}_j = PL\mathsf{a}'`$ exactly, and the four unread bits of a word stay private. The bijection is additive, so for a query the solver sums three listed entries, with no product and no transform. With N1 gone no step writes or hides under this label, and no other answer reads it. The database of a bare opening lies in the registers of the player.

*Secrets and marks.* The secrets are the keys $`\mathsf{sk}`$ of the $`n_{\rm st}`$ set-ups that end with an honest store. After Lemma T3 they are independent draws, by Lemma T (a). When a target run forms its sid, it marks the cells of its samples, 64 at most, for the key of its store. A name of a store belongs to one set-up by Lemma T (b), and a set-up has one name by the remark after Lemma 3. By Lemma 5 a cell is marked once. Now $`\mathsf{sb} = PL(\langle\mathsf{a}', \mathsf{sk}\rangle + \mathsf{x}^\sharp + \mathsf{x}^\flat) + \mathsf{x}_L + L\mathsf{x}^{\rm c}`$, only $`\mathsf{sb}`$ reads $`\mathsf{x}^\sharp + \mathsf{x}^\flat`$, and by Lemma T (a) and Lemma 4 of LP nothing else reads $`\mathsf{sk}`$. A served run under a sid with no target run shows padded fields only. So each key is ready, with $`b + \mathsf{x}^\flat`$ in the bracket in form (a), and the draw around $`b`$ plus the centre in form (b). Stops and the win read messages, known values and honest calls.

Move onto tables, make draws finite in the order of the paragraph *Finite draws* of TT, hop $`n_{\rm st}`$ times and move back. The further finite draws are five for a coefficient at most, under $`2^{-383}`$ for a run, inside $`Q_{\rm run}2^{-300}`$. Now each $`\mathsf{sb}`$ is uniform and independent of all known values, as after the hop in GK. $`\square`$

## 5. Proofs of the theorems

*Theorem 1.* Follow the proof in GK, and take each place that reads N2 or N3. Step 1 logs cx, and tags and hashes on sums read it for equality at both ends. In the stream of lanes $`\beta`$ stands after the weights of all claims, so its place reads their count. This follows from the chain, the comb and the flag of the tree, so it takes 80 values at most. Lemma 1 (b) of LP compares calls on one group of one session, which have one count. So stop only at two calls with one count, and use Collide once for each count, at $`2^7Q_0^{-5} \lt 2^{-140}\delta_0`$ in all.

*Steps 2, 5 and 6* take Lemma 3 and the write under content. The proofs of Lemmas T3, T4 (b) and T5 of LS read of tosses A and B only that the weights are fresh given the past at the last honest opening and are equal at all who form them, which Lemma 3 gives. *Step 7b* takes Lemma 4 (a), and *step 10* takes Lemma 4 (b). Both uses only price events, so the main line keeps its stops and gains no database. The entries of Lemma 3 and the values under content come from private functions and from lists of closings and seeds. At the wide level read six lanes and their shares in Table 3, where no chain is longer.

For the tossed proof apply [Theorem 2 (b) of TQ](glaze-tossed-quantum.md#2-model-and-theorems) to this sequence, which keeps (O1) to (O5) as that of GK does. By Lemma 3 tosses A and B are draws at their closings, at the same masses. The changes under view, commit, toss-a, toss-b and content touch no label of (O2), and Lemma 6 there, which stands for Lemma 4 (a), writes under no label of the third chain. Lemma 4 (b) reads no proof, and its test reads slots and messages. $`\square`$

*Theorem 2.* The proof of Theorem 1 reads N1 through Lemma 2 of LQ alone, and N4 as bytes. Table 4 lists each place, by the steps of GK.

| Step | What it reads of N1 | With nonces |
|-|-|-|
| 0 | the test on the own commitment reads public values | so does C2 on the own nonce |
| 2, 5 | name-commit and name, in level 4 and under Small range | dropped; nonce joins level 5 |
| 2, 7a; (P1) and (P2) of [QT](glaze-menu-quantum-transfers.md#1-model-and-premises); (O1) of TQ | the own nonce in Lemma F; names of runs and blocks differ; labels and pads serve once | Lemma 5, for set-ups and for pools |
| Lemmas 3 and 4 here | no two runs of a party have one sid | Lemma 5 |
| 6 | fresh vectors under each sid | dropped; tosses close as in JQ |
| 7b | vectors in $`\Sigma`$ | values of honest calls at Upload, on a table that is data; Lemmas 1 to 3 of LP hold for all vectors |
| 7c | challenges written at each closing | Lemma 6 |
| 8 to 11 | vectors as known values | honest calls on a uniform table |

**Table 4.** The uses of N1.

A hidden string is a private function of its class, over all names, so it does not matter who chose a name or when. On rows a class of hidden leaves names no sid. Terms that held name secrets only lose parts. The label vector is none of those in (O2), and step 7c ends in the same game, so (O1) to (O5) stay. A guess of $`U^\ast`$ comes before all steps, and $`Q_{\rm run}`$ then counts the runs of all parties while they are honest. Pools of other families mark no cell, call no label of Table 3 but view, and meet an entry of Lemma 3 only at a digest of a set-up, where step 1 has stopped. A dealt key changes the levels before level 1, a write of step 6 and the factor on $`Y_1`$, and Lemmas 3 to 6 read none of these, also at $`m = 1`$. The wide form keeps $`\sigma_0`$ in the range of Lemma 6 and changes no other premise. $`\square`$

## 6. Rules and limits

- *Shift in core-SVP.* The price takes [lattice attacks only](../security/margins.md#unpriced-assumptions-and-limits) into account. The narrower instances are [priced by core-SVP only](quantum-three-tables.md#4-figures-and-limits), so every margin of Table 2 is contingent on the shift that core-SVP assigns them. From $`Q = 2^{177}`$ on, the count of samples outgrows the $`2^{180}`$ of these prices, and from $`2^{180}`$ on the load outweighs the price. The void points at $`2^{195}`$ are therefore a matter of the terms in queries only.
- *Quantum-readable memory.* For its look-ups the solver needs memory of $`3M`$ vectors, read in superposition. Where no such memory exists, [a plain circuit](aggregate-quantum.md#4-three-circuits) answers the look-ups of a layer with two passes over the tables. This circuit pays the load again in every layer, at over $`2^{11}`$ gates per bit, and [the level is lost](quantum-three-tables.md#4-figures-and-limits). Table 2 leaves the work of look-ups and private functions out, as the margins do for whole streams.
- *Solver that forms the listed values itself.* When the products cost about $`2^{27.6}M`$ gates, or $`2^{30.6}M`$ counting the transform, the +8.6, +4.2 of Table 2 change to +3.1, +0.3 or +0.1, −4.0.<sup>[estimated](../code/calc/variants/glaze_lasting_quantum_steps.py)</sup>
- *Many classical calls under vector.* These appear in $`x_{\rm tab}`$ as $`n_{\rm g}^3/M^3`$, so an adversary that makes many of them forces longer tables ([section 4 of TT](quantum-three-tables.md#4-figures-and-limits)). At $`n_{\rm g} = 2^{104}`$, $`D = 2^{32}`$ and the lengths of section 2, $`4x_{\rm tab}^2`$ takes the values $`2^{-18.3}`$ at $`Q = 2^{96}`$ and $`2^{-48.3}`$ at $`Q = 2^{128}`$.<sup>[computed](../code/calc/variants/glaze_lasting_quantum_steps.py)</sup>
- *Effect of N1.* With a tossed name the instance has its original errors at $`2^{70}`$ samples, and no load creates a plateau. For row 142 on one store, the method credits this with 19 and 12 bits at the narrow constants, and 59 and 49 at the wide ones. Above $`2^{-60}`$ the narrow constants gain nothing from it, and the wide ones gain 4.3 and 0.4 bits, or 4.3 and 9.7 at $`2^{10}`$ stores. For each name a party sends 64 bytes more and receives 64 more for each signer, and no round is added if names are committed in advance.
- *Rule: each party tests that its own nonce stands at its own place in the list of nonces (C2).* Without this test, cheaters fix the whole name and repeat it, and [each repeat gives exact equations on the engine key](../code/calc/variants/lasting_quantum_run.py).
- *Rule: each digest of a chain is formed from the party's own memory and holds the fields of Table 3.* With neither the claims under cx nor the sums $`\mathsf{df}`$ under $`V_2`$, errors cancel in all lanes; without dg under $`V_1`$, a coordinator fits the spare sums to its error ([the rules of LP](glaze-lasting-pool.md#9-rules-and-limits)).
- *Scope.* The two theorems are stated for commitments on rows, and [a further file](glaze-lasting-samples-quantum.md) handles samples. The limits GK sets on the model, on databases and on the work of solvers apply here as they are. As in [GK](glaze-lasting-quantum-keys.md#7-rules-and-limits), state reset, cloning, lost signer's records, chosen bytes and second committees fall outside the model.

Lemma 4 applies Hash chain, Theorem 8 of [the quantum lift](quantum-lift.md#55-hash-chains), to its chains, and Lemma 6 applies [Theorem 2 and Lemma 3 of TT](quantum-three-tables.md#2-the-hop) to its hop.
