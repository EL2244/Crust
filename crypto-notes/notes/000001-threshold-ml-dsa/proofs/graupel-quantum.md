# Graupel against quantum queries, with a dealer and with none

Graupel's proofs hold when the adversary queries the random oracles in superposition. Theorem 1 is about signing under a dealt key, Theorem 2 about the same signatures after key generation in which no dealer takes part, and Theorem 3 about the claim on true shares after resharing. Each of the three assumes static corruption and the correct-evaluation assumption (Hypothesis E) of the signing proof. Their final advantages are those of the classical proofs, factors and powers included. In consequence, each advantage loses the same bits as in the classical case, so long as the new terms are small in comparison with its root. The largest new term, $`\mathsf{N}(2^{-256}) \approx 4DQ2^{-256}`$, arises from a search for an unlock string. It is about 29 bits smaller than the [search over challenges](quantum-lift.md#7-what-does-not-lift) that is already part of the core advantage for any ML-DSA-65 key. The lift of key generation adds no term of this size. The advantage $`Q_{\rm ct}\mathsf{KEM}`$ holds a search for a 32-byte message. [Priced at 4<i>DQ</i>2<sup>−256</sup> for each ciphertext](adaptive-quantum-graupel.md#2-the-theorems), it passes the search over challenges near $`Q_{\rm ct} = 2^{29}`$, and at the $`2^{38}`$ of Table 2 it lifts the last column to −112, −88, −56, −48 and −24.<sup>estimated; [computed](../code/calc/terms/graupel_long.py)</sup>

Lifted here are the [signing proof](graupel.md), its [strong form](graupel-strong.md) and the [proof for key generation](graupel-keygen.md), and with them the session layer and the engine of [unaided Moulin](moulin-unaided.md) that they build on. The model and the rules are the ones set in [the quantum lift](quantum-lift.md), and no protocol is altered. Section 10 specifies two options that are not implemented. [One script](../code/calc/graupel/strong_quantum.py) computes the numbers, unless their mark names another.

These proofs never rewind, and most of their steps hide nothing in an oracle. A step of this kind holds against the adversary's *shadow*, an unbounded classical program that reads whole tables, and costs what it costs in the classical proof. The other steps are the ones that asked whether a point had been queried, and each gives way to a rule of the lift. The cost stays low for three reasons. A secret that is never shown adds a term but no root. Once written, a point stays written and is paid for once. Ranked points are the exception, for Game 13 goes back to true values and pays again. A coin used in key generation, uniform when it opens, calls for no term in the queries: in almost every table, few coins are bad.

By a *host* we mean the machine or program that runs a party and keeps its records. One host may hold several *places*, each one party of one committee, and a rule for the host covers all of them.

## 1. Model and notation

The models are those of the three proofs. Honest parties are classical, and messages are classical. The adversary makes $`Q`$ queries in superposition in $`D`$ layers, to $`H`$, $`G`$ and $`\mathsf{Xof}`$ together. (In this file $`Q`$ never names the modulus.) The number $`n`$ counts all classical calls: those of the adversary, of honest parties and of the last verifications, and 48 more for each attempt. Put $`s = Q + n`$. No cap on $`Q`$, $`D`$ or $`n`$ is needed, and the other caps stand. SHA3-512, KMAC and ML-KEM's SHA3 calls are fixed functions. Each advantage is that of a quantum reduction, which calls its PRF, decapsulation or sample oracle classically.

A step of a proof has the *pair* $`(x, e)`$ if $`\sqrt{\mathsf{win}} \le \sqrt{\mathsf{win}' + e} + x`$. Since $`\sqrt{(u + x)^2 + a} \le \sqrt{u^2 + a} + x`$, pairs add along a chain, and an added term $`a`$ is the pair $`(0, a)`$. Three sizes recur.

```math
\mathsf{N}(\varepsilon) = (2\sqrt{DQ} + \sqrt{n})^2\varepsilon, \qquad
\mathsf{SR} = 2\pi\sqrt{3s}\,(\sqrt{DQ} + n)2^{-256},
```

```math
\mathsf{Col} = \min\big((2\sqrt{2DQ} + n)^2, 4(2\sqrt{2DQ} + \sqrt{n})^2\big)s2^{-512} .
```

$`\mathsf{N}(\varepsilon)`$ is the price of a search for a share $`\varepsilon`$, $`\mathsf{SR}`$ that of reading a committed value from a 64-byte commitment, and $`\mathsf{Col}`$ that of a collision on 64 bytes.

## 2. The theorems

**Theorem 1 (signing).** Take the model and Hypothesis E of the signing proof, with released attempts counted as signed. Let $`x_i`$ and $`e_i`$ sum the entries of group $`i`$ in Table 1. Then

```math
\begin{aligned}
\Pr[\text{forgery}] &\le \mathsf{Adv}_{\rm cr} + \mathsf{Adv}_{\rm prf} + \epsilon_E + \mathsf{Col} + 2^{-250.9} + (\sqrt{X} + x_2)^2, \\
X &= (F_1Z)^{1 - 1/4096} + e_2, \\
Z &= \mathsf{Adv}_{\rm ok} + \mathsf{Adv}_{\rm circ} + 2^{-566} + (\sqrt{Z'} + x_3)^2, \\
Z' &= 5\mathsf{Adv}_{\rm lock} + 60\mathsf{Adv}_{\rm seed} + e_3 + F_2(F_3Y^{449/450} + 2^{-136.7}), \\
Y &= 2^{-199} + F_4p_{\rm key}^{-1}\big(\mathsf{Adv}_{\rm mlwe} + F_5(\sqrt{\mathsf{Adv}_{\rm stmsis} + e_4} + x_4)^2\big),
\end{aligned}
```

with $`F_1`$ to $`F_5`$ as there. Strong forgery adds $`\mathsf{Adv}_{\rm msis}`$ to the first line, and marks by $`\tilde{c}`$ add $`2^{-257}`$ to $`Z'`$. A key from 32-byte seeds adds $`\mathsf{N}(2^{-256})/p_{\rm key} + 2^{-256}`$. The reference dealer's seed adds $`\mathsf{N}(2^{-512})`$, beside $`2^{-160}`$, the factor $`\exp(2^{-37})`$ and $`\mathsf{Adv}_{\rm ok}`$ at $`D_{3.2}`$, under the premises of [its proof](graupel-dealer.md#1-model-and-premises), which read the assumption on the evaluator for all tables with short errors.<sup>[proof](graupel-dealer.md#2-the-theorems)</sup> The second ending drops $`\mathsf{Adv}_{\rm mlwe}`$ and puts $`\mathsf{Adv}_{\rm ko}`$ for $`\mathsf{Adv}_{\rm stmsis}`$. If opened attempts count as signed, then $`F_5 = 1`$ and $`x_4 = e_4 = 0`$ for plain forgery. The bound also holds after the tampering of section 8 there, if Hypothesis E covers each table that passes its abort.<sup>[proof](#4-the-signing-games); [Lean](#8-time-and-lean) for a dealt key and coarser terms</sup>

In these theorems SelfTargetMSIS is the version with the two calls of FIPS 204. [Section 9](#9-what-is-left-out) works out the cost of the step to the one-oracle form.

**Theorem 2 (no dealer).** Take the model of the proof for key generation, where a message counts as signed once an attempt on it is answered, even if it is rejected. ([The count at the release](graupel-release.md#2-the-theorems) adds $`2^{-344} + 2^{12}\mathsf{MLWE}_6`$.) Let $`\mathsf{win}^\ast`$ be the bound of Theorem 1 with $`\mathsf{Adv}_{\rm ok}`$ at $`D_{3.2}`$, with $`2^{-183}`$ more and with no $`\mathsf{Adv}_{\rm prf}`$ (in a coarser form in [Lean](../lean/Graupel/IdealKeygen/Counts/Main.lean#L28 "Graupel.unforgeable_from_specified_coin"), with [its limits](graupel-keygen.md#11-what-does-lean-cover)). Then

```math
\begin{aligned}
\Pr[\text{win}] &\le \mathsf{CR} + Q_{\rm ct}(\mathsf{KEM} + 2^{-174.8}) + 5\mathsf{PRF} + 2^{-146} + \big(\sqrt{Q_{\rm kg}U + e_1} + x_1\big)^2, \\
U &= \mathsf{Trap} + 2^{-130.7} + \mathsf{N}(5 \cdot 2^{-512}) + F_{\rm eng}\big(\mathsf{Eng} + 2^{-130.16} + F_{\rm sp}(F_{\rm sh}(\mathsf{win}^\ast + \epsilon_\Gamma))^{639/640}\big),
\end{aligned}
```

with $`\mathsf{Trap}`$, $`\mathsf{Eng}`$, $`\epsilon_\Gamma`$ and the factors as there. It holds with up to $`Q_{\rm rs}`$ resharings, and for the two strong forms of [Theorem 2 of the strong proof](graupel-strong.md#6-with-no-dealer), with $`\mathsf{Adv}_{\rm msis}`$ inside $`\mathsf{win}^\ast`$.<sup>[proof](#5-sessions-and-the-engine); [Lean](#8-time-and-lean) in a coarser form, for plain forgery, with some ideal parts and no resharing as specified</sup>

**Table 1.** Each step of Theorems 1 and 2 that counts queries, apart from those on the seeds of a dealer. The sum $`e_3`$ holds $`2^{-256.9}`$ more, for equal block names, bad matrices, zero secrets, cuts and points that are ranked twice. A row with a mass $`W`$ has the pair $`(\sqrt{sW}, (s + n)W)`$, or $`(\sqrt{sW}, sW)`$ in group 4.

| Group | Step | Rule | $`x`$ | $`e`$ |
|-|-|-|-|-|
| 1 | commitments of sessions hide | Hide (Lemma 1) | $`2\sqrt{DQ}\,2^{-256}`$ | $`n2^{-511}`$ |
| 1 | commitments of sessions are read | Small range | $`\mathsf{SR}`$ | 0 |
| 1 | two openings of one commitment | Collide | 0 | $`\mathsf{Col}`$ |
| in $`U`$ | the engine's keys for draws | Never shown | 0 | $`\mathsf{N}(5 \cdot 2^{-512})`$ |
| in $`U`$ | three tosses and three coins | Lemma 2 | 0 | $`8 \cdot 2^{-230}`$, inside the constants |
| outside | equal commitments, coins, $`\mu`$ or $`\mathit{tr}`$ | Collide | 0 | $`\mathsf{Col}`$ |
| 2 | late openers | Hide (Lemma 1) | $`2\sqrt{DQQ_b}\,2^{-192}`$ | $`nQ_b2^{-383}`$ |
| 2 | a second opener | Search | 0 | $`\mathsf{N}(Q_b2^{-512}) + 2^{-376.9}`$ |
| 3 | corrupt streams are read | Small range | $`\mathsf{SR}`$ | 0 |
| 3 | ranked points | Reprogram lists | $`W = Q_s2^{-6128.8}`$ | |
| 3 | matrices of the lock | Reprogram lists | $`W = Q_s2^{-380}`$ | |
| 3 | unlock strings | Never shown | 0 | $`\mathsf{N}(2^{-256})`$ |
| 3 | coins; block names; streams | Reprogram lists | $`W = Q_b2^{-512}`$; $`Q_b2^{-512}`$; $`Q_b2^{-384}`$ | |
| 4 | true values at ranked points | Reprogram lists | $`W = Q_s2^{-6128.8}`$ | |

Table 2 puts numbers on the bounds. At $`Q = 0`$ the classical theorems are sharper, as $`\mathsf{SR}^2`$ is cubic in $`n`$.

**Table 2.** Binary logarithms at $`n = 2^{90}`$, $`Q_s = 2^{60}`$, $`Q_b = 2^{64}`$, $`Q_{\rm ct} = 2^{38}`$ and $`Q_{\rm kg} = 1`$, with all advantages at zero and $`\epsilon_E = 2^{-130.9}`$.<sup>[computed](../code/calc/graupel/strong_quantum.py)</sup>

| $`\log_2Q`$ | $`\log_2D`$ | $`x_1^2`$ | $`x_2^2`$ | $`x_3^2`$ | $`\mathsf{N}(2^{-256})`$ | Theorem 1 | seeded key | Theorem 2 |
|-|-|-|-|-|-|-|-|-|
| 64 | 40 | −235.1 | −214.0 | −227.8 | −150.0 | −130.9 | −130.9 | −128.8 |
| 64 | 64 | −235.1 | −190.0 | −227.8 | −126.0 | −125.9 | −124.9 | −125.4 |
| 96 | 64 | −229.1 | −158.0 | −221.7 | −94.0 | −93.9 | −93.0 | −93.6 |
| 128 | 40 | −197.1 | −150.0 | −189.8 | −86.0 | −85.9 | −85.0 | −85.6 |
| 128 | 64 | −185.1 | −126.0 | −184.6 | −62.0 | −62.0 | −61.0 | −61.7 |

## 3. Tools

Each game below is *still*: it answers an oracle query from its tables and a list of written points. An abort reads messages, draws, tables and the classical calls of honest code, and never the adversary's queries. When a rule is applied to one oracle, the game passes a query there on by one call and answers all others from tables of its own. So $`Q`$ and $`D`$ enter each rule unchanged. Labels of $`G`$ give independent oracles, and a commitment with its stream counts as one value.

*Steps that hold against the shadow.* Fix all tables, and count written values among the messages. Then the shadow is a classical strategy, and each step whose premises speak only of messages and draws holds as it stands (Lemma 1 of the lift). This covers exact rewritings, statistical terms, ratios of masses and Rényi bounds. Jensen's inequality takes the mean over tables inside a power.

*Reductions.* Each reduction embeds its challenge before the first query, or in a value that both games write afresh, and looks written points up. So it is pointwise, and Lemma 2 of the lift makes it a quantum algorithm.

*Kept writes.* To write fresh values at a list of points costs the pair $`(\sqrt{sW}, sW)`$ of Theorem 4 of the lift, where $`W`$ sums the largest chance that a call's list holds a given point. The game then aborts if honest code read such a point before, at $`nW`$, so that honest calls at one point keep one value. All later games keep these writes, except that Game R of Game 13 takes true values for the fresh ones at ranked points, at the pair of group 4.

**Lemma 1 (secrets that open later).** Let honest code draw fresh uniform strings $`r`$ of $`\kappa`$ bits, at most $`m`$ under one label $`\ell`$. It reads the oracle at $`(\ell, r)`$ when it draws $`r`$, and reads $`r`$ nowhere else until a step that shows it, if there is one. The game ends when two such strings under one label are equal, and it may end when any two are. The *late* game takes a fresh value in place of the read. It draws $`r`$ only at the step that shows it, and then writes the value at $`(\ell, r)`$. It ends if that point was written before or read by honest code. The step to the late game has the pair $`(2\sqrt{DQ\varepsilon}, 2n\varepsilon)`$ for $`\varepsilon = m2^{-\kappa}`$.<sup>proof</sup>

*Proof.* Draw a table $`R(\ell, u)`$ for all labels and $`u \le m`$ at the start, and let use number $`u`$ of $`\ell`$ take $`r = R(\ell, u)`$. Let $`S`$ hold the points $`(\ell, r)`$ with $`r`$ among the $`R(\ell, \cdot)`$ and not yet shown under $`\ell`$, and let it be empty after the end. Game 1 shows the table $`G`$ everywhere, and is the real game. Game 0 shows a second table on $`S`$. The code that draws and shows strings is the game, and its first read at $`(\ell, r)`$ goes to $`G`$ in both. All other honest code belongs to the player and calls the oracle as shown. In game 0 the table shown at the start is uniform, and independent of $`R`$ and of $`G`$ on $`S`$. Up to its end, game 0 runs as a game that takes fresh values and never ends early, and there each entry of $`R`$ is independent of the view until it is shown. So a program names a point of $`S`$ with chance at most $`\varepsilon`$, and Theorem 3 of the lift applies. Couple game 0 and the late game by $`R`$. A win in the first has no equal strings, so it is a win in the second unless a fresh $`r`$ meets an earlier honest call, which has chance $`n\varepsilon`$. $`\square`$

With the secret points fixed before the first query, the step pays nothing for reprogramming. If no string is ever shown, Theorem 10 of the lift swaps the pair for the added term $`\mathsf{N}(\varepsilon)`$.

**Lemma 2 (few bad coins).** Let $`G`$ give independent uniform streams $`g(a, \omega)`$ for at most $`2^{520}`$ addresses $`a`$ and for $`\omega`$ in a set of $`2^{512}`$ or more coins. Let each of at most $`2^{2^{30}}`$ *items* $`y`$ name a set of bad streams of measure $`\beta(y)`$, fixed apart from $`G`$. Except with chance $`2^{-2^{53}}`$ over $`G`$, for all $`a`$ and $`y`$ a share of at most $`\beta(y) + 2^{-230}`$ of the coins has $`g(a, \omega)`$ bad for $`y`$.<sup>proof; [Lean](../lean/Common/Coins/Statement.lean), with a weaker exponent</sup>

*Proof.* For one pair $`(a, y)`$, Hoeffding's inequality bounds the chance of a larger share by $`\exp(-2 \cdot 2^{512} \cdot 2^{-460})`$. A union bound over all pairs ends the proof. $`\square`$

The choice of address and item may read all of $`G`$. So let a coin be uniform given the tables, the address and the item. Then it is bad with chance at most the mean of $`\beta(y)`$ plus $`2^{-230}`$, whatever was queried. We drop the term $`2^{-2^{53}}`$ into the constants.

## 4. The signing games

We follow the games of the signing proof in their order. Games 1, 3, 4, 5, 11 and 12 and the first two steps of Game 13 ask nothing of queries. Their reductions plant $`\mathbf{A}`$ and the uniform halves before the first query, at seeds that are drawn apart from the oracles. Lemmas 1 to 4 and 8 and Theorems 2 and 3 there hold against the shadow. In Theorem 2 the shadow, the tables and the key form the environment, which may be unbounded. Bad keys and smooth matrices are events on the dealer's draws and the tables.

*Seeds.* Let $`\tau`$ seeds be drawn until a key passes. Give the game the values $`(\rho, \mathbf{s})`$ of all $`\tau`$ draws as its data. The seeds and the strings $`\rho'`$ are then read only inside oracle inputs and are never shown, and an input holds one of them for a share of at most $`\tau2^{-256}`$. Theorem 10 of the lift applies for each $`\tau`$, whose mean is $`1/p_{\rm key}`$. Two equal seeds cost under $`2^{-256}`$. The reference dealer's 64-byte seed goes the same way, first.

*Game 2.* Honest calls are recorded queries, and nothing is written yet. Mark each value by its kind and its first 64 bytes, with one kind for all inputs of $`H`$. Theorems 7 and 7′ of the lift give $`\mathsf{Col}`$ for all kinds at once.

*Late openers*, before Game 4. First drop the abort on a commitment that a second input gives, since it would read an unopened opener. The aborts on equal strings, equal own commitments, coins, $`\mu`$ and hashes stay. A label of P1 serves at most $`Q_b`$ batches, and a label of P3 one attempt. Lemma 1 applies with $`\kappa = 384`$ and $`m = Q_b`$. Two of the three aborts of Lemma 5(i) there compare honest draws and messages, at $`2^{-376.9}`$. The third is needed only for honest calls: an opener that was not written must not open an honest commitment. Draw all honest commitments at the start, apart from the table. A value is rare if it is one of those under its label, a share of at most $`Q_b2^{-512}`$, and Search gives $`\mathsf{N}(Q_b2^{-512})`$.

*Game 6.* Under the written points lies a table of pairs $`(f(y), g(y))`$ of commitment and stream. Theorem 9 of the lift replaces $`g(y)`$ by a private function of $`f(y)`$. The pair is $`(\mathsf{SR}, 0)`$, and afterwards the game reads corrupt streams from this function.

*Game 7.* Abort unless $`\mathbf{A}`$ is smooth and offsets give distinct points. At a last opening with one view, the draw of $`\bar{\mathbf{y}}_h`$ fixes the list of 16 ranked points. On each branch its mass is under $`2^{-6128.8}`$, by Lemma 5(iii) there. The abort on points that were written before reads the game's own list. The written values are fresh, so marks cost $`2^{-257}`$, as in the strong proof.

*Game 8.* The game now draws the 16 values itself. At the same step it writes fresh streams at all inputs of the lock's matrices that name $`\mathsf{bid}`$, the attempt and one of these $`\tilde{c}`$. An input names one $`\tilde{c}`$, so the mass is $`16 \cdot 2^{-384}`$. The five reductions embed their samples in these fresh streams, which is exact. Streams with no sample come from a second table.

*Game 9.* When the input of $`\mathbf{z}`$ becomes agreed, it is settled whether the attempt is released, and by Lemma 2 there the strings of its honest signers may be drawn only then. Draw a spare string and a spare stream for each triple of $`\mathsf{bid}`$, attempt and party at the start, and let the oracle give this stream at this string. On a shut attempt the last sender takes its spare string. After Game 8 no message reads it, and it is never shown, so the game needs only the stream, which it holds as data. All other strings are drawn afresh and read by classical calls. An input names its triple and so matches one spare string. Theorem 10 of the lift gives the added term $`\mathsf{N}(2^{-256})`$.

*Game 10.* At the honest opening that completes a kept list, the fresh piece fixes the coin's point. Lists differ in their inputs, so the mass of the call is $`2^{-512}`$. Write a fresh coin there. In a second step write fresh names at the inputs that hold this coin, one call per coin, and in a third fresh streams at those that hold a name, one call per name. There are at most $`Q_b`$ lists and $`Q_b`$ names. The reductions of Lemma 7 there embed their vectors in the fresh streams.

*Game 13.* Take Game F of the [strong proof](graupel-strong.md#5-one-write), which writes all ranked points. A forgery on a message that is not signed is a case of its event $`W`$. The step to a uniform $`\mathbf{t}`$ is pointwise. Parts (i) and (ii) of its Lemma 3 hold against the shadow: in its lazy game, no message, table or written value reads the bits $`d`$ and $`g`$. Part (iii) is Theorem 4 of the lift, with Game R as the world with no fresh values. The call draws the honest part, uniform or Gaussian, and under a smooth $`\mathbf{A}`$ its mass is again under $`2^{-6128.8}`$. So $`\sqrt{\Pr_F[W^\circ]} \le \sqrt{\Pr_R[W^\circ] + e_4} + x_4`$ on smooth matrices. The last reduction passes unwritten queries on, with the same $`Q`$ and $`D`$.

*Cuts.* A cut on a stream matters only where the proof needs uniform values: in pads, draws and written streams. These are fresh, so no search can steer them. Fewer than $`2^{92}`$ values at $`2^{-370}`$ each lie inside $`2^{-256.9}`$.

The solver for MSIS plays the real game with tables of its own. The tampering reads messages alone, and the dealer's redraws and samplers enter as ratios, as before. Adding the pairs between two powers gives Theorem 1. $`\blacksquare`$

## 5. Sessions and the engine

These are Games 1 to 3 of the proof for key generation. We name the lemmas of [unaided Moulin](moulin-unaided.md) by M and those of [its engine](moulin-unaided-engine.md) by E.

*Channels (Lemmas M1, M2).* No step reads a query, since Graupel's parties draw their two secrets apart, and the caps on streams of $`G`$ stay up to Lemma 3, where a stream that meets one counts as bad. (Places may read both from one seed, as in unaided Moulin, by [Table B](#10-inputs-and-two-options) and at one more term.) Nonces, seeds of ciphertexts and tags are fresh draws or values of private functions, so their terms hold against the shadow. The reduction to ML-KEM passes $`H`$ and $`\mathsf{Xof}`$ on, and nothing is written there yet. Corruption is static, so each secret of an honest ciphertext is replaced in one step and then serves as a PRF key. The [weak tests](adaptive-quantum-kem.md) for secrets that open later are not needed.

*Commitments (Lemma M3).* A label holds $`\mathsf{sid}`$, the sender and a name, and serves once. Lemma 1 applies with $`\kappa = 512`$ and $`m = 1`$, and the late game is the first change of that lemma, with an abort on honest calls only. Small range on the table under the written points is the second. Hiding and Extraction then hold as stated, against the shadow too. Extraction fixes the value of a commitment and not its opening. The handle is the digest after round 31, which takes in the openings, and no echo comes before the store. So we also abort, before the second change, if honest tests of openings under one label meet two inputs with one $`\mathsf{fp}`$. These tests are classical calls of honest code, and Collide gives $`\mathsf{Col}`$. All honest parties that store then hold one handle, which $`\mathcal{B}`$ names in Lemma 7 there. This gives $`x_1`$ and $`e_1`$.

*Trapdoors (Lemma M4).* The union over targets is over events on the history. The one write comes before the first query, and no later session reads a seeded matrix.

**Lemma 3 (the engine).** For one target key generation, Theorem C of the engine holds against quantum queries as $`\Pr_4 \le 2^{-130.7} + \mathsf{N}(5 \cdot 2^{-512}) + F_{\rm eng}(\Pr_5 + \mathsf{Eng})`$.<sup>proof</sup>

*Proof.* Its proof counts queries in three places.

1. *Keys for draws (Lemma E11(a)).* Draw the at most five keys of the target run at the start, and give the game their streams as data. The keys are never shown, so Theorem 10 of the lift applies with $`\varepsilon = 5 \cdot 2^{-512}`$.
2. *Fresh tosses (Lemmas E12, E13).* When $`i_0`$ opens a toss in a whole run, the total is its piece plus a fixed value. The piece is drawn at this step, so the total is uniform given the state and all tables. Each bad outcome reads the toss's streams and an item that is fixed before: the vectors $`\mathsf{pl}^\ddagger_\iota`$ and $`\mathsf{ym}^\ddagger_\iota`$ for toss 1, the differences $`\mathsf{o}_\iota - \mathsf{pr}_\iota`$ with $`\mathsf{fa}`$ and $`\mathsf{gc}`$ for toss 2, and one challenge for toss 3. Lemma 2 applies with the address $`(\mathsf{sid}, \iota)`$, and the event Stale is not needed.
3. *The early challenge (X4).* When $`i_0`$ starts Commit, its piece of toss 3 is unread. The item is its own small secrets, and $`\beta`$ has mean under $`2^{-367}`$ by Lemma E6(b).

Items have under $`2^{30}`$ bits, and the four terms $`2^{-230}`$ fit under $`2^{-130.7}`$.<sup>[computed](../code/calc/graupel/strong_quantum.py)</sup> All other steps are exact, ratios of masses, or events on draws and on the reference string. From Game 4.1 on the game reads the early challenge by a classical call, and uses no freshness. The reductions of Lemma E17 write only the reference string, before the first query, since the target is a key generation. $`\square`$

## 6. Checks, hints and shifts

These are Games 4 to 8 of the proof for key generation. Game 4 drops the abort on streams that were read early. No message reads a coin until its round is complete on the digest of $`i_0`$, and from Game 4 on an earlier reply ends the game, whatever it holds. So up to that step each coin is uniform among $`P_{\rm m}^{12} \gt 2^{526}`$ values, given all tables and the rest of the state.

| Coin | Item, fixed before the coin opens | Bad streams | Measure |
|-|-|-|-|
| $`\omega_2`$ | the first oversize vector, its mask and its group | Lemma 3 there fails | $`2^{-136.26}`$ |
| $`\omega_2`$ | none | a norm of $`\Pi`$ passes its bound | $`2^{-211}`$ |
| $`\omega_3`$ | the differences of the first false relation, and the values that its claims must meet | all its claims pass | $`2^{-133.88}`$ |
| $`\omega_4`$ | the deviations of the forms | their weighted sum is 0 | $`P_{\rm m}^{-3}`$ |

Lemma 2 applies with the address $`\mathsf{sid}`$ and the coin's label. So Lemmas 2 and 4 and Appendix A there hold with $`4 \cdot 2^{-230}`$ more and no term in the queries, and their sum stays under $`2^{-130.16}`$.<sup>[computed](../code/calc/graupel/strong_quantum.py)</sup> The MAC check reads Hiding and Extraction, which section 5 gave. The coin $`\omega_1`$ is drawn apart from the oracles, so $`\mathbf{A}`$ and the halves are uniform and can be planted.

Games 6 to 8 compare masses of draws, given the coins and the tables, so Lemmas 5 to 7 there hold against the shadow. The adversary $`\mathcal{B}`$ of Lemma 7 answers the labels of sessions, of the engine and of the checks from tables of its own, and passes all other queries on. It has the same $`Q`$ and $`D`$, and its honest code is counted in $`n`$. Lemma 0 there, with Theorem 1 in place of the classical bound, gives $`\mathsf{win}^\ast`$. The chain of games gives Theorem 2. $`\blacksquare`$

## 7. Resharing and true shares

The proof of Theorem 3(a) there bounds the weights of a resharing by their range and asks for no freshness. So resharing adds nothing to Theorem 2. The claim on true shares does rest on fresh weights, and corrupt parties can search for bad ones.

**Theorem 3.** Theorems 2 and 3(b) of the proof for key generation fail with chance at most the bound of Theorem 2 above, with this value of $`U`$, for $`W = Q_{\rm run}2^{-512}`$:

```math
\mathsf{Trap} + 2^{-130.7} + \mathsf{N}(5 \cdot 2^{-512}) + F_{\rm eng}\Big(\mathsf{Eng} + 2^{-130.16} + 2^{-482000} + \big(\sqrt{\mathsf{N}(2^{-237.7}) + (s + n)W} + \sqrt{sW}\big)^2\Big).
```

For Theorem 3(b), add the bound of Theorem 2.<sup>proof</sup>

*Proof.* Work in Game 5, on halves that are not bad. When an honest new party draws its 64 bytes, write fresh weights at all inputs that name its $`\mathit{rid}`$ and hold these bytes at its place, a list of mass $`2^{-512}`$. An input that holds the bytes of all honest new parties gets its last value when the last of them draws, and their shares and blinds are fixed by then. So each such value is bad with chance under $`2^{-237.7}`$, given all before. Draw for it a bit, a bad value and a good value, as for Search. Theorem 3 of the lift, on the set of inputs whose bit is set, gives $`\mathsf{N}(2^{-237.7})`$. $`\square`$

At $`2^{-75.7}`$ for $`Q = 2^{96}`$ and $`D = 2^{64}`$, this term is 18 bits larger than the term for unlock strings.<sup>[computed](../code/calc/graupel/strong_quantum.py)</sup> Forgery does not hinge on it. Each of two changes closes the gap. [A sharper lemma on weights](adaptive-graupel.md#7-key-files-are-whole), which has no Lean proof, brings $`2^{-237.7}`$ down to at most $`2^{-313}`$, with the same union over parties, at the price of $`2^{-22000}`$ in place of $`2^{-482000}`$, without touching the protocol.<sup>proof; [computed](../code/calc/graupel/strong_quantum.py)</sup> Alternatively, [Table C](#10-inputs-and-two-options) uses four more vectors, each with its own blind.

## 8. Time and Lean

*Time.* The work of each reduction matches its classical form. Besides that work, it holds private random functions for the oracles it plays, and lists of fewer than $`2^{70}`$ written points or prefixes, with which it compares each query. For the lock and the generator the reductions hold their samples too, up to $`2^{86}`$ residues, as values read in superposition. [Section 3 of the lift](quantum-lift.md#3-pointwise-reductions) attaches a cost to this memory; the bounds above do not include it.

*Lean.* Each rule of the lift used here is a theorem in Lean ([section 9 there](quantum-lift.md#9-what-lean-covers)).

On the signing side, [QuantumUnforgeable](../lean/Graupel/Statement/Quantum.lean#L24 "Graupel.QuantumUnforgeable") proves Theorem 1 in a coarser form for a dealt key, counting opened attempts as signed. [A twin](../lean/Graupel/Main.lean#L40 "Graupel.quantum_unforgeable_at_last_message") does the counting at the last message, and [a third](../lean/Graupel/Release/Main.lean#L8 "Graupel.quantum_unforgeable_at_release") at the release. In these theorems the term on unlock strings appears under a root, and the solvers, down to LWE, MLWE and SelfTargetMSIS, are [named quantum programs](../lean/Graupel/Statement/StandardSolvers.lean#L135 "Graupel.Standard.Lifted"). The [strong form with marks](../lean/Graupel/Statement/Strong/Claim.lean#L84 "Graupel.QuantumStronglyUnforgeableAtLastMessage"), whether counted at the last message or [at the release](graupel-strong.md#7-quantum-queries-and-lean), is proved with a term of about $`DQ^2/2^{378}`$ for collisions of marks. Theorem 1 has $`2^{-257}`$ in that place. [Resharing from a dealt key](../lean/Graupel/Reshare/Main.lean) comes with its own quantum theorems. A key made from seeds through two further oracles has [a root form](../lean/Graupel/KeySeed/Quantum.lean#L398 "Graupel.KeySeed.quantumUnforgeable") at the release. For the [tampered dealer](../lean/Graupel/Tamper/Main.lean#L7 "Graupel.quantum_unforgeable_after_tampering"), the proof covers one rounding and direct draws.

For key generation the bound in Lean is coarser. In one session of 128 honest parties, without a restart and without terms on keys, the rows of Table 2 turn into $`-123.6`$, $`-122.5`$, $`-91.5`$, $`-83.5`$ and $`-59.6`$.<sup>[computed](../code/calc/graupel/strong_quantum.py)</sup> That bound is a [coarser form of Theorem 2](../lean/Graupel/Keygen/Quantum/Main.lean#L16 "Graupel.Keygen.Quantum.Main.secure"), proved for one committee, in the game and with [the limits](graupel-keygen.md#11-what-does-lean-cover) of the classical claim on all rounds. Because its terms on keys read the hash on whole replies, on the specified digest two replies that differ in a field with no bytes put the term for collisions at 1. [A form on bytes](../lean/Graupel/Keygen/Quantum/Bytes/Main.lean "Graupel.Keygen.Quantum.Bytes.secure") has in its place a collision on bytes and the chance that a reply lacks the specified form or a task moves a key, which no claim bounds and which is 0, by inspection, for an adversary that starts key generation alone, sends specified messages and marks the place of each reply in a field that no step reads. The bound also holds [with LWE, MLWE and SelfTargetMSIS](../lean/Graupel/Keygen/Quantum/Main.lean#L17 "Graupel.Keygen.Quantum.Main.from_standard") in place of the terms for the generator and for key-only forgery, the other terms unchanged, and it [sums over committees](../lean/Graupel/Keygen/Quantum/Committees/Main.lean#L15 "Graupel.Keygen.Quantum.Committees.Main.secure").

For unaided Moulin's own programs, [joined_quantum](../lean/MoulinUnaided/Joined/Main.lean#L34 "MoulinUnaided.joined_quantum") lifts the engine to quantum queries over ideal channels, tosses, pads and reference string. In [Common/Coins](../lean/Common/Coins/Main.lean), Lemma 2 and the bound on one coin that follows it take the form of tables and their use. [to_ideal](../lean/Graupel/Keygen/Quantum/Ideal/Main.lean#L14 "Graupel.Keygen.Quantum.Ideal.Main.to_ideal") applies them to the three coins of the checks, at one address. [A form of Lemma 1](../lean/Graupel/Keygen/Quantum/Ideal/Main.lean#L12 "Graupel.Keygen.Quantum.Ideal.Main.opens") holds for one secret under each label.

[Lists](../lean/Graupel/Keygen/Quantum/Joins/Main.lean#L30 "Graupel.Keygen.Quantum.Joins.Main.lists"), by points and by one more, hold in the coarser form, with an added root per session. [Resharing](../lean/Graupel/Keygen/Quantum/Joins/Main.lean#L33 "Graupel.Keygen.Quantum.Joins.Main.resharing") does too, for a variant with second ML-KEM keys. Both results hold for one committee in key generation and for the first stored key, within [the limits of the rows on later programs and on Theorem 3(a)](graupel-keygen.md#11-what-does-lean-cover), and [the form on bytes carries over](../lean/Graupel/Keygen/Quantum/Bytes/Main.lean "Graupel.Keygen.Quantum.Bytes.carries").

The Lean forms differ from the text in the following ways.

- In the Lean code, the solvers for the lock keep whole families of matrices ($`2^{91.6}`$ values), and the key-only forger keeps the streams of all blocks ($`2^{84.6}`$).
- In key generation the terms for the engine count all runs. The commitments of rounds 30 and 31 bring a second root for each session. Each toss costs a write in place of Lemma 3, and the coins of the engine are fresh.
- Each committee has its own $`G`$ for the engine, while the specification has one, and no term covers the cost of the difference.
- The solvers in the key-generation bound hold private random functions without charge. Those in the signing bound, for one committee and plain forgery, have [counts in the usual model of queries](../lean/Graupel/Keygen/Quantum/Main.lean#L24 "Graupel.Keygen.Quantum.Main.coded") at a width of $`2^{33.8}`$ bits (a figure computed outside Lean), and work is left out of the count.
- A query for one part of a toss reads every part of the toss, and $`G`$ takes the name of a session unhashed. The step to a PRF under one key has not been lifted, and no win is shown for a query made in superposition.
- The solvers have no such counts for lists and resharing. The forms across resharing are plain and by points. Refusing a command to reshare can count as losing the key, and no witness signs or moves the key.

The Lean proofs omit seeded keys at the other counts (except in [the adaptive game](../lean/Graupel/Adaptive/Quantum/Main.lean#L20 "Graupel.Adaptive.Steady.seeded"), whose PRF is a random oracle); the reference dealer's seed and samplers; Lemma 3; resharing as specified; and Theorem 3.

## 9. What is left out?

- All limits of the three classical proofs stand. Among them are Hypothesis E, static corruption and committees of key generation that are fixed at the start, a limit that [a further theorem](late-key-generation.md#2-the-theorems) lifts for Theorems 2 and 3. Under duties of hosts and a rule on listed keys, [another file](second-committees-graupel-static.md#2-the-theorems) carries these two, with strong forgery on answered attempts, to keys beside committees that the adversary holds. It carries Theorem 1 to one honest dealing, with terms for channels and without the clause on tampering, if a host counts as corrupt when it takes a false record or its true record reaches the adversary. [Adaptive corruption](adaptive-quantum-graupel.md) has a file of its own.
- In this file SelfTargetMSIS has the two calls of FIPS 204, and the theorems end there. The step to the published form with one oracle needs a quantum-secure permutation. It loses $`\Theta/2^{156}`$ or more, where $`\Theta`$ is twice the solver's quantum hash calls plus its classical ones. That is $`2^{-91}`$ from $`Q = 2^{64}`$ alone. Lean counts $`2^{23}`$ classical calls for each message [with a dealer](../lean/Graupel/Statement/Release/Costs.lean#L69 "Graupel.Release.Solver.Lifted") and about $`2^{33}`$ [behind key generation](../lean/Graupel/Keygen/Quantum/Statement/Claim.lean#L128 "Graupel.Keygen.Quantum.Claim.SigningSolvers") ($`2^{34}`$ for [lists](../lean/Graupel/Keygen/Quantum/Joins/Statement/FormSolvers.lean#L44 "Graupel.Keygen.Quantum.Joins.FormSolvers") and [resharing](../lean/Graupel/Keygen/Quantum/Joins/Statement/MovingSolvers.lean#L83 "Graupel.Keygen.Quantum.Joins.Moving.Solvers"), $`2^{35}`$ over [committees](../lean/Graupel/Keygen/Quantum/Statement/Committees.lean#L174 "Graupel.Keygen.Quantum.Committees.Solvers")). For $`2^{64}`$ messages this step then adds $`2^{-69}`$ to the advantage of one solver with a dealer and $`2^{-59}`$ behind key generation ($`2^{-58}`$ for lists and resharing, $`2^{-57}`$ over committees). For plain forgery, the factors and powers around this advantage remove about 2 further bits. Behind key generation, the Lean bound includes one such solver per session of every committee, where Theorem 2 has the factor $`Q_{\rm kg}`$. Taking $`Q = D = 2^{64}`$, equally many classical calls and every advantage at zero, it is then $`2^{-57.1}`$ for a single session, $`2^{-47.1}`$ for $`2^{10}`$ sessions of one committee and $`2^{-45.1}`$ for $`2^{10}`$ committees with one session each.<sup>[computed](../code/calc/graupel/strong_quantum.py)</sup> The bound on this step becomes trivial at roughly $`2^{127}`$ queries ([section 5.10 of the lift](quantum-lift.md#510-the-recipe-lifted)).
- The advantages against ML-KEM, KMAC and SHA3-512 hold their own quantum searches, some of them on 32-byte keys. [The page on margins](../security/margins.md) prices them.
- Honest parties take classical messages. The adversary has no advice on the oracles. Each label is an independent random function.
- Section 5 treats one key generation. Batches and resharings of unaided Moulin also reseed their escrow matrices, a step that [section 9 of its proof](moulin-unaided.md#9-quantum-adversaries) prices.

## 10. Inputs, and two options

The lift changes the game, while every step of the protocol stays as it was. Parties carry out the steps and tests of the specifications for [signing](../specs/graupel.md#12-the-protocol) and [key generation](../specs/graupel-keygen.md#10-checks), known here as the *base*. There is code for its rounds and for its tests on records, tags, marks and key files. This code keeps nothing on disk, and the steps around a run are up to its caller. The caps, duties and limits of the base are premises here. Table A is a list of the inputs that this file reads more closely than the base words them, and Tables B and C detail the steps of the two options, in the readings of [tables of inputs](../specs/definitions.md#descriptions-inputs-and-parameter-sets). The rest of the inputs are read as the base reads them. A refusal ends the run at the party that refuses, unless it comes at a request for R1 or at an offer of stored tags. If a message arrives out of order, the host drops it and it has no effect.

**Table A.** Conditions on steps of the base.

| Theorem | Step | What comes in | Read as | Source and test |
|-|-|-|-|-|
| 1 | deal | seeds of the key; the reference dealer's seed | as the base | section 7 and Appendix B of the signing specification; nothing that the dealer hands out or publishes holds one of these seeds or $`\rho'`$; a stored seed is read only by retries and by its checksum, which the game need not compute, as in Proposition 4 |
| 1 after tampering; 2, 3 | test the noise of a block (C4) | bounds on the errors of rows | formed | Table 4 of the signing specification, whose bounds are those of the abort, and never the norms of honest draws; [the test of a block](../code/graupel/fhe/tests/block.rs) pins a digest of the bounds that follow |
| 2, 3 | draw a place | ML-KEM seed; $`\mathsf{hk}_i`$ | as the base | two draws, or Table B |
| 2, 3 | reshare | vectors and blinds | as the base | 40 of each, or Table C |

Under the first option, a host may read both secrets of a place from one seed. Because no message changes, each host makes this choice for itself.

**Table B.** One seed for a place.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| draw a place | leave to draw; the kind (key generation, resharing or dealer) | trusted | its operator |
| | form, order; for a resharing, the key | as the base | written with the kind as the binding of the place, under its name, and durable before the key is shown |
| | name of the place | trusted | its operator; refused if a binding or a record stands or stood under it, so a draw that was cut short takes a new name |
| | seed | formed | 64 fresh bytes for each kind, from the host's own source and for this place alone; never from a message, a dealer, another place or a lasting secret of the host |
| | ML-KEM seed; $`\mathsf{hk}_i`$ | formed | the first 64 bytes of $`G`$ on the seed under the label graupel/identity; the next 64 for key generation, and else 32. No other call takes this label, and nothing else reads the seed but the checksum below: no coin, nonce or fresh string of a run |
| store the place | its record | formed | name, kind and seed, or else name, kind and both secrets, with the seed erased in the same act; the checksum of a record covers all and never leaves the store, and the write is durable before the key is shown. The encapsulation key lies beside it and outlasts it |
| be told a committee or a request | the record that it is for | picked | the record whose stored key stands at the number that the operator names ($`j`$, or $`128 + i`$ for a new party); the first telling writes the hash of the committee that lists this key, and the number, durably under the name, apart from the record and with a checksum of its own, before the first message; a stored telling, damaged or whole, refuses each other committee for this key; a key generation or a part as new party that is not of its kind is refused too |
| show the key; start a run; both also after a restart | the record, its binding and its stored telling | tested | from the own store, with each checksum first; with no binding that loads no key is shown; the loaded copy and all that follows from it live in the memory of the run, or else of the step, and end with it, as do those of the draw |
| admit a run | keys of the host's other places | formed | the stored encapsulation keys; no step of one place loads the record of another |
| be told; admit a run; write a share | own key; the place's keys stand; the binding | as the base | the tests read the key that follows from the record, and keys stand while the record stands |
| take a record from a dealer | the record that it is for | picked | the record of the kind dealer whose stored key stands at the dealt number; refused if a telling of another committee stands, and else the write first stores this one |
| take a key file | places of lower order, told or not | as the base | the step that erases ML-KEM keys and secrets $`\mathsf{hk}_i`$ first erases these records, damaged or whole and with no load, each with its checksum. It finds them by name: the name, its binding and its stored telling are one place in each test of the base |
| give up a run or a deal; retire a host; destroy a key | the place | as the base | the same |

**Proposition 4.** If any honest places follow Table B, Theorems 2 and 3 hold with $`\mathsf{N}(Q_{\rm ct}2^{-512})`$ more.<sup>proof</sup>

*Proof.* Take this step first. Each honest key has a cap of at least 1, on a list or not, so there are at most $`Q_{\rm ct}`$ seeds. Draw them at the start, and give the game their streams as data. A load repeats the call and gets the same data. Nobody else writes the store, so the test of the checksum passes and the game need not compute it. Now nothing reads a seed or shows it, and an input holds one for a share of at most $`Q_{\rm ct}2^{-512}`$. Theorem 10 of the lift applies, and the calls of the places themselves, which $`n`$ counts, pay for two equal seeds. The kind is stored, so each place reads two fixed parts of its stream, and these are two independent draws. $`\square`$

A seed 32 bytes long would cost $`\mathsf{N}(Q_{\rm ct}2^{-256})`$, 38 bits above the leading term. None of the theorems here deals with a place in a dealer's committee, and none reads the rows on the binding, other places and erasure, or goes further into the row on telling than the test of the kind. These rows back premises (E1) and (E2) of [the rule on old shares](adaptive-mobile.md#2-the-model). A place holds a fresh seed that no other place shares, is dedicated to one committee and never loads another place's record, as (E1) demands of its keys. The binding allows the erasure step to look up any record by name, that step brings the runs of the place to an end and erases the record before its other parts, and loaded copies last only as long as their run or step, in keeping with what (E2) demands of the seed. Shares, backups and swap pages fall outside these rows.<sup>sketch</sup>

The second option allows a resharing to take $`n_w`$ vectors of weights in place of 40. At $`n_w = 44`$ a sent point is 323,484 bytes and a list 924.<sup>[computed](../code/calc/graupel/strong_quantum.py)</sup>

**Table C.** More vectors. The steps are those of [section 8](../specs/graupel-keygen.md#8-resharing-seven-rounds) there.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| admission, old and new | $`n_w`$ | trusted | its operator, as a part of the word that tells the request, kept and spent with it, with no default; no message names it; refused outside 40 to 64 |
| | leave to run | trusted | at most $`2^{22}`$ resharings of a key over all counts, failed ones too |
| 1 | $`\mathit{tid}`$ | formed | above 40 under the label graupel/reshare-task- with $`n_w`$ in two decimal digits after it |
| 3, old | blinds | formed | $`n_w`$, each from draws of its own and by the law of the base |
| 3, old; 4, new | streams for points; for pads | formed | those of the base, read for all $`15{,}360 + n_w`$ values at each prime, the share first |
| 4, new | sent points | free | $`15{,}360 + n_w`$ values at each prime, under the pad; another count is refused |
| | weights | formed | $`n_w`$ vectors, in order from the one stream of the base |
| 6 | own list | formed | value $`k`$ reads vector $`k`$ and blind $`k`$, for each $`k \lt n_w`$ |
| | lists | tested | $`n_w`$ values from each new party, and another count is refused; R3, R4 and R5 on all values |
| 7 | handle | formed | the view and all values of all lists |
| coordinate | $`n_w`$ | trusted | its caller; no claim rests on it |
| read a key file | the count of the resharing that made the sharing | trusted | one count from the operators of $`T'`$ distinct new parties, and else 40, since the file does not show it |

**Proposition 5.** Theorems 2 and 3 hold if resharings follow Table C, with any counts. If each honest new party is told 44 or more in each resharing, Theorem 3 holds with $`2^{-261.5}`$ for $`2^{-237.7}`$, which lies 5.5 bits under the term for unlock strings.<sup>proof; [computed](../code/calc/graupel/strong_quantum.py)</sup>

*Proof.* An honest party deals or lists only after tags of all honest parties on its $`\mathit{rid}`$, which hashes $`\mathit{tid}`$. So short of a collision all honest parties that act under one $`\mathit{rid}`$ hold one count. The proof of Theorem 3(a) there reads each value of a list with a blind of its own from the least honest dealer, on a polynomial whose points are streams or travel under streams. It holds for each $`k \lt n_w`$. The shift costs $`n_w/40`$ times as much, $`2^{-46.73}`$ at 44 and $`2^{-46.19}`$ at 64, and the sum of shifts stays under $`2^{-39}`$. The chains of these blinds become ideal Gaussians at a factor under $`\exp(2^{-70.6})`$ ([Corollary 1 on chains](graupel-dealer.md#blinds-of-a-resharing)), which $`F_1`$ holds. The proof of claim (ii) reads the count only as an exponent, since R3 to R5 and the handle cover all values, and $`(133/8192)^{44} + 127 \cdot 2^{-352} \lt 2^{-261.5}`$.

*Free fields.* Only the sent points change. A false value moves the share or a blind of its receiver by a known amount, before the weights are fixed. It joins the known vectors in the first proof and the fixed values in the second. A run that is refused after its list has left counts toward $`Q_{\rm rs}`$, and an earlier refusal reads only tags and public forms. $`\square`$

Since $`\mathit{tid}`$ names the count, it is no form in the sense of the base's duty on forms. Lean and the code have 40 vectors. Neither option is treated for the forms with disputes, in turns or with robust resharing.

## 11. What dropped rules give away

[A toy](../code/calc/variants/quantum_graupel_inputs.py) of Tables B and C plays the moves of Table 3. In the toy, a host writes the *binding* of the base at the draw: kind, order and key, but not the form. It tests the binding's order and key at a telling, tests its key at a start and at a write, and erases by it. It also writes the note of the base before an upload, and operators confirm lines in the honest runs and in one play. The toy's opening key has 16 coefficients modulo $`17(2^{61} - 1)`$, and 2 and 6 vectors stand for 40 and 44. The engine and checks of key generation, the signature of a key file, hashes and the KEM are ideal. The PRF is ideal too, and each key generation gives the one key of the toy.

**Table 3.** Moves of the coordinator that work when the rules of their row are dropped.<sup>[measured](../code/calc/variants/quantum_graupel_inputs.py)</sup> *Key* means that the play named the opening key. *False* means that all honest new parties marked shares that do not open to it, with a corrupt dealer and a corrupt new party who tried 3,000 sets of weights. At this size the search beats 2 vectors under all rules and fails on 6. So the plays on false shares, apart from the one on the range, show that the further vectors test nothing; at true sizes the bound goes back from 44 vectors ($`2^{-261.5}`$) to 40 ($`2^{-237.7}`$). *Late* reads come after a key file or a give-up that should have ended what they show; in the plays on the tie the give-up is refused, since a share of a second committee stands there. Committees are 2 of 3, so one cheater is the most that the bound allows; the last committee is 3 of 4 where a row names the last threshold, and key generation is 2 of 4 in the plays on the tie and on giving up.

| Rule dropped | What showed |
|-|-|
| the own source; the length (2 bytes, $`2^{14}`$ tries on 15 places); the checksum (a seed of zeros) | key: the coordinator ran the place, with one cheater |
| one seed for one place | a stall on the same hosts; with the place in the input, key from late reads of two hosts under the last threshold, with two earlier cheaters |
| a new name for each draw | a stall, after a second leave to draw at two of three holders |
| the tie to one committee (by a second key generation at the order of the first, with the note by committee, as the specification words it, so that each committee has a note of its own; with the kind and the tests of the binding, by a resharing whose key file is kept back); its lasting through a restart (as in the first); public keys for other places | key, from late reads of two hosts under the last threshold, with one or two earlier cheaters |
| the binding at the draw (the key entered it at the telling); no key shown with no binding (draws were cut after the record) | key, from late reads of two hosts that were listed and never told, toward a holder that had not seen the file, with two cheaters |
| the tests of the binding | key, from late reads of two hosts whose places were drawn for a higher order or for another key, with no cheater |
| no other use of the seed (it served as the fresh string) | key, from five runs on one request, with one cheater |
| erasure on a key file; no seed beside stored secrets | key, from late reads of both uploaders and one more host, or of two hosts with two cheaters; for the erasure also as in the row on the binding at the draw, with hosts that were never told or that refused a first message |
| erasure with no load (a hole over the checksum) | key, from late reads of two hosts with two cheaters |
| erasure at giving up | key, from two such hosts and one live place |
| draws of its own for each blind; blind $`k`$ for value $`k`$ (none, or an earlier one again); pads on all values | key, for the coordinator alone in six failed runs; for the pads, alone at 2 of 3, and beside one cheater below $`T'`$ at 3 of 4, where the coordinator alone found nothing |
| the law of a blind (narrow) | key, by least squares on 24 failed runs |
| streams for all values; the count of a point (missing values read as zero) | key, with one cheater |
| the label, together with the one stream | key, from two honest parties at unlike counts and one cheater |
| the count from the operator; its range (all were told 0); new vectors; the count of a list; R3, R4 or R5 on all values; the handle | false: for the range, with no vector left; for the others, because the search beats the 2 vectors that are left |

The play on the tie by a resharing fails with any two of its three rules dropped. The tests of the binding also tell a place for a key generation from one for a resharing, since only the second is drawn with a key. The proofs read the cut (into two parts), the kind and the label. In the plays on the tie and on the tests of the binding, operators speak with no test of their own. With this power, a key that two committees list, and that is told only the later one, shows the key under all rules for hosts: in the toy, reads of two hosts under the last threshold (3 of 4) after its key file, toward a holder that had not seen the file, beside one earlier cheater, give the key. With the confirmation of the base the holder is never told and the play fails. The note before an upload stands under the name, as the last rows of Table B read the name as the place, and with it the plays by a second key generation fail with the tie (0 of 2) or its lasting (0 of 1) dropped.
