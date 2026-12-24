# Pingo with helpers against quantum queries

Here we prove [Theorem 2 on helpers online](glaze-helpers-whole.md#4-the-theorems) for the form on seeds printed in [its specification](../specs/glaze-helped.md), against an adversary that queries the hash functions in superposition. The proof also treats three readings of the strong form, and adaptive corruption by a guess of the corrupt set. It draws on [Pingo's quantum proof](pingo-quantum.md) ("the quantum file"), whose letters, prices and steps 0 to 15 are reused unchanged, on [section 4 on counts](pingo-counts.md#4-quantum-queries), on [the theorem for the specified form](pingo-helpers-as-specified.md) ("the classical file") and on [sections 1 and 2 on approvals](pingo-helpers-notions.md#1-who-has-approved). Games and Lemmas 5 to 11 are taken from [Pingo's proof](pingo.md).

Compared with Pingo's quantum proof, helpers bring three changes. Seeds go to other groups, two names each hash one more set, and idle helpers send gates the way approvers do. A new argument is needed for one value. A holder outside the signer set approves with a key on the message; a [keeper](../specs/glaze-helped.md#1-overview) hides its opening under a hash of this key. The input of this hash names the content rather than the message. In the classical proof, reading the message from the log of calls tells which key a call tests, but queries in superposition leave no log. Hence we leave this hash in the view and hide nothing but the opening. An adversary that names the opening must nevertheless guess the key, up to the few keys with a common hash value. The loss is half a bit on terms that sit 22 bits below the search among challenges, and zero on keys that take no approval from outside.

With a quantum database in the solvers' hands, the core (the signature's own distribution) has the same loss as in the classical case. Without one, it loses a factor of 2 to 3 bits when every signer is active, between 19 and 38 bits when only $`f + 1`$ are, and 6 to 14 bits in between. Putting a database in a rare branch reduces this factor for most parameter sets (Table 3).

## 1. The game and the theorems

**The game** is that of [section 1 of the classical file](pingo-helpers-as-specified.md#1-the-theorem): one description under version 4, form 1 or 129, static corruption of at most $`f`$ holders, [layouts](pingo-code-forms.md#1-layouts) under the rules (L1) to (L4), traces in view and early ends. Parameter set, form, $`T_0`$ and lists are fixed before the game, as in [the file on keys](glaze-helpers-whole.md#1-the-keys). Two things change. The adversary makes $`Q`$ queries in $`D`$ layers, in [the model and with the counts of the quantum file](pingo-quantum.md#1-model-and-counts), so $`n \le 2^{104}`$ and $`8u \lt 1`$. And it picks the 32 bytes of Roots, Commit and Score.

The words *complete* (for the corrupt set), *holds*, *open* and *closed* are those of [section 1 on approvals](pingo-helpers-notions.md#1-who-has-approved). An open key has the form 1 and $`N \gt T`$, which only the three parameter sets on teams allow. The adversary wins with a valid signature under a certified key on a pair of context and message, or in [the wider win](pingo.md#game-10-and-the-end) on a string $`M'`$, that no complete content under this key holds.

**The prices** are those of the quantum file, with $`Z`$, $`c_0`$, $`\Lambda_{\rm s}`$, $`\eta_{\rm K}`$ and $`\mathsf{Adv}_{\rm K}`$ from Theorem 2 on helpers online, and three changes.
- The term $`\varepsilon_{\rm short} = (\sqrt{n} + 2\sqrt{DQ})^22^{-424}`$ is added to each bound.
- $`\mathsf{Adv}_{\rm EUF}`$ is against a signer of ML-DSA-87 that shows its rejected tries, which [Corollary 2 on such tries](signer-tries.md#2-the-theorem) bounds at these $`Q`$ and $`D`$.
- On an open key $`x_2 = 2\sqrt{8u}`$, and $`e_1`$ gains $`5n2^{-256} + 2^{-265}`$.

**Theorem 1 (static corruption).** At these prices, on each of the twenty parameter sets and for each form, $`T_0`$ and lists that (G0) admits, these bounds hold, with the same solvers.
- (a) [Theorem 1 of the quantum file](pingo-quantum.md#2-the-theorems), whose solvers for $`\mathsf{Adv}_{\rm K}`$ and ST hold a database. Its first line reads $`\Pr[\text{win}] \le \varepsilon_0 + \varepsilon_{\rm short} + (\sqrt{e_1 + RY} + x_1 + x_2 + x_{\rm pad})^2`$.
- (b) [Theorem 1 (a) with little or no database](pingo-quantum-database.md#3-static-corruption), for each table of far totals, $`X`$ and $`\beta`$, with a database in a branch of weight $`\mathsf{w} \le 0.28`$ or in none.
- (c) [Theorem 3 (a) and (b) on strong unforgeability](pingo-strong.md#2-the-theorems), for its wins in the readings O°, S° and A.

A signature needs $`T_0 - f`$ honest approvals of its context and message under this [kid](../specs/glaze-helped.md#4-the-key).<sup>[proof](#4-one-key)</sup>

**Corollary 2 (adaptive corruption).** Take [the adaptive game with approvers](pingo-helpers-notions.md#2-adaptive-corruption), and read the words of (c) at the last corrupt set. For a win on contents and for the wins of (c), each bound of Theorem 1, read at $`c = 0`$ and $`R = R_0`$, holds with the factor $`\sum_{j \le f}\binom{N}{j}`$. For a win on approvals, (a) and (b) hold with the factor $`\binom{N}{f}`$.<sup>proof</sup>

*Proof.* The static adversary in the proof of Theorem 2 there passes queries on and forms the traces of the parties that it runs, and $`n`$ counts its calls as it counted theirs. Both splits of the win read messages only. The event of equal digests that the second one excepts is among the stops of step 1. Each word of the wins and of O°, S° and A reads the guessed set, messages, and the states and calls of parties outside this set. So it has one value in both games, as in [the proof of Theorem 4 there](pingo-helpers-notions.md#3-strong-unforgeability). $`\square`$

**The code.** By [Corollary 2 (a) of the classical file](pingo-helpers-as-specified.md#5-the-code) the texts in Lean, read with the oracles, are honest parties of this game too, since its proof reads the parties alone. By (b) a build of [the crate](../code/glaze/helped/README.md) gives their replies at cSHAKE256 and SHAKE, on any bytes, under the premises named there.

## 2. Keys and names

Steps 3 and 4 use the order of [the proof of Theorem 3 on counts](pingo-counts.md#4-quantum-queries), which admits chosen bytes. Its four uses of [Hide](quantum-lift.md#52-hide-and-search), on the lists of this form, appear in Table 1.

| Level | Labels | Hidden strings, by class | Chance for 64 bytes of an input |
|-|-|-|-|
| 1 | pad, tag, same; root; coin, toss; commit of key generation; fresh | keys of ML-KEM, by ciphertext; seeds of listed groups that miss $`C`$, by group; coins; sd; the bytes of Name | $`2R_02^{-256}`$ |
| 2 | piece, noise, mask, fraction, sigma, same | roots that hold such a seed, by their group of 1 to $`g`$ parties | $`n\delta_0`$ |
| 3 | streams under seeds, draw, helped-approval | $`\sigma_G`$ for $`G \cap C = \emptyset`$, by $`G`$ | $`R2^{-256}`$ |
| 4 | leaf, commit, cover, sample, round, turn, lock | salts, sd, gates, strings of 64 bytes, the values Tau and Xi | $`1/P`$, or $`8 \cdot 2^{-256}`$ on an open key |

**Table 1.** The levels. The first three give $`x_1`$ and the last gives $`x_2`$.

**Lemma 1 (keys).** Take a description that passes (G0), in the form 1 or 129 or in [the form 2](../specs/glaze-helped-dealt.md), and signing code that reads a store as [Lemma K](pingo-keys.md#3-the-model-and-the-lemma) allows and names the group of each seed in the input that holds it.
- (a) The caller's choices, the added public tests, early ends and the bounds on SampleInBall and ExpandA cost $`\varepsilon_{\rm short}`$, and steps 0 to 2 hold at their prices.
- (b) Levels 1 to 3 hold at their prices. After them [the lemma on views](pingo-keys.md#4-proof-views-seeds-and-order), K1 and K3 hold for each certified key.
- (c) Steps 5 and 6 hold on the labels coin and commit of key generation, also with [coins by Small range](pingo-quantum-database.md#3-static-corruption), at $`x_{\rm sr}`$ and $`2^{-1000}`$.
- (d) In step 8 the matrix is set at the mass $`2^{-256}`$, steps 3 to 6 of Lemma K hold on hidden cells with traces in view, which gives K2, K4 to K6 and K8, and each record has mass under $`2^{-4{,}800}`$ at $`\tau_{\rm K}`$.
- (e) K7 holds for the key and for its honest part, by pointwise solvers.<sup>proof; figures [computed](../code/calc/variants/helped_quantum.py)</sup>

*Proof.* (a) The adversary $`\mathcal{B}`$ of [Lemma 1 (a) in the classical file](pingo-helpers-as-specified.md#2-first-hops) passes queries on, and its calls take the place of honest calls in $`n`$. [The paragraph on bounded samplers](pingo-code-forms.md#1-layouts) then removes the bounds at $`\varepsilon_{\rm short}`$. Step 0 asks that kind and index serve one value each, and the index of a held seed fits its four bytes. If the bytes of runs never repeat, its stop at equal bytes is never met. Step 2 reads no list of groups.

In step 1 the 16 bytes that are fixed first may depend on the oracle. Behind each of their $`2^{128}`$ values lie $`2^{384}`$ inputs under fresh, of which each output takes $`2^{128}`$ in the mean. By Chernoff's bound none takes over $`1 + 2^{-50}`$ times as many, off a chance under $`2^{-10^8}`$. So equal bytes of two runs still cost $`Q_n^22^{-256.9}`$.

(b) An input under fresh holds the bytes of a run with chance $`Q_n2^{-384} \le 2^{-320}`$. An input under root names its group, which fixes the place of each listed group's seed, and 64 bytes hold two seeds at most. So the chance at level 1 does not read the number of seeds. A dealer holds its seed, so [the paragraph on seeds in boxes](pingo-quantum.md#paid-once-for-all-keys) stands.

Let a run of $`j`$ pass (G4), and take a listed group that holds $`j`$, misses $`C`$ and has another dealer $`d`$. At $`d`$ the root of $`\lbrace j, d\rbrace`$ holds this seed, so it is a symbol. The test toward $`d`$ passes only on the cell that $`d`$ sent, so $`j`$ holds the same root and seed. Since $`g \le N - f`$, each group of at most $`g`$ honest parties lies in a listed group that misses $`C`$. Hence its root is a symbol at $`j`$ if it holds $`j`$. As $`g \ge 2`$, this covers the pair of $`j`$ and any honest $`l`$, and the test toward $`l`$ gives both the same root. One root may serve a piece, a noise, masks and a seed, each in a table of its label.

Equal seeds of the listed groups, 5,200,300 at most, cost under $`R_0^22^{-234.6}`$, and equal strings of 48 bytes under fresh cost $`Q_n^22^{-385} \le 2^{-257}`$. Both fit into the term $`R_0^22^{-233}`$ of $`e_1`$. Equal seeds $`\sigma_G`$ of one class cost $`Rn2^{-256}`$ as in Theorem 3 on counts, for any number of groups.

(c) These steps read names and places, $`N \le 25`$, and no length of a pad.

(d) The input of toss holds a coin that is exposed at the numbering. Step 3 of Lemma K costs the term $`N^2\delta_0`$ of $`\varepsilon_{\rm chk}^\circ`$, since an honest com is a uniform value of its name. Steps 4 to 6, as [the classical lemma on these keys](glaze-helpers-whole.md#2-the-lemma-on-keys) reads them, set cells under hidden roots and under an unexposed sd, and step 6 reads the corrupt openings off the one list and the table of Small range. So they are exact, and [Lemma 3 of the classical file](pingo-helpers-as-specified.md#3-keys) gives the traces as functions of messages, private cells and places. All kinds open masked sums. Fix $`\mathbf{F}'`$, $`\mathbf{I}'`$, all other draws and the first part of one hidden piece. Then the record fixes its second part modulo $`q`$. On stock pieces these 1,536 values are uniform on nine integers, whatever places were refused, which gives $`9^{-1536}`$. On Gaussian pieces the deviation lies between 418 and 3,250 steps, so for exact draws a class modulo $`q`$ has mass under $`2^{-10}`$. By K8 a record with no failed draw then has mass under $`e^{\Lambda_{\rm K}}2^{-15{,}359}`$, and a failed draw leaves the list of step 8 empty.

(e) The reduction for K7 in that lemma plants $`\mathbf{A}`$, acts at $`\tau_{\rm K}`$ on draws of the game, and asks only that $`\mathbf{F}'`$ and $`\mathbf{I}'`$ are fixed before the hidden draws. No root behind a hidden draw is ever exposed, so it sets no cell under piece or noise. On stock pieces the honest part has no fraction, and corrupt openings shift $`\mathbf{t}_h`$ by a known vector. $`\square`$

**Names.** Step 1 logs helped-content in place of content. The name pid hashes kid, $`S`$ and $`A`$, and ct hashes tr, $`b`$, $`\mu`$ and $`V`$. So honest parties that hold one pid, lst, tr, ct or vw hold one key, signer set and list of places, turns and keepers, and those that hold one ct or vw also hold one $`\mu`$ and $`V`$. This is what levels 3 and 4 read of a name.

## 3. Approval keys

After level 3 the approval key of an honest $`j`$ for an honest $`i`$ on $`\mu`$ is a private cell. It *waits* while the keeper $`i`$ has read it and $`j`$ has not sent it, and once sent it is a plain string. A gate, of an approver or of a helper, has the class $`(\mathsf{ct}, j, i)`$, which an input under cover names. An approval key has no such class: the input names no $`\mu`$, and one key serves the covers of all contents on its $`\mu`$. The class $`(j, i)`$ would hold all waiting keys of the pair, up to $`2^{72}`$, and its price $`4DQ2^{72 - 256}`$ is void from $`DQ = 2^{182}`$ on.

So level 4 lists no approval key and takes two rules. Let $`\mathsf{B}`$ be the base table under cover, and call its cells at one $`(\mathsf{ct}, j, i)`$ a *row*. Before the level, stop if nine strings of 32 bytes give one cover in some row. In the second game of the level, a keeper reads the cover on a waiting key from $`\mathsf{B}`$.

**Lemma 2 (approval keys).** (a) The stop costs under $`2^{-265}`$. (b) Short of it, the bound of Hide holds for level 4 at $`\varepsilon = 8 \cdot 2^{-256}`$. On a closed key no key waits, and it holds at $`1/P`$ with no stop.<sup>proof; (a) [computed](../code/calc/variants/helped_quantum.py)</sup>

*Proof.* (a) There are at most $`600 \cdot 2^{512}`$ rows and $`2^{2304}/9!`$ choices of nine strings, and these share 48 bytes with chance $`2^{-3072}`$.

(b) While a key waits, honest code holds a symbol for it and the game makes the keeper's call, so the player sees neither the key nor its cover. In the first game this call reads the oracle, which differs from $`\mathsf{B}`$ in this row at the listed gate alone. We follow the proof of [Lemma 2 on the rules](pingo-default-quantum.md#2-three-lemmas-on-the-rules), and also end a branch at such a call if its key is this gate. Up to an end the two codes agree, and that proof reads of ended branches only their weight in the second game. There $`j`$ lies outside the one set $`S`$ of ct, so nothing reads this gate. It is independent of the key, and the call adds $`2^{-256}`$ to the weight. These calls count in $`n`$. By the proof of Lemma 1 there it remains to bound, in the second game, the chance that an input of the player lies in the hidden set, given all that the player has seen, $`\mathsf{B}`$ included.

Salts, gates, strings of 64 bytes, Tau and Xi keep their chances, since the changes that keep the view for them touch no reply to Reveal. Take the sd of a state that has not opened. Before the state binds, it stands in addresses only. After that the state is a keeper's. If the gate of an honest idle signer is missing, the cover under it is a private cell that enters this reply alone, and sd is uniform.

Otherwise some key $`x`$ of an honest $`j \in V \setminus S`$ waits. Number the states of $`i`$ whose replies hold a cover on $`x`$, with contents $`\mathsf{ct}_k`$. None of them has opened. Fix the view and all hidden values but $`x`$ and the strings $`\mathsf{sd}_k`$ of these states. Both enter these replies and nothing else: a string sd stands in addresses as a symbol and no place in a stream follows from it, by (L2), and a keeper tests no approval key and shows none in its trace. For each $`x`$ exactly one list of strings gives the replies that were sent, namely $`\mathsf{sd}_k = y_k \oplus \mathsf{B}(\mathsf{ct}_k, j, i, x)`$ for fixed $`y_k`$. So $`x`$ is uniform, and a given string is $`\mathsf{sd}_k`$ for at most eight of its values.

On a closed key (A2) or $`N = T`$ keeps $`V`$ inside $`S`$. $`\square`$

So level 4 gives $`x_2`$, and its ended branches cost $`8n2^{-256}`$ where $`e_1`$ holds $`3n2^{-256}`$. After the level we drop the stop, and no later rule acts on cover.

**The other steps that are paid once.** In the real game [Lemma 2 of the classical file](pingo-helpers-as-specified.md#3-keys) and [Theorem 5 on the code's forms](pingo-code-forms.md#5-twist-and-matrix-in-doubles) replace functions by equal ones. [Lemma 3 on counts](pingo-counts.md#4-quantum-queries) lists what each hidden string meets in a trace. Helpers add tests on public values, gates and approval keys as sent values, and places of stock pieces, so each level keeps the traces. In step 4 a run reads one toss and the signers of a block read at most $`T(T + 1)(f + 1) \le 2{,}754`$ field values, each $`19 \cdot 2^{-255}`$ off uniform, so the terms $`Q_n2^{-250} + RQ_s2^{-239}`$ stand.

After level 4 each stream under draw, sample and round is read by its own step alone, which is (P3). The proof of [Lemma 4 (a) of the classical file](pingo-helpers-as-specified.md#4-signing) gives it one list of regular inputs on each derived key, so [the hop for layouts](pingo-code-forms.md#1-layouts) puts the printed programs in their place. Steps 5 and 6 stand in signing, where ct hashes no string sd. A supplied sd of a state that has not opened meets a base cell, and step 5 makes its test fail. So [Lemma W2](pingo-wider-check.md#21-helpers) holds with no further stop: a content completes when the last state of $`H`$ opens on it, and each completion is sound.

## 4. One key

| Step | What it reads | Here |
|-|-|-|
| 7 | the cheaters of a block | pid fixes them by $`S`$ and $`A`$, and $`\ell`$ stands |
| 8 | masses; the list $`\Sigma`$ | Lemma 1 (d); $`\Sigma`$ lists the groups of 1, 2 and $`T - f`$ holders |
| 9 | heads, witnesses and their sizes | the parameter set and its lists are fixed before the game; a point under pool fixes $`S`$, $`A`$ and the places; a point under helped-content names tr as its one head and holds $`V`$ as data; an attempt has under $`2^{11}`$ products, so the engine has nine levels at most; no witness reads the tables under helped-approval and cover, which are data |
| 10 | the true tr | a private cell, by level 4 |
| 11 | Theorem C, Games 3 to 6 | the table in the proof of Theorem 2 on helpers online, with tallies by [Lemma 4 (b) of the classical file](pingo-helpers-as-specified.md#4-signing) |
| 12 | completions | each is sound, and lies on the true tr of a live name by Lemma 5 (b), since all signers bind |
| 13, 14 | Lemmas 10 and 11; 64 heavy draws | [the constants of these sets](glaze-helpers-whole.md#3-the-rows) |
| 15 | K7; the $`\mu`$ of a set point | Lemma 1 (e); below |

**Table 2.** Steps 7 to 15.

*Part (a).* Two rows need more. In Game 6 a keeper sends 48 uniform bytes, a waiting key is drawn when $`j`$ sends it, and sd is the reply less the covers when the state opens. This is exact, since after level 4 nothing reads sd or the key earlier. The covers on approval keys are then calls on plain strings. One approval can open states and complete contents in several blocks, and the game takes them in order, each with its own $`l_\ast`$.

In step 15 a set point of SHAKE256 begins with the $`\mu`$ of a complete content, which is not the forged one in either win. By [the lemma on approvers](pingo-helpers-notions.md#1-who-has-approved), whose event of equal digests step 1 stops, $`T_0 - f \ge 1`$ honest members of $`V`$ have approved this content's pair and formed $`\mu`$ by an honest call. So it is not the hash of a key either, and the last claim of the theorem follows. A helper takes any $`\mu`$, and on a content that never completes its calls are passed on to the oracle.

*Part (b).* We follow [the proof there](pingo-quantum-database.md#3-static-corruption). Lemma 1 (c) and (e) give its steps on coins and on the honest part. Its lemma on the factor reads Lemmas 8 to 11 and three premises. These sets have $`n_E \le 17`$ and a room of 7.44 nats. The two writes of step 8 are undone at masses of at most $`\delta_0`$, by the proof of Lemma 1 (d) for exact draws. An approval key holds kid in its address too. For an honest pair it is a private cell, and else a call on a plain seed, so neither write touches it.

*Part (c).* [The proof there](pingo-strong.md#4-proof-for-quantum-queries) reads steps 0 to 12, sound completions and two facts on contents. If a valid signature on $`M'`$ has its point among the inputs of an attempt at a completion, this content has the $`\mu`$ of $`M'`$ and so holds it. And in a block with a complete content no honest signer scores before the completion, by Lemma W2 (b). The rounds and factors read $`n_E`$, $`e_{\rm s}`$ and the counts only, and the solver for MSIS holds all secrets. $`\square`$

## 5. Numbers

**The cap on $`n`$ covers the honest calls.** In the worst layout a signer makes at most $`2^{19.9}`$ calls for an attempt, and all pools at the caps stay under $`2^{100.7}`$. A run of key generation with a Load and a derivation for a signer set makes under $`2^{19}`$ calls where $`N = T`$. On twelve teams among 25 it makes $`2^{24.2}`$ at the least level and $`2^{26.9}`$ on the dearest lists, most of them for roots. An approval from outside costs less, apart from its message. So $`2^{72}`$ such steps keep the sum under $`2^{101}`$.<sup>[computed](../code/calc/variants/helped_quantum.py)</sup>

**The terms in queries** sum to $`261u`$ on a closed key and $`360u`$ on an open one, in (a) and (b), for one run of key generation. At $`Q = 2^{128}`$ and $`D = 2^{64}`$ these are $`2^{-55.9}`$ and $`2^{-55.5}`$, beside $`2^{-33}`$ for the search among challenges that ST holds. The tries of the signer add about $`12Nu`$, which gives $`2^{-55.6}`$ among five holders and $`2^{-54.6}`$ on an open key among 25. With ML-KEM priced by a search for 32 bytes the sums are $`2^{-55.3}`$ and $`2^{-52.4}`$.<sup>[computed](../code/calc/variants/helped_quantum.py)</sup>

| Key | $`f + 1`$ of $`N`$; $`T'`$ | $`\mathsf{w} = 2^{-39}`$; $`2^{-63}`$ | no database | the same, errors of $`2^{-64}`$ | one bit: times the attempts |
|-|-|-|-|-|-|
| ramp | 5 of 9; 9 | 0.4; 0.9 | 2.3 | 0.8 | 1.07 |
| ramp | 7 of 13; 13 | 0.3; 0.9 | 2.5 | 0.8 | 1.11 |
| ramp | 9 of 17; 17 | 0.4; 1.0 | 2.7 | 0.9 | 1.14 |
| ramp | 5 of 9; 7 | 1.2; 3.9 | 7.2 | 2.8 | 1.31 |
| ramp | 6 of 11; 9 | 1.0; 3.2 | 6.3 | 2.3 | 1.30 |
| teams | 5 of 25; 6 | 4.0; 9.7 | 14.0 | 6.1 | 1.42 |
| teams | 7 of 19; 9 | 3.8; 9.5 | 13.4 | 6.0 | 1.52 |
| teams | 9 of 25; 12 | 4.2; 10.1 | 14.0 | 6.4 | 1.65 |
| ramp, both triangles | 3 of 5; 3 | 5.4; 14.4 | 18.8 | 8.5 | 1.45 to 1.65 |
| ramp, both triangles | 4 of 7; 4 | 10.1; 19.9 | 22.9 | 11.2 | 1.65 to 1.95 |
| ramp, both triangles | 5 of 9; 5 | 17.0; 28.1 | 28.6 | 15.7 | 1.90 to 2.39 |
| triangle | 6 of 11; 6 | 22.4; 33.7 | 33.4 | 18.6 | 2.25 |
| both triangles | 7 of 13; 7 | 28.4; 40.2 | 37.7 | 22.0 | 2.59; 3.67 |

**Table 3.** $`\log_2X`$ in part (b), rounded up and the largest over the keys of a line, in place of the tilt's 0.24 to 0.38 bit. The errors $`\varepsilon_X`$ and $`\varepsilon_{\rm far}`$ are $`2^{-94}`$ each, up to $`e_\ast \lt 1.002`$, or sum to $`2^{-64}`$. The last column is for the least level at which $`\log_2X \le 1`$ with no database.<sup>[computed](../code/calc/variants/helped_quantum.py)</sup>

The factor grows as honest scores become scarce compared with those of cheaters. At $`T' = f + 1`$, a single honest score faces $`f`$. On these rows, from six active signers on, the form with no database is cheaper at the second weight. Under the three premises, part (b) extends to a higher level and a longer chain, for a build whose test (G0) admits them. The pairs of the last column, with chains of 13 to 21, are listed by the script.

| Key; $`f + 1`$ of $`N`$; $`T'`$ | (b), the cheaper form | (b), no database | the same at one bit | (a), free database | plateau of the cheaper form |
|-|-|-|-|-|-|
| ramp; 5 of 9; 7 | +0.1; −3.8 | −5.8; −7.1 | +0.3; −0.9 | +1.0; −0.2 | $`2^{-77}`$; $`2^{-74}`$ |
| teams; 9 of 25; 12 | −3.0; −10.1 | −12.7; −13.9 | +0.3; −0.9 | +0.9; −0.3 | $`2^{-74}`$; $`2^{-68}`$ |
| stock triangle; 7 of 13; 7 | −28.5; −37.8 | −37.8; −37.8 | −1.2; −1.2 | −0.5; −0.5 | $`2^{-48}`$; $`2^{-39}`$ |

**Table 4.** Margins in bits beside a stock key at the depths $`2^{40}`$ and $`2^{64}`$, for one run of key generation, by the programs and prices of [the margins](../security/margins.md#quantum-queries), rounded to nearest. The rare branch is charged as a circuit. Limit 2 explains the last column, and the script prints all twenty sets.<sup>[estimated](../code/calc/variants/helped_quantum.py)</sup>

## 6. Rules and limits

Level 4 puts a symbol in place of each salt, sd and string of 64 bytes until that value is exposed, and no place in a stream can follow from a symbol. That is why [section 10 of the specification](../specs/glaze-helped.md#10-test-vectors) requires rule (L2) of each build, and [the crate follows it](pingo-helpers-as-specified.md#5-the-code). The paragraph on names and Lemma 2 depend on $`V`$ in ct, a cover for each approver outside $`S`$, and $`\mu`$ and both ends in an approval key. For each of these, [Table 2 on helpers](pingo-wider-check.md#6-rules-attacks-and-limits) shows the moves that pass without it.

The bounds have the following limits.

1. The factor is a loss in the proof, and no attack that exploits it is known to us. It can exceed the reserve of a stock key, which lies [10.8 and 32.9 bits over NIST's line for category 3](../security/margins.md#quantum-queries) at the two depths of Table 4. At $`T' = f + 1`$ the cheaper form of part (b) falls under this line from five active signers on at depth $`2^{40}`$, and from six on at $`2^{64}`$. With no database fifteen of the twenty sets fall under it at the smaller depth: all twelve with $`T' = f + 1`$ and the three on teams. The guess of Corollary 2 comes on top, and from 17 holders on it alone takes part (a) under the line at the smaller depth.<sup>[estimated](../code/calc/variants/helped_quantum.py)</sup> At $`Q = 2^{128}`$ and $`D = 2^{64}`$ the margins [price the search](counted-premises.md#5-searches-and-calls) that ST holds at $`2^{-31.3}`$. On the triangles with six and seven active signers the factor times this price exceeds 1 at the second weight and with no database. With no database and errors of $`2^{-64}`$ the factor is smaller, and the product lies between $`2^{-12.8}`$ and $`2^{-9.3}`$.<sup>[computed](../code/calc/terms/pingo_helpers.py)</sup> Its figures are double-precision sums, with scores shifted outward by the largest dither. The higher levels are not specified, and (G0) rejects them.
2. The factor also interacts with [the work a solver does itself](../security/margins.md#the-work-of-the-reductions). At its cap the pick loop makes $`2^{25}Q_a`$ calls, that is, $`2^{115}`$ gates. Charged on MLWE, this yields a plateau below which a bound is vacuous. In part (a) with a free database the plateau sits around $`2^{-77}`$, and the cheaper form of part (b) raises it by up to 28 and 37 bits at the two depths respectively (Table 4). On ST at the larger depth it is as much as 3 bits higher, and the calls of honest parties contribute up to 4 bits on the largest sets.<sup>[estimated](../code/calc/variants/helped_quantum.py)</sup>
3. A database adds running time. Implemented as [a circuit](quantum-database.md#7-what-a-solver-pays), it needs gates per query and layer, plus $`2^{32}`$ to $`2^{34}`$ gates once per honest call under its labels. Every solver maintains [lists and private functions](pingo-quantum.md#7-what-the-solvers-cost).
4. The model has one description, no state reset or cloning, 48 uniform and unseen bytes at Name, and ST with FIPS 204's two hash calls. [Another file](pingo-helpers-committees.md#1-the-game-and-the-theorems) extends parts (a) and (b) to several descriptions on one seed. Adaptive corruption costs [the guess](pingo-helpers-notions.md#2-adaptive-corruption): 3.3 to 20.0 bits on approvals and 4.0 to 20.8 on contents. [The limits on approvals from outside](pingo-helpers-notions.md#5-the-specified-forms-and-limits) apply to part (c) in the same way as for classical queries.
