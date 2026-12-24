# Varve: secrecy of seeds against quantum queries

We prove that the seeds of [Varve](../specs/varve.md) stay hidden from an adversary that queries the hash in superposition. The condition is that at most $`f`$ parties are exposed in the session and fewer than $`T`$ are corrupt or have voted. The bound is linear in the IND-CCA advantage against ML-KEM and includes terms for the unforgeability of ML-DSA-65 and ML-DSA-87. The setting has one committee, fixed in advance. Section 7 extends the result to state reset or cloning, and section 8 to second committees. We reuse the model, lemmas and shift of [the classical proof](varve.md) and apply [the rules of the quantum lift](quantum-lift.md#4-the-rules).

The model is adaptive. A party may be corrupted at any time, even after it has erased a session. A process that is cloned, or whose memory is read later, counts as corrupted for as long as it holds state of the session. The adversary queries the hash, a random oracle, in superposition. Before the first query, the places of the committee and its honest long-term keys are fixed. With $`N_{\rm s} = 2^{20}`$ attempts and $`2^{44}`$ honest calls, at 17 of 25 and depth $`2^{40}`$, Theorem 1 reaches 179.4 bits. Theorem 2, which assumes that at most $`f`$ parties are ever corrupted, reaches 187.2 bits. The plateau of Theorem 1 is $`2^{-114}`$ and that of Theorem 2 is $`2^{-121}`$. At 67 of 100 Theorem 1 guarantees nothing (Table 1). These levels assume the heuristic, used in the models of [the margins](../security/margins.md), that an attacker's advantage grows at most linearly with its work.<sup>[estimated](../code/calc/security/varve-quantum-erasure.py)</sup>

## 1. The game

The model is that of [the classical proof](varve.md#1-model), for one committee of $`N`$ parties whose places and honest long-term keys are fixed before the first query. The adversary makes $`Q`$ queries to $`H`$ in superposition, in $`D`$ layers. Let $`n`$ count all classical calls of $`H`$, honest ones too, with one call for each test and each honest decapsulation. An *attempt* is one name $`\mathsf{sid}_0`$. $`N_{\rm s}`$ caps the attempts in which an honest process joins, and plans take their $`V`$ from $`N_V \le 2^{20}`$ values that are fixed ahead. Plans may have keyed views. Noted points, the ciphertexts of the rule on makers' keys, Split and Early below are those of steps 2 to 5 of the session. Forge, Equal and Collide cover all steps, and batches of keys run as they are.

**Runs and exposure.** By [the durable record of joins](../specs/varve.md#2-the-log-and-the-process), at most one process of a party posts a join in an attempt. We call it *joined*, and *live* while it holds state of the session: fresh bytes, seed, a session key, coins of ciphertexts, shared keys, short keys of files or points. The seed of signature coins, the phase seed and tail points are no such state. A *run* is a join list $`L`$ of an attempt, named $`\mathsf{sid}`$. A place of $`L`$ is *foreign* if it holds another join than that of the party's joined process. A party on $`L`$ is *exposed in the run* if its place is foreign, or if it is corrupted while its joined process is live. A process that is cloned, or whose memory is read later, counts as corrupted while live, and so does one at which a fault spoils $`\mathsf{Check}`$, as in [the classical proof](varve.md#2-four-lemmas).

**Values.** The challenger notes each point on which an honest process says good. When an honest process first passes step 6 under $`\mathsf{sid}`$, with base $`B`$ and posts $`\pi_i`$, let $`X_i(0)`$ come from the noted points of the $`f + 1`$ lowest processes on $`\pi_i`$ (0 if there are fewer), and put $`P(0) = \sum_{i \in B} L_i(0) X_i(0)`$ in each row. The run now *has values*, and the seed of $`(\mathsf{sid}, u)`$ is $`H(\mathsf{seed}; \mathsf{sid}, u, \text{head of } P(0))`$ in row $`\phi(u)`$.

**Tests.** The adversary may hand any table to any party and ask for its field. For a row $`\rho`$ of a run, $`V_\rho`$ holds the *voters*, the parties that were asked for a field of this row under a table, true or not, whose head names $`\mathsf{sid}`$ and passes their test of the join list (step 10). A view is *closed* while at most $`f`$ parties are exposed in its run, and corrupt parties and $`V_\rho`$ together number less than $`T`$. The adversary may test closed views of runs that have values. It gets the seed if $`b = 0`$ and fresh bytes if $`b = 1`$, the same at each repeat. The game ends with output 0 before a step that would open a tested view. With $`p_b`$ the chance of output 1, the advantage is $`\lvert p_0 - p_1 \rvert / 2`$.

The game asks nothing of the chain. If a party holds a root as final before more than $`f`$ long-term keys are read, an honest process signed this root, so its run has values. With at most $`f`$ exposed parties, passing fields then give another value than $`P(0)`$ only at the events that the proof of [part 1 of Theorem 2′](adaptive-seed.md#21-bounds-with-no-root) bounds by $`\epsilon_1`$.

**Early calls.** A classical call under the label `pad`, by the adversary or in an honest test of a field, is *early* if its address names an uncorrupted party outside $`V_\rho`$ of that $`\mathsf{sid}`$ and row. So an early test is a test of a made-up field. Let $`n_{\rm e} \le n`$ count the early calls, and let them come in $`D_{\rm e}`$ batches, each with inputs that are fixed together.

## 2. The theorems

A *case* is a pair $`W \subseteq R`$ of sets of parties with $`\lvert R \rvert \lt T`$ and $`\min(f, \lvert R \rvert) \le \lvert W \rvert \le 2f`$. Let $`M`$ count the cases and $`M_W`$ the sets $`W`$ with $`\lvert W \rvert \le 2f`$. Let $`E`$ sum $`(N - \lvert W \rvert)(N - \lvert W \rvert - 1)`$ over these sets, and $`F`$ sum $`(N - \lvert W \rvert)(N - \lvert R \rvert)`$ over the cases. The number $`a`$ is 1 but in section 7. Put $`N_{\rm p} = NN_{\rm s}a`$ and $`\epsilon_F = 3329^{-21}`$, take $`\epsilon_{\rm chain}`$ from [the quantum bounds](adaptive-seed.md#2-quantum-queries) in its form for seeds, and define

```math
\epsilon_{\rm b} = N \mathsf{Adv}^{\rm euf}_{65} + N_{\rm p} \mathsf{Adv}^{\rm euf}_{87} + 4N_{\rm p}^2 2^{-256} + NN_{\rm p}(a + 1)\epsilon_{\rm dec} + (N + 3) n N_{\rm s} a 2^{-256} + \epsilon_{\rm chain},
```
```math
\epsilon_{\rm halt} = \Big(\sqrt{\epsilon_{\rm b}} + 4\sqrt{DQ(N_{\rm s}a + 1)2^{-256}}\Big)^2, \qquad \beta(x) = \big(2\sqrt{DQ} + \sqrt{2n + x}\big)^2,
```
```math
\epsilon_{\rm key} = 8\min\big((\sqrt{DQ} + n_{\rm e})^2, (D + D_{\rm e})(Q + n_{\rm e})\big)2^{-256} .
```

Here $`\epsilon_{\rm dec}`$ bounds the chance that a fresh ML-KEM key does not decrypt a fresh ciphertext to its 32 bytes $`m`$, and $`\mathsf{Adv}^{\rm cca}`$ is the difference of the two chances of output 1. Advantages are those of quantum algorithms that run the game once, with a [private random function](quantum-lift.md#3-pointwise-reductions) for $`H`$, and the forgers also look up a list of read strings at each query. The signing games take coins from the caller, and [Lemma E′](resets-lift-short-keys.md#1-model-counts-and-terms) leads from them to stock unforgeability, that of unmodified FIPS 204.

**Theorem 1 (reads after erasure).**<sup>proof</sup> With $`\beta = \beta(N^2)`$, the advantage is at most

```math
\epsilon_{\rm halt} + \tfrac{1}{2}N_V\beta\epsilon_F + N_{\rm s}\Big((E + F)\mathsf{Adv}^{\rm cca} + (M_W + M)(N + 1)\beta 2^{-256} + M\epsilon_{\rm key}\Big).
```

If each party that is corrupted while its joined process is live counts among the $`f`$, on the list or off it, the four sums take only sets with $`\lvert W \rvert \le f`$.

**Theorem 2 (at most $`f`$ corruptions).**<sup>proof</sup> Let the game also end with output 0 before an $`(f+1)`$-th corruption. Let $`M_1`$ count the sets $`R`$ of at most $`f`$ parties, and let $`G_1`$ sum $`(N - \lvert R \rvert)(2N - 2\lvert R \rvert - 1)`$ over them. With $`\beta = \beta(N^2N_{\rm s})`$, the advantage is at most

```math
\epsilon_{\rm halt} + \tfrac{1}{2}N_V\beta\epsilon_F + N_{\rm s}G_1\mathsf{Adv}^{\rm cca} + M_1\big((2NN_{\rm s} + 1)\beta 2^{-256} + \epsilon_{\rm key}\big).
```

**Table 1.** Levels in bits at depths $`2^{40}`$ and $`2^{64}`$, in the models of [the margins](../security/margins.md), for $`N_{\rm s} = 2^{20}`$, any $`N_V`$ and $`2^{44}`$ honest calls at 25 parties. Each online-error row gives two readings. The first counts early calls among the calls and layers of the attacker. The second takes $`n_{\rm e} = n`$ and uses $`8(x + y)^2 \le 16x^2 + 16y^2`$. Both readings give the same levels. The plateau is the term for the honest work that the reductions run. Where the plateau reads $`2^{-125}`$ or $`2^{-121}`$, the ML-DSA-65 term dominates it.<sup>[estimated](../code/calc/security/varve-quantum-erasure.py)</sup>

| | 7 of 10 | 17 of 25 | 67 of 100 |
|-|-|-|-|
| $`\log_2 M`$, $`\log_2 (E + F)`$ | 13.8, 18.7 | 37.4, 44.7 | 156.1, 167.3 |
| Theorem 1 | 188.5; 180.9 | 179.4; 156.1 | void |
| online error | $`2^{-147}`$ or $`2^{-134}`$ | $`2^{-144}`$ or $`2^{-106}`$ | |
| plateau | $`2^{-125}`$; $`2^{-125}`$ | $`2^{-114}`$; $`2^{-100}`$ | |
| Theorem 2 | 188.5; 181.5 | 187.2; 170.9 | 122.2; 99.0 |
| online error | $`2^{-147}`$ | $`2^{-144}`$ or $`2^{-142}`$ | $`2^{-90}`$ or $`2^{-66}`$ |
| plateau | $`2^{-125}`$; $`2^{-125}`$ | $`2^{-121}`$; $`2^{-115}`$ | $`2^{-53}`$; $`2^{-35}`$ |
| Theorem 3, $`a = 1`$ | 188.5; 180.0 | 177.9; 154.6 | void |
| the same, at most $`f`$ corruptions | 188.5; 181.5 | 187.2; 169.8 | 121.1; 97.9 |
| Theorem 3, $`a = 2^5`$ | 188.5; 171.3 | 168.8; 145.6 | void |
| Theorem 4, on Theorem 1 | 188.5; 180.7 | 178.7; 155.1 | void |
| Theorem 4, on Theorem 2 | 188.5; 181.5 | 187.2; 170.5 | 122.0; 98.5 |

With 10 and 25 parties, Theorem 4 keeps the online errors and plateaus of the theorem it extends. Theorem 3, at 17 of 25, has an online error of $`2^{-144}`$ for $`a = 1`$ and $`2^{-135}`$ for $`a = 2^5`$ ($`2^{-107}`$ for both with $`n_{\rm e} = n`$). Its plateaus are $`2^{-112}`$ and $`2^{-99}`$ for $`a = 1`$, and $`2^{-103}`$ and $`2^{-90}`$ for $`a = 2^5`$. With $`a = 1`$ and at most $`f`$ corruptions, Theorem 3 has an online error of $`2^{-144}`$ or $`2^{-122}`$ and plateaus of $`2^{-121}`$ and $`2^{-114}`$ at 17 of 25, and $`2^{-89}`$ or $`2^{-46}`$ with $`2^{-51}`$ and $`2^{-34}`$ at 67 of 100. There Theorem 4 on Theorem 2 keeps its plateaus, with an online error of $`2^{-86}`$ or $`2^{-66}`$. All columns count $`2N^2`$ honest calls for each of $`2^{14}`$ views of an attempt, which is $`2^{41.6}`$ at 10 parties and $`2^{48.3}`$ at 100.<sup>[computed](../code/calc/terms/sums.py)</sup> The binding term of Theorem 1 at 17 of 25 is $`N_{\rm s}F\mathsf{Adv}^{\rm cca}`$. This term covers files sent to parties that did not deal.

Part 2 of [Theorem 2 on quantum queries](adaptive-seed.md#2-quantum-queries) holds with and without reads after erasure, under a root. For the shared keys in its step 1 take part 2 of [Theorem K1](adaptive-quantum-kem.md#1-the-setting-and-the-theorem), with each ciphertext as a cell. In the symbols of these files this puts $`2c_D\sqrt{N_{\rm ct}\mathsf{Adv}^{\rm cca}} + 8\sqrt{DN_{\rm ct}Q2^{-256}}`$ in place of the first term of $`\epsilon_{\rm hide}`$, and $`\epsilon_Q`$ holds the terms that add. The levels are then 94.3 and 87.6 at 17 of 25, and 90.3 and 81.6 at 67 of 100.<sup>[estimated](../code/calc/security/adaptive-erasure-seed.py)</sup> With the honest work charged, this is the smaller bound at 100 parties for all work, and at 25 parties from $`2^{155}`$ and $`2^{133}`$ at the two depths against Theorem 1 above, and from $`2^{162}`$ at depth $`2^{64}`$ against Theorem 2 above.<sup>[estimated](../code/calc/security/varve-quantum-erasure.py)</sup>

Section 3 stops the real game if one of a few events occurs. Sections 4 to 6 then study the attempts one at a time, splitting on the case of each. In the end, each secret is either used in the clear or never opened. Short keys are the exception: they are opened at votes.

## 3. The halted game

A process that has posted nothing has shown nothing, and honest calls do not change the oracle. So let a process draw its fresh bytes when it joins, or when its party is corrupted before that.

The *halted game* changes two things. Let a joined process make a ciphertext for a party under its honest key, in a dealing or a file. Where this party would later decapsulate these bytes under this key, it takes the maker's shared key. And the game ends with output 0 at the first of these events.

| Halt | Meaning |
|-|-|
| Forge | an honest party accepts a signature under the long-term key of an uncorrupted party, or under the session key of a joined process that was not corrupted while live, on a post that this key did not sign |
| Equal | two joined processes have an equal session key |
| Collide | two honest calls on different inputs give one 48-byte digest |
| Split | noted points under one post $`\pi_i`$ lie on no polynomial of degree $`f`$, at a place that is no blinding place |
| Early | a joined process makes a ciphertext for an honest receiver whose bytes were made for it or decapsulated by it before, under this key |

**Lemma 1 (halts).** For each $`b`$, the chance of output 1 in the halted game lies within $`\epsilon_{\rm halt}`$ of $`p_b`$.

*Proof.* The games agree until a halt or a failed decryption of such a ciphertext. We bound the chance of this event in the real game. Draw strings $`\omega_{j,t}`$ ahead, for the $`t`$-th join of party $`j`$. At the inputs of `kem`, `own` and `process` that hold $`\mathsf{sec}_j`$ let the oracle read tables of $`j`$, where the owner $`j`$ with the bytes $`\omega_{j,t}`$ is entered as $`t`$, and let honest code read these tables by index. This renames entries unless two strings are equal, in which case both games below end at once and count as the event. Now hide from the oracle all inputs with an unread $`\mathsf{sec}_j`$, and those with an unread $`\omega_{j,t}`$. The view does not depend on unread strings, so no program names a hidden input with chance above $`\varepsilon = (N_{\rm s} + 1)2^{-256}`$, and the rule [Hide](quantum-lift.md#52-hide-and-search) gives the root form $`(2\sqrt{DQ\varepsilon}, n\varepsilon)`$. Process seeds are now uniform draws by index. Do the same for the inputs of `draw` with owner $`j`$ and an unread seed of $`j`$. The root forms add, and equal strings take $`N_{\rm p}^2 2^{-256}`$ in each step.

In the new game session keys, listed keys and coins are fresh draws that no oracle reads until a corruption shows their seed. For Forge, plant a challenge key at one long-term key or joined process, and stop when it is shown. The signing games let the caller give the coins. Equal costs $`N_{\rm p}^2 2^{-256}`$, as in [the classical table](varve.md#1-model). A session key gets at most $`N - 1`$ such ciphertexts, and a listed key at most $`N`$ in an attempt, since a member outside $`D`$ makes a file for itself too. Each pair of a key and a rank meets fresh coins, which gives the term in $`\epsilon_{\rm dec}`$. If a ciphertext decrypts to its $`m`$, its bytes fix $`m`$, so it meets a given earlier string with chance $`2^{-256}`$. An honest call follows each encapsulation, $`n`$ counts decapsulations, and a key gets at most $`NN_{\rm s}`$ ciphertexts, so Early costs $`nNN_{\rm s}2^{-256}`$. Collide and Split cost $`\epsilon_{\rm chain}`$ by step 2 of [the proof of Theorem 2 there](adaptive-seed.md#2-quantum-queries), which fixes keys, tables and streams as data and hides nothing. $`\square`$

**Lemma 2 (one run).** In the halted game, each party that is exposed in a run whose list an honest process took is corrupt. At any time at most one run of an attempt has values and at most $`f`$ exposed parties.

*Proof.* An honest process tests each join of its list under the long-term key and $`\mathsf{sid}_0`$. So the party of a foreign place was corrupted before the process took the list. Let $`L`$ and $`L'`$ both have values, with exposed sets $`C`$ and $`C'`$ of at most $`f`$ parties. Their $`T`$ echoes share $`f + 1`$ places. A place outside $`C \cup C'`$ holds one joined process on both lists, which echoes under one $`\mathsf{sid}`$ only. So there are shared places $`i \in C' \setminus C`$ and $`j \in C \setminus C'`$. The joined process of $`i`$ took $`L`$ and was not corrupted while live, so the place of $`i`$ in $`L'`$ is foreign. In the same way the process of $`j`$ took $`L'`$, and the place of $`j`$ in $`L`$ is foreign. Then $`i`$ took $`L`$ before its corruption, which came before $`j`$ took $`L'`$, and $`j`$ took $`L'`$ before its corruption, which came before $`i`$ took $`L`$. This is a cycle in time. $`\square`$

[Lemmas 2 to 4 of the classical proof](varve.md#2-four-lemmas) read only these halts and the makers' keys. So they hold in the halted game for a run with at most $`f`$ exposed parties, and a tested run has met this bound from its start. All this holds in each game below, since each keeps the halts.

## 4. Attempts and cases

**World $`1'`$.** Draw a uniform $`\zeta_{\mathsf{sid}, V, \rho} \in \mathbb{F}^{21}`$ for each string $`\mathsf{sid}`$, each value $`V`$ and each row. In world $`1'`$ a test gets $`H(\mathsf{seed}; \mathsf{sid}, u, \zeta_{\mathsf{sid}, V, \phi(u)})`$, with the $`V`$ of the run. The index $`V`$ is needed, since the row of a view depends on the plan, and the points must be fixed before the first query. Let the oracle read a table of its own at each input $`(\mathsf{sid}, u, x)`$ in which $`x`$ is the value for $`\mathsf{sid}`$, some $`V`$ and the row of $`u`$ under this $`V`$, and let tests read these tables. An input lies in this set for a share $`N_V\epsilon_F`$ of all $`\zeta`$, and two values meet at a tested view for a share $`nN_V\epsilon_F`$. The rule [Never shown](quantum-lift.md#57-values-that-are-never-shown), in both directions, puts the halted worlds $`1'`$ and 1 within $`N_V\beta\epsilon_F`$.

**Hybrids.** Rank attempts by their first honest join. Hybrid $`k`$ answers tests on attempts of rank up to $`k`$ as world $`1'`$ does, and all others as world 0. So hybrids 0 and $`N_{\rm s}`$ are the halted worlds 0 and $`1'`$. Fix $`k`$, and call hybrids $`k - 1`$ and $`k`$ worlds A and B. They agree until attempt $`k`$ is tested, so only plays with such a test and output 1 count.

**Cases.** At the end of such a play let $`R`$ hold the corrupt parties. By Lemma 2 one list $`L^\ast`$ of attempt $`k`$ was tested, named $`\mathsf{sid}^\ast`$, with exposed set $`C \subseteq R`$. Let $`W_0`$ hold $`C`$ and the parties off $`L^\ast`$ that were corrupted while their joined process of this attempt was live. If $`W_0`$ has fewer than $`\min(f, \lvert R \rvert)`$ members, fill it up to this size with the lowest parties of $`R`$, and call the result $`W`$. A list leaves out at most $`f`$ parties and a tested view stayed closed, so $`(W, R)`$ is a case. Also $`\lvert W \cap L^\ast \rvert \le f`$, since $`W \cap L^\ast = C`$ or $`\lvert W \rvert \le f`$. The pair is read off the history, so the events $`\mathcal{E}_{W,R}`$ that name it are disjoint, and each game below can test them.

Let $`\mathcal{E}_W`$ join these events over $`R`$. The game $`G^W`$ outputs 0 before a corruption of a party outside $`W`$ whose joined process of attempt $`k`$ is live, before a test on a list of this attempt with a foreign place outside $`W`$ or with more than $`f`$ places in $`W`$, and at the end unless $`\mathcal{E}_W`$ holds. $`G^{W,R}`$ also outputs 0 before a corruption outside $`R`$, before $`R`$ and $`V_\rho`$ reach $`T`$ parties on a tested row, and at the end unless $`\mathcal{E}_{W,R}`$ holds. None of these rules acts on a play in its event. So the difference of A and B is the sum of the differences in the games $`G^W`$ ([Lemma P](adaptive-tools.md#2-partition-exact-and-ratio-steps-are-free)), and after any common change each $`G^W`$ splits into its games $`G^{W,R}`$.

The joined processes of attempt $`k`$ outside $`W`$ are *hidden*. A *hidden pair* $`(i, j)`$ is a hidden process $`i`$ whose list holds the join of a hidden process $`j \ne i`$ at place $`j`$. Its ciphertext never opens. Neither end is corrupted while live. And $`i`$ answers only a complaint on its own $`\pi_i`$ under the key at place $`j`$, which $`j`$ does not make: under $`\pi_i`$ it reads the true part, takes the key of $`i`$, the only maker of these bytes, and passes by linearity.

## 5. From secrets to tables

Steps 1 to 4 change $`G^W`$ and steps 5 to 7 change $`G^{W,R}`$, each in both worlds. All other attempts run as they are, on the tables that these steps bring.

| Step | Secret | Inputs that hold it | Share | Cost |
|-|-|-|-|-|
| 1 | fresh bytes $`\omega_j`$ of the hidden process of $`j \notin W`$ | `process`, owner $`j`$ | $`2^{-256}`$ | $`\beta 2^{-256}`$ |
| 2 | its process seed | `draw`, owner $`j`$ | $`2^{-256}`$ | $`\beta 2^{-256}`$ |
| 3 | shared key of a hidden pair $`(i, j)`$, turned into a uniform $`\omega_{ij}`$ | | | $`\mathsf{Adv}^{\rm cca}`$ for each pair |
| 4 | $`\omega_{ij}`$ | `stream`, receiver $`j`$ | $`(N - 1)2^{-256}`$ | $`(N - 1)\beta 2^{-256}`$ |
| 5 | $`\mathsf{sec}_j`$ for $`j \notin R`$ | `kem`, `own`, `process` | $`N2^{-512}`$ | $`\beta 2^{-256}`$ |
| 6 | shared key in the file of a hidden $`h`$ for $`j \notin R`$, turned into a uniform $`\omega'_{hj}`$ | | | $`\mathsf{Adv}^{\rm cca}`$ for each pair |
| 7 | $`\mathsf{own}_j`$ and $`\omega'_{hj}`$ for $`j \notin R`$ | `key`, party $`j`$, at place 0 and at other places | $`N2^{-256}`$ | $`N\beta 2^{-256}`$ |

**Steps 1, 2, 4, 5 and 7** use Never shown. The secrets of a step are uniform strings, drawn ahead by the index in the table and independent of all else. Let the oracle read a fresh table of the string at each input of the third column that holds it, whatever the other fields are, and let honest code read this table by the index. This renames entries, unless two strings meet that one input can hold, which we count as a hit. Hits have at most $`N^2/2`$ times the share of an input. The set is fixed before the play, since it names no $`\mathsf{sid}_0`$ or $`\mathsf{sid}`$. The game now reads tables and not strings: honest code puts each string only into these inputs, and no corruption, answer or vote shows it. In step 1 this holds also for $`j \in R \setminus W`$, whose corruption comes after the erasure or before a join, and so shows $`\mathsf{sec}_j`$ and other bytes at most. Honest calls on other strings belong to the player and count in $`n`$. The rule takes the tables out of the oracle's reach at $`\beta`$ times the share.

The adversary may repeat a ciphertext. A session key then reads it under another dealer, and a listed key at another helper's place, row or $`\mathsf{sid}`$, in any table. The sets of steps 4 and 7 hold these inputs too, which is why an input meets up to $`N`$ strings. Their entries are independent of those that the maker reads.

**Steps 3 and 6** change one ciphertext at a time. After step 2 the session keys and coins of hidden processes are fresh draws, and after step 5 so is the seed of $`\mathsf{ek}_j`$. The reduction for a pair puts the challenge key into the join of $`j`$, or lists it for $`j`$ from the start, and gives the challenge ciphertext and value to the maker if the pair forms. It needs neither the coins nor the decapsulation key, since the pair never opens and helpers show no coins. The receiver takes the maker's value on ciphertexts made for it, and the oracle of the IND-CCA game serves all others, in all attempts. Ciphertexts to a corrupt place that lists the same key are made on coins of the reduction. If the challenge ciphertext reaches the receiver before it is made, both hybrids agree from there on, since they halt at Early or never make it, so both may output 0 at once. Halts, values of runs and $`\mathcal{E}_{W,R}`$ read public data and honest points, which the reduction holds.

## 6. Short keys

Let $`\mathcal{J}`$ hold all addresses $`\alpha = (\mathsf{sid}, \rho, j, h)`$ with $`j \notin R`$, and $`h = 0`$ or $`h \notin W`$. After step 7 no oracle reads the short key at $`\alpha`$ under $`\mathsf{own}_j`$ if $`h = 0`$, or under $`\omega'_{hj}`$ if the hidden process $`h`$ acts under this $`\mathsf{sid}`$. These are distinct entries, and none under $`\omega'_{hj}`$ is read before its file is made. So draw a key $`k_\alpha`$ ahead for each $`\alpha \in \mathcal{J}`$ and use it as this short key. Let the oracle on `pad` read a *cell* at $`(\alpha, k_\alpha)`$, which holds the output up to its 247th accepted candidate. Accepted values are uniform and independent of the skipped candidates, and only they will move. (Cut outputs at a length that grows, for a finite set of cells.) We write $`G^{W,R}`$ as a *host* beside a *core*, the calling program and the game of the rule [Keys that open](quantum-lift.md#58-keys-that-open).

**The core.** Its secrets are the cells, all $`\zeta`$, and for each hidden $`i \notin R`$ its 36 blinding values, its part of the coin and its streams to hidden receivers. All else is fixed first and known to the host. The core takes these messages, the first four once for each process.

| Message | The host names | The core returns |
|-|-|-|
| take, for $`h \notin W`$ | $`\mathsf{sid}`$, a list that holds $`h`$, plan, foreign places | nothing; a foreign place outside $`W`$ *spoils* the run |
| deal, for $`i \notin R`$ | streams to receivers in $`W`$ or at foreign places; later the weights $`w_i`$ | all $`I_j`$, on the pads and masks in the cells at $`(\mathsf{sid}, \rho, i, 0)`$; later $`Z`$ |
| hold, for $`h \notin W`$ | $`D`$, with $`T`$ or more dealers; the point of $`h`$ for each dealer that has not dealt in the core under this $`\mathsf{sid}`$ | for $`j \notin D`$, $`\Phi_j(h) - x`$ and $`\Psi_j(h) - r`$ on the cell at $`(\mathsf{sid}, \rho, j, h)`$, or $`\Phi_j(h)`$ and $`\Psi_j(h)`$ if $`j \in R`$; the point of the coin; the tail of $`\Phi_0(h)`$; a named point of a dealer outside $`R`$ spoils the run |
| entries, for $`h \notin W`$ | a coin $`\Delta`$ | the points at $`h`$ of $`R_j + \Delta X_j`$, $`\Phi_j - X_j`$ and $`\Gamma_j`$; a second coin under one $`\mathsf{sid}`$ spoils the run |
| show | $`\mathsf{sid}`$, $`\rho`$, $`j`$ | keys and cells at all $`(\mathsf{sid}, \rho, j, \cdot) \in \mathcal{J}`$; $`j`$ joins $`V_\rho`$ of this $`\mathsf{sid}`$ |
| give | $`\mathsf{sid}`$ | all $`\zeta`$ of this $`\mathsf{sid}`$; this spoils the run |
| test | $`\mathsf{sid}^\ast`$, $`u`$; at the first test $`B^\ast`$, and $`X_i(0)`$ for $`i \in B^\ast \cap R`$ | the seed call on the head $`p_\rho`$ of $`P(0)`$ in world A, with $`X_i(0)`$ from the cell at $`(\mathsf{sid}^\ast, \rho, i, 0)`$ for $`i \notin R`$, and on $`\zeta_\rho`$ of this run in world B |

A test needs a run that was taken, is not spoiled and has at most $`f`$ places in $`W`$, and all tests name one run. The core *stops*, and returns and shows nothing from then on, at a message out of form, at two lists or plans under one $`\mathsf{sid}`$, at one that spoils the tested run, and at one after which $`R \cup V_\rho`$ would hold $`T`$ parties on a tested row. The player then outputs 0. All these rules read messages alone.

**Lemma 3 (host).** Host and core play $`G^{W,R}`$ after step 7, in both worlds, and only early calls are classical queries at addresses that are not shown.

*Proof.* The host holds all keys, coins, ciphertexts and other tables. It runs the processes in $`W`$, the dealings of $`R`$, the keys phase on the tails that it gets, and all other attempts, for whose dealings and files it sends *show* before a call at an address of $`\mathcal{J}`$, and for whose tests *give*. It forms digests, weights, signatures and slices from what the core returns, decodes, and tests all halts. Split needs no test on a dealing of the core, whose points are true. A hidden $`h`$ says good on a dealer of the core exactly if post and part arrive. On any other dealer the host runs $`\mathsf{Check}`$. It also answers all complaints, since on a dealer of the core they come from receivers whose streams it named. For a party $`j \notin R`$ that joins $`V_\rho`$ it sends *show*, and for a test of a supplied field, under any table, it sends none. It answers classical calls at shown addresses and outside $`\mathcal{J}`$ from its data, and passes each other query on by one call.

The core stops only where $`G^{W,R}`$ outputs 0. Outside Collide one $`\mathsf{sid}`$ has one list, plan and attempt, so no *give* and no *show* for another attempt names $`\mathsf{sid}^\ast`$, and $`V_\rho`$ outside $`R`$ is the same in core and game. On a list with no foreign place outside $`W`$, a hidden $`h`$ holds a point of $`i \notin R`$ only under a post that the process of $`i`$ signed under this $`\mathsf{sid}`$. By Lemmas 3 and 4 of the classical proof all hidden processes of a tested run decode one coin. A dealer $`i \in B^\ast \setminus R`$ has goods of $`f + 1`$ hidden processes on its own post, so the noted points are true and $`X_i(0)`$ is its pad. $`\square`$

**Lemma 4 (shift).** The worlds A and B of the core lie within $`2\epsilon_{\rm key}`$.

*Proof.* Cut each history at its stop. Call a set $`\Theta`$ of addresses safe if on each tested row $`S_\rho`$, which holds $`R`$, $`V_\rho`$ and the parties of $`\Theta`$ at $`(\mathsf{sid}^\ast, \rho)`$, has less than $`T`$ parties. The shown set is safe, subsets of safe sets are safe, and the family only shrinks. Fix a list of messages and a safe $`\Theta`$. With no test take the identity. Else let $`\Delta`$ be the coin named under $`\mathsf{sid}^\ast`$ (0 if none), and for each tested row put

```math
g(X) = (\zeta_\rho - p_\rho) \prod_{i \in S_\rho} (1 - X/i), \qquad \ell(X) = \prod_{h \in W \cap L^\ast} (1 - X/h),
```

with $`g`$ zero on the tail. For $`j \notin S_\rho`$ add $`g(j)`$ and $`-\Delta g(j)`$ to pad and mask at place 0, and these times $`\ell(h)`$ at each place $`h \notin W`$. The polynomials of each dealer $`i`$ of the core under $`\mathsf{sid}^\ast`$ are to gain $`\delta_i`$, which is $`g(i)\ell`$ on the pad and $`-\Delta g(i)\ell`$ on the mask of each tested row. So add $`-\mathsf{Hk}_{36}(w_i, \delta_i(0))`$ to its blinding values, and $`\delta_i(j)`$ with $`-\mathsf{Hk}_{36}(w_i, \delta_i(j))`$ to its stream to each hidden $`j`$ ($`w_i = 0`$ if none is named). Set $`\zeta_\rho`$ to $`p_\rho`$.

Since $`\deg \ell \le f`$ and $`\ell`$ vanishes at the receivers whose streams are named, all $`I_j`$ and $`Z`$ stay. Named points belong to dealers in $`R`$, where $`g = 0`$. Since $`\deg g \lt T`$, $`\sum_{i \in B} L_i(j)g(i) = g(j)`$ for each base $`B`$, so $`\Phi_j(h)`$ gains $`g(j)\ell(h)`$ and $`\Psi_j(h)`$ gains $`-\Delta g(j)\ell(h)`$, whatever $`D`$ the host names. Hence all answers to *hold* and *entries* stay. Cells that are shown or lie in $`\Theta`$ stay, since $`g`$ vanishes on $`S_\rho`$. The head of $`P(0)`$ gains $`g(0)`$ and turns into $`\zeta_\rho`$, so world A on the new secrets answers each test as world B on the old. $`S_\rho`$, $`\ell`$, $`\Delta`$ and $`w_i`$ read the messages and $`\Theta`$ alone, so the map is its own inverse.

A call on `pad` names one address and one key, so Theorem 11 of the lift gives $`16(\sqrt{DQ} + n_{\rm e})^2 2^{-256}`$. The player may also run a batch of early calls as one layer and a measurement, since the core keeps no record of them, which gives $`16(D + D_{\rm e})(Q + n_{\rm e})2^{-256}`$. $`\square`$

*Proof of Theorem 1.* Add the differences: $`2\epsilon_{\rm halt}`$ for the two worlds, $`N_V\beta\epsilon_F`$ for world $`1'`$, and for each $`k`$ steps 1 to 4 twice for each $`W`$, steps 5 to 7 twice and Lemma 4 once for each case. Step 3 has $`(N - \lvert W \rvert)(N - \lvert W \rvert - 1)`$ pairs and step 6 has $`(N - \lvert W \rvert)(N - \lvert R \rvert)`$. The advantage is half the sum. Under the stricter count $`\lvert W_0 \rvert \le f`$. $`\square`$

*Proof of Theorem 2.* Take no hybrid: A and B are the halted worlds 0 and $`1'`$. Split by the final set $`R`$ of corrupt parties and put $`W = R`$. The joined processes of all attempts outside $`R`$ are hidden, and by Lemma 2 each foreign place of a tested list lies in $`R`$. Step 5 comes first and replaces step 1, since two joined processes of a party have different $`\mathsf{sid}_0`$. Strings are indexed by the rank of the attempt too, so steps 2, 4 and 7 have $`N_{\rm s}`$ times their shares, with hits at $`N^2N_{\rm s}/2`$ times these, and steps 3 and 6 have $`N_{\rm s}`$ times their pairs. The core serves all attempts, and tests may name several runs. The map of Lemma 4 acts on each with its own $`g`$, $`\ell`$ and $`\Delta`$, on secrets that no other run reads. $`\square`$

## 7. State reset or cloning

Take [the game with these moves](resets-range-keys.md#6-varve), with its versions, twins and doubled parties. A party may now join more than once, and several runs of an attempt may have values, so exposure is counted by attempt. $`N_{\rm s}`$ caps the attempts in which an honest process starts. Let $`a`$ cap, for one party and attempt, the strings of bytes on which it starts, and also the pairs of a process seed and a name $`\mathsf{sid}`$ under which a version acts. For a tested attempt let $`W_0`$ hold each party that

- stands on a tested list with a join that no version made,
- is corrupted while some version holds state of the attempt, or
- is corrupted at any time, if the bytes of one of its starts in this attempt were supplied, are read, or first served at another party or attempt.

A view is closed while $`\lvert W_0 \rvert \le f`$, its run keeps the budget $`c + e \le N - 2f - 1`$ of Theorem 2 there, and corrupt parties and $`V_\rho`$ number less than $`T`$. Let $`M^\circ`$ count the cases with $`\lvert W \rvert = \min(f, \lvert R \rvert)`$.

**Theorem 3.**<sup>proof</sup> With $`\beta = \beta(N^2a^2)`$, the advantage is at most

```math
\epsilon_{\rm halt} + \tfrac{1}{2}N_V\beta\epsilon_F + N_{\rm s}M^\circ\Big(N^2(a^2 + a)\mathsf{Adv}^{\rm cca} + (Na^2 + 2Na + a + 1)\beta 2^{-256} + \epsilon_{\rm key}\Big).
```

If the game ends before an $`(f+1)`$-th corruption, only cases with $`W = R`$ occur, and $`M_1`$ stands for $`M^\circ`$.

*Proof.* *Halts.* Read *joined process* as the versions on one seed, *corrupted while live* as the first move that shows this seed or state of the session that comes from it (a corruption while a version on it holds such state, or $`\mathsf{sec}_j`$ beside supplied or read bytes), Equal for distinct seeds, and Early for the first making of a ciphertext. In Lemma 1 the first step is point 1 in [the proof of Theorem 5 there](resets-range-keys.md#quantum-queries), with the rule Hide, at $`\varepsilon = (N_{\rm s}a + 1)2^{-256}`$ and $`2N_{\rm p}^2 2^{-256}`$ for its faults. A coin names $`\mathsf{sid}`$, use and recipient, so up to the first halt it serves one key, twins repeat the ciphertext, and its first read takes the next rank of that key. Each of $`N_{\rm p}`$ session keys has under $`Na`$ ranks, and each listed key at most $`N_{\rm p}`$. Post and key fix the point of all twins, so $`\epsilon_{\rm chain}`$ stands. The first sentence of Lemma 2 stands, and the second is not used. Within the budget the proof of Theorem 2 there gives Lemmas 2 to 4 of the classical proof: one record and one coin for a tested run.

*Cases.* Rank attempts by their first honest start. Split at once by $`(W, R)`$, with $`W`$ filled up from $`W_0`$. Output 0 before a corruption outside $`R`$, before $`R`$ and $`V_\rho`$ reach $`T`$ parties on a tested row, and before each move that puts a party outside $`W`$ into $`W_0`$, where *is corrupted at any time* in the third item reads *lies in* $`R`$. All versions in attempt $`k`$ of parties outside $`W`$ are hidden. The steps come in the order 1, 5, 2, 3, 4, 6, 7.

*Seeds.* A party $`j \in R \setminus W`$ starts only on strings that are first drawn for it in this attempt and never read. Draw $`a`$ of them ahead. They may serve again at any party, so step 1 takes the inputs of all owners, at a share of $`Na2^{-256}`$, and a start on supplied bytes is a classical query. Step 5 hides the seeds of $`j \notin R`$ on any bytes. Number the seeds of a party in this attempt by first use, so that step 2 has a share of $`a2^{-256}`$.

*Ciphertexts.* Step 3 runs over $`Na`$ keys with $`Na`$ ranks each, and step 6 over $`N`$ keys with $`Na`$ ranks. An input of step 4 meets $`Na^2`$ strings at most, and one of step 7 $`Na`$. Hits have at most $`N^2a^2/2`$ times these shares. No version of a hidden $`j`$ complains under the one post of a hidden dealer.

*Core.* Under one $`\mathsf{sid}`$ one seed acts at a place. So blinding values, parts of the coin and streams are drawn ahead for each $`\mathsf{sid}`$ and place, as keys are for each address. Messages may repeat. A repeat of *deal* with other streams or weights spoils the run, and no twin makes one. *Hold* may name other sets $`D`$, which Lemma 4 allows. Tests may name several runs, as in Theorem 2. $`\square`$

## 8. Second committees

Let the $`N`$ parties of the tested committee also sit in any other committees, named at any time, at any places and under the same long-term keys, as in [Theorem 11.1](second-committees.md#11-varve-and-varve-keys). Let $`N_{\rm s}`$, $`N_{\rm p}`$, $`N_V`$, joined processes and tests be those of the tested committee, while $`Q`$, $`n`$ and $`n_{\rm e}`$ count all calls. A call is not early if an honest call on `run` has given its $`\mathsf{sid}`$ from the $`\mathsf{sid}_0`$ of another committee. At all other names the party number of an address is read as a place of the tested committee.

**Theorem 4.**<sup>proof</sup> Theorem 1 holds with $`M(Nf + 1)`$ for $`M(N + 1)`$, and Theorem 2 with $`N(f + 1)N_{\rm s} + 1`$ for $`2NN_{\rm s} + 1`$.

*Proof.* The host runs all other parties, and all sessions of other committees. Forge, Equal and Split concern processes of the tested committee, and so do the makers in Early and in the rule on makers' keys, while a receiver takes their keys wherever it reads under $`\mathsf{ek}_j`$. In Lemma 1 and in step 5 the sets for $`\mathsf{sec}_j`$ name no place, and processes of $`j`$ in other committees read the tables of $`j`$. In Lemma 1 both games also end if such a process draws a string $`\omega_{j,t}`$. This costs $`N_{\rm s}2^{-256}`$ for a start, which is a call in $`n`$ and no query of the player, so $`n\varepsilon`$ covers it. An owner or receiver in the sets of steps 1, 2 and 4 is a place of the tested committee, and only its processes hold these strings.

In step 7 a party may read its secrets at another place, so the party in an address does not tell whose secret an input holds. Index the strings of step 6 by helper and order of making, at most $`f`$ for each process, since $`\lvert D \rvert \ge T`$. An input then meets $`N`$ strings at place 0 and $`Nf`$ for each attempt at other places, and hits keep their bound, since $`f \le N`$. Entries of $`j`$ at an address with another party number belong to the host. Before a classical call under a name of another committee the host sends *show* for the number in its address, and outside Collide this name is never tested. A table that passes the test of step 10 in another committee names no run of the tested one, outside Collide. $`\square`$

## 9. Limits

- The proof depends on five rules of the protocol, apart from its tests:
  - the record of joins (section 3);
  - fresh bytes in the process seed (step 1);
  - a signing key that does not outlive the session (hidden pairs, Lemma 2);
  - the names in streams and addresses (steps 4 and 7);
  - the echo before the coin (Lemma 3).

  The caller of [the crate](../code/varve/README.md) is responsible for the record of joins, the wipe of fresh bytes and the drop of a process. Section 7 gives the cost of losing this record. With no fresh bytes, reading $`\mathsf{sec}_j`$ later rebuilds the process. The attacks for the other rules are in [Table 3 on adaptive corruption](adaptive-seed.md#3-attacks-and-the-rules-against-them) and [the classical proof](varve.md#4-secrecy), and some of them succeed only once more than one rule is dropped.
- Steps 5 to 7 hide long-term secrets from the outset, which is why the committee must be fixed before the first query. [Theorem 3 (c) on terms](varve-terms.md#6-quantum-queries) proves bounds of this kind on plans that have no keyed view, for a chain whose terms and their draws are named by then. Committees that are named later are still covered by [the bound under a root](second-committees.md#11-varve-and-varve-keys).
- The theorems are statements about runs. After more than $`f`$ long-term keys have been read, all later runs are exposed. With $`N = 3f + 1`$, those keys [can fork the chain toward lagging parties](varve-terms.md#7-which-reads-count-where).
- The factor $`M`$, which equals $`2^{56.4}`$ at 37 parties,<sup>[computed](../code/calc/security/varve-quantum-erasure.py)</sup> is the cost of a bound with no root. At the counts of Table 1, Theorem 1 gives 159.4 and 136.1 bits at 37 parties, with an online error of $`2^{-128}`$ or $`2^{-84}`$ and plateaus of $`2^{-93}`$ and $`2^{-78}`$. It falls below 128 bits from 56 parties at depth $`2^{40}`$ and from 42 at $`2^{64}`$. Its plateau passes 1 from 93 and 83 parties, and its second online error from 88. Theorem 2 falls below 128 bits from 94 and 70 parties, and at 128 parties it gives 96.3 and 74.0 bits, with an online error of $`2^{-64}`$ or $`2^{-40}`$ and plateaus of $`2^{-26}`$ and $`2^{-8}`$.<sup>[computed](../code/calc/terms/sums.py)</sup><sup>[estimated](../code/calc/security/varve-quantum-erasure.py)</sup> Whether a bound linear in $`\mathsf{Adv}^{\rm cca}`$ can avoid the split over sets of corrupt parties is open.
- A tested view never opens, while each seed that a chain uses does. Take an event that reads only the seeds of some views and what is known at a time when these are closed and their runs have values, such as a seed in a named set. A player that tests them then and decides the event, with its calls counted, puts the chance within twice the advantage of the chance for fresh bytes, beside $`\epsilon_1`$ of section 1 for the seed that the chain takes. An event on messages or calls after the opening, as in [premise (Seed) of the own-key timelock](own-key-timelock-runs.md#4-verdicts), is not covered and [keeps the root](own-key-timelock-runs.md#6-limits).
- This bound does not apply to messages sealed to [Varve keys](varve-keys.md). [Their quantum bound](adaptive-seed.md#2-quantum-queries) still has a root.

[Specification](../specs/varve.md) · [Classical proof](varve.md) · [Quantum lift](quantum-lift.md)
