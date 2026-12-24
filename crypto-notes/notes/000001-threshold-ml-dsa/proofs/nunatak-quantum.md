# Nunatak against quantum queries

We extend Theorems 2 and 3 of [Nunatak's proof](nunatak.md), and their sum, to an attacker with superposition access to the hash functions. [The specification](../specs/nunatak.md) does not change. We keep the games and notation of that proof, and apply sections 1 to 4 of [the quantum lift](quantum-lift.md).

Except for the superposition queries, the model is that of the classical proof: static corruption (one adaptive corruption can be allowed at a factor of 4), key generation without a dealer, and classical messages. The argument stops at its Theorem 1, as the classical proof does, and nowhere does it take a root of the forging probability. Each step that concerns messages lifts by the shadow lemma, since Nunatak's simulators neither read nor program an oracle. The five steps that count calls each give way to a rule of the lift. A fourth theorem takes the MAC to be an oracle and drops the hybrid over the keys introduced in each batch, so that one term accounts for all of them. Lean verifies the rules of the lift invoked by these steps, but not this proof.

## 1. Model and theorems

The attacker makes $`Q`$ queries in superposition, in $`D`$ layers, to the three oracles of the classical proof: $`\mathsf{Sid}`$ (SHA3-512, for names and the run digest), $`\mathsf{Digest}`$ and $`H'`$. Its messages are classical. All classical calls of the three, those of honest parties included, number at most $`n`$, and $`s = Q + n`$. The functions $`H`$, ExpandA, $`F`$, $`\mathsf{MAC}`$, the generators and ML-KEM stay fixed. Each $`\mathsf{Adv}`$ is read for quantum solvers that run the attacker once with its $`Q`$ and $`D`$, and that hold three random functions of their own (the paragraph after step 5 of section 2 removes them at three terms of a PRF). Put $`\delta = 2^{-512}`$ and

```math
\Theta = (2\sqrt{DQ} + \sqrt{n})^2, \qquad \mathsf{HC}(\varepsilon, \nu) = \Big(A + \sqrt{n\varepsilon + 2A\sqrt{n\varepsilon}}\Big)^2, \qquad A = 2\sqrt{DQ}\Big(\sqrt{\varepsilon} + \sqrt{(\nu^2 + \nu + 2)s\delta}\Big) + n\sqrt{(\nu + 1)s\delta},
```

```math
\mathsf{luck}(\varepsilon_w, \varepsilon_p, W, \eta) = \Big(\sqrt{\mathsf{HC}(\varepsilon_w, 2) + \mathsf{HC}(\varepsilon_p, 7) + \eta + sW} + \sqrt{sW}\Big)^2 .
```

Here $`\varepsilon_w`$ is one over the size of a proof's field, and $`\varepsilon_p`$ the largest degree of a level over the number of points. In a batch they are $`2^{-256}`$ and $`58/(2^{256} - 2^{16})`$, and in key generation $`q^{-11}`$ and $`30/(q^{11} - 2^{16})`$, at the specification's five levels.<sup>[computed](../code/calc/security/nunatak-quantum.py)</sup>

**Theorem 1 (the preprocessing).** Theorem 2 there holds, with the same simulator, at the error

```math
3\,\mathsf{Adv}^{\mathsf{prf}}_F + \mathsf{Adv}^{\mathsf{prf}}_{\mathsf{MAC}}(2N_q + 3N_b) + 2N_b\mathsf{Adv}^{\mathsf{fresh}} + N_b^2 2^{-256} + N_b(\varepsilon + \mathsf{Adv}^{\mathsf{prg}} + 8 \cdot 2^{-256}) + \Theta 2^{-256} + \mathsf{luck}\big(2^{-256}, \tfrac{58}{2^{256} - 2^{16}}, N_b^2 2^{-512}, 0\big) .
```

**Theorem 2 (key generation).** Theorem 3 there holds at the error $`\varepsilon'_3 + \mathsf{luck}(q^{-11}, 30/(q^{11} - 2^{16}), 0, 0)`$, where $`\varepsilon'_3`$ is $`\varepsilon_3`$ with $`\Theta`$ in place of $`Q`$ in its last term, and with no term for collisions in $`\mathsf{Adv}^{\mathsf{auth}}`$. Beside other runs, $`N_r`$ in all at each party, it gains $`3(N_r - 1)(\mathsf{Adv}^{\mathsf{own}} + \Theta 2^{-256})`$. It holds at the same error if own seeds of earlier runs leak as there, since an own seed is a value of a table in Lemma 1 and the fresh seed behind it stays unread. For the sum under such leaks, a guess of the runs that meet puts $`N_r^2`$ on every term if a party is corrupt, on $`\mathsf{luck}`$ for one key and on the PRF terms of section 2 too. The lower factor of section 4 there is for classical calls.

**Theorem 3 (the sum).** For $`N_r`$ runs of key generation at each party and the batches of all keys, in the ordinary and the strong form,

```math
\Pr[\mathsf{win}] \le N_r(\varepsilon_1 + \varepsilon'_3) + 3N_r(N_r - 1)(\delta_{\mathsf{kem}} + \mathsf{Adv}^{\mathsf{kem}}) + \varepsilon'_2 + N_r\Theta 2^{-256} + \mathsf{luck}\big(q^{-11}, \tfrac{30}{q^{11} - 2^{16}}, N_rN_b^2 2^{-512}, N_r^2 2^{-256} + N_r^3N_b^6 2^{-1026}\big),
```

where $`\varepsilon'_2`$ is the error of Theorem 1 without its terms for $`F`$ and its last two terms. One adaptive corruption costs the factor 4, as there, since [Lemma G](adaptive-tools.md#3-guessing-the-set) holds for quantum attackers.<sup>proof</sup>

At first order, the quantum attacker contributes $`4DQ \cdot 8N_r2^{-256}`$ for hidden strings, $`4DQ \cdot 31q^{-11} = 4DQ2^{-248.0}`$ for false proofs ($`4DQ2^{-250.1}`$ in Theorem 1), $`4DQ \cdot 66s2^{-512}`$ for digests, and $`4sN_rN_b^2 2^{-512}`$ for guessed strings.

## 2. Proof

For each classical step that counts calls, the table shows its classical terms and the rule of the lift that takes its place.

| Classical step | Classical term | Rule of the lift | Step |
|-|-|-|-|
| a call on a fresh seed | $`2Q2^{-256}`$ or $`3Q2^{-256}`$ a run | Never shown | 1 |
| a call under a salt or a key of $`\mathsf{Digest}`$ | $`5Q2^{-256}`$ a run, $`Q2^{-256}`$ a key | Never shown | 3 |
| equal names or digests, late preimages | $`(\ell + 2.5)Q^2 2^{-512}`$, and $`Q^2 2^{-513}`$ a run | Hash chain | 4 |
| a coin that lifts a false claim | $`Q_h\varepsilon_r`$, $`Q_h2^{-240}`$ | Hash chain, twice | 4 |
| a request hashed before its keys are fixed | $`N_b^2Q2^{-512}`$ | Reprogram lists | 4 |

We prove Theorem 3. The other two are its parts at $`N_r = 1`$, for events on the view and the outputs, since each step bounds both directions. Beside other runs, step 1 treats all fresh seeds, the hop on the own seed of another run bounds only the chance that it draws a named string, and steps 2 to 5 treat the named runs alone. There the second part of $`\mathsf{Luck}`$ and the witnesses read only strings that hold the named runs' messages of round 0, so no term for repeats enters. The first part reads all honest calls. In Theorem 2 these events read the honest pair's key only through $`F`$ on the labels of batches, and do not read the salt of the hidden piece. From the start the game halts if two honest calls of $`\mathsf{Sid}`$ on different inputs agree. A solver can test this, and step 4 pays for it. A collision of the run digest is such a halt, since each of its two inputs is hashed by an honest party.

**Lemma 1 (hidden strings).** Let honest code read uniform strings $`\omega_1, \omega_2, \dots`$ of 32 bytes, which are independent of all else, only to name points of an oracle, each string in a set $`S(\omega_j)`$ of points. Let each point lie in some $`S(\omega_j)`$ with chance at most $`a2^{-256}`$, and, given one string whose set holds it, in the set of another string with at most the same chance. Then answering these honest calls from independent tables, one for each $`j`$, moves the chance of each event that reads no $`\omega_j`$ by at most $`a\Theta 2^{-256}`$.

*Proof.* Draw a function $`H_0`$ and tables $`T_j`$. Let $`H_\omega`$ be $`T_j`$ on $`S(\omega_j)`$, for the least such $`j`$, and $`H_0`$ elsewhere, where $`T_j`$ reads the point without $`\omega_j`$. Then $`H_\omega`$ is uniform and independent of $`\omega`$. The real game is the game on $`H_\omega`$ in which honest code reads $`T_j`$, up to a *hit*, an honest call under $`\omega_j`$ at a point of an earlier set. Each such call hits with chance at most $`a2^{-256}`$, as each other classical call meets a set. So the lost values in the proof of Theorem 10 of the lift have a share of at most $`na2^{-256}`$ at each leaf, and that proof gives the bound. $`\square`$

The bound is linear in $`a`$, so strings that hide other strings are treated in turn and their counts add.

*Step 1: own seeds.* The fresh seeds of honest parties enter only $`\mathsf{Digest}`$. Lemma 1 with $`a = 2N_r`$, or $`3N_r`$ if nobody is corrupt, makes all own seeds uniform.

*Step 2: fixed functions.* The hops on $`\mathsf{Adv}^{\mathsf{own}}`$, $`\mathsf{Adv}^{\mathsf{auth}}`$, ML-KEM (for each pair of runs, as in the sum there), $`F`$, $`\mathsf{MAC}`$, fresh strings and the generator of weights hold for every function in place of the oracles. Their solvers run the attacker once and pass each query on by one call. The challengers take classical calls alone, since honest parties make them. A false bit that the weights of a signer's proof miss is decided before the seed is shown, so that solver stops there, and the game halts at such a miss, at $`N_b(\mathsf{Adv}^{\mathsf{prg}} + 2^{-256})`$ with the first term of $`\varepsilon`$. From now on it also halts when an honest party accepts a MAC on an input that its honest peer did not put under that key, at the terms $`2^{-256}`$ that the theorems keep. Request tags are no MACs, and no halt reads them.

*Step 3: salts and keys of $`\mathsf{Digest}`$.* Each is now a value of a random function under a label that nothing else reads. In key generation take $`S(k)`$ as all points under the key $`k`$: first the keys behind salts and behind $`\delta_\epsilon`$, then the salts of proofs and of piece hashes. A salt that is a value of $`\mathsf{Digest}`$ under such a key is read at one $`\delta_\epsilon`$, so after the first use of the lemma it is a fresh string. The counts are those of Theorem 3 there, at most $`5N_r`$ in all. In batches each key has a salt $`\sigma(\mathsf{sid})`$ for each of the $`2^{512}`$ names, and $`S`$ holds the points $`(\sigma(\mathsf{sid}), \mathsf{sid} \Vert \cdot)`$, so $`a = N_r`$. Call the game $`\mathcal{G}`$. All other values under an honest pair's key in key generation are drawn ahead, as a table indexed by the two parties' runs and $`\mathsf{sid}`$. The oracles show none of the tables $`T_j`$, so no solver reads a list in superposition.

*Step 4: luck.* In $`\mathcal{G}`$ let $`\mathsf{Luck}`$ be the event that two honest calls of $`\mathsf{Sid}`$ or $`\mathsf{Digest}`$ on different inputs agree, or that two honest verifiers, in one run of key generation or on shares of one key, hold one chain and pass a proof under Fiat-Shamir whose statement is false. The rule on hash chains wants its witnesses fixed before the first query. In key generation they are, since the string behind $`\mathsf{sid}`$ and tables drawn ahead fix all seeds. A request fixes no pair key, so we first move the keys into the points of the oracle.

**Lemma 2 (late keys).** Let $`\tau_r`$ be the time at which the first honest party keeps a share of key $`r`$ (in Theorem 1, the start of the first batch). At $`\tau_r`$ draw for each of the two honest parties a set $`Z_r`$ of at most $`M`$ strings that holds all fresh strings which it will send under this key, so that a given string lies in it with chance at most $`\zeta`$, independently for the two parties and for all keys. Then $`\Pr[\mathsf{Luck}] \le \mathsf{luck}(\varepsilon_w, \varepsilon_p, N_r\zeta^2, N_r^2 2^{-256} + N_r^3M^2\zeta^4/6)`$, where $`\varepsilon_w`$ and $`\varepsilon_p`$ are at least the values of key generation and twice those of a batch. With one key, and one run at each party or the named runs alone, the word *twice* and the fourth argument drop out. In Theorem 1, which has one key and no run, they drop out with the values of key generation.<sup>proof</sup>

For uniform fresh strings draw $`N_b`$ of them ahead for each party and key, so that $`M = N_b`$ and $`\zeta = N_b2^{-256}`$. The values of key generation pass twice those of a batch.

*Proof. A fresh start.* At $`\tau_r`$ the corrupt party's two pair keys and $`\rho`$ are fixed at both honest parties, since the first has taken the other's echo. Call them $`\kappa_r`$, as each party holds them. Let $`L_r`$ hold the requests in which the corrupt party deals and each signer's string lies in that signer's $`Z_r`$. A request lies in $`L_r`$ with chance at most $`\zeta^2`$. In a second world the cells of $`L_r`$ get fresh values at $`\tau_r`$. Theorem 4 of the lift, in root form with $`W = N_r\zeta^2`$, compares the chances of $`\mathsf{Luck}`$ in the two worlds. The second world reads one table at *addresses*: a request $`\mathsf{rq}`$ is read at $`(\mathsf{rq}, \mathcal{K})`$, where $`\mathcal{K}`$ lists the pairs $`(r, \kappa_r)`$ so far with $`\mathsf{rq} \in L_r`$. This is exact, since nobody reads an address that holds $`r`$ before $`\tau_r`$, and a host routes each query by one call. Three keys share a string of one party with chance at most $`M\zeta^2`$, so no list has three entries but for $`N_r^3(M\zeta^2)^2/6`$. No honest party repeats a string of key generation but for $`N_r^2 2^{-256}`$, and the third part of $`\mathsf{Adv}^{\mathsf{auth}}`$, read over all strings drawn ahead, has room for a repeat across parties: with a corrupt party these repeats and the strings taken at their own numbers come to under $`6N_r^22^{-256}`$ of its $`9N_r^22^{-256}`$. Witnesses use only addresses with one or two entries and strings of key generation that one run drew.

*Two games.* A point of $`H'`$ is a *weights point* $`(\mathsf{sid}, g_0)`$ or a *level point* $`(\mathsf{sid}, x_i)`$, and its length tells which. Give each value an unread head where it has none, and let only these points name heads: $`\mathsf{sid}`$ and their digests. An *anchor* is an entry of $`\mathsf{Sid}`$ at an address with a key, or at a string of key generation. With the tables of $`\mathcal{G}`$, an anchor and one of its keys fix the roles, the corrupt prover and all values from seeds in its proof. Entries of $`\mathsf{Digest}`$ of the right form fix the statement and the levels, under any salt. In key generation the entry behind $`g_0`$ names the proof and so its prover, and the strings at the other two numbers name the verifiers' runs.

1. *Weights.* The one part holds the weights points, and a table of the host answers the level points. A witness is such a point with an anchor and the entry behind $`g_0`$, where the statement is false and the weights make each lane's claim true. In a database with no equal heads each name has one entry at most, so for each key of the anchor a share of one over the field's size completes it. Here $`\nu = 2`$.
2. *Levels.* Hand the player the whole table of weights as data. The one part holds the level points. The point $`x_i`$ spells out $`\rho_1, \dots, \rho_{i-1}`$ in full, and the table gives the weights at $`(\mathsf{sid}, g_0)`$. So an anchor and the entries behind $`g_0, \dots, g_i`$ fix the claim before $`\rho_i`$, whether or not any call drew the earlier points. A witness is such a set with a false claim that the value $`\rho_i`$ makes true, or that passes the last test. By the proof of Lemma 6 there, the share is at most the level's degree over the number of points, for each key. Here $`\nu = \ell + 2 = 7`$.

Each game is that of Theorem 8 of the lift with $`R = 1`$, $`\nu`$ other entries and $`m \le n`$. Let honest verifiers pass a false statement. In a batch both signers are honest, and the request holds a string of each, so it lay in $`L_r`$ when they hashed it. They called $`\mathsf{Sid}`$, $`V_2`$ called $`\mathsf{Digest}`$ on all that it received, and both called $`H'`$ along the chain. The claim is false at the start and passes at the end, so the weights or some level lifted it, and the record holds that witness or two equal heads. $`\square`$

One game would not be enough here: two are needed. A level point has only 32 bytes of the weights' stream, and treating them as a head would bring in a term $`DQs2^{-256}`$. One string could also be used in place of two, at $`W = N_b2^{-256}`$ for one key.

*Step 5: the rest.* Fix the three tables. By Lemma 1 of the lift the attacker is a classical program. Outside $`\mathsf{Luck}`$ the proofs of Theorems 2 and 3 there use only messages and uniform values under the honest pair's key: names of pads differ, equal names and echoes stand for equal data, and a false statement of the corrupt prover fails. An echo between honest parties becomes a test of equality, and its call is dropped. So the simulators produce the view up to the terms with no count of calls. A guess of the run and Theorem 1 there, which holds for all functions, end the proof. $`\square`$

The solvers can do without the three random functions they keep. During step 2 and after step 5, a PRF with long outputs that is secure against superposition queries can substitute for the three oracles, with the solvers holding its key. This introduces three terms of that PRF overall (before step 2, after it, and after the simulation), and not one of them carries a factor $`N_r`$. Each term is one hybrid step: the distinguisher plays the whole game, all runs included, answers a query to any of the three oracles by calling its own challenge function once on an input that begins with a label for that oracle, and outputs 1 if the event at issue occurs. It can manage this, as the events that last through these replacements are tested from the messages and from the keys, seeds and calls of honest parties, and it holds every one of these.<sup>proof</sup>

The term $`n\sqrt{(\nu + 1)s\delta}`$ is cubic in $`n`$. Where classical calls dominate, Theorem 8′ of the lift is an alternative. At $`Q = 0`$ the classical values of the rules serve, and they give $`n`$ for $`\Theta`$ and $`n(\varepsilon_w + \varepsilon_p + W) + 11n^2\delta + \eta`$ for $`\mathsf{luck}`$.

In batches, steps 3 and 4 make use of two facts about a key. Its pair keys, $`\rho`$ and its corrupt party are fixed before its first batch, and $`F`$ under the key of its honest pair is an independent random function whose salts are never shown. On this basis the steps hold for sharings of one key that satisfy both facts, with $`N_r`$ in the terms for batches changed to the number of sharings. A party whose corruption comes later must have erased the old pair key.

## 3. Keys that are new in each batch

In Theorem 3, each request or batch brings terms for $`\mathsf{MAC}`$, for fresh strings and for the generator. The bound from a hybrid over $`9 \cdot 2^{64}`$ keys of 32 bytes is trivial at $`Q = 2^{128}`$ and $`D = 2^{64}`$. The hybrid is unnecessary if $`\mathsf{MAC}`$ is a fourth oracle, counted in $`Q`$, $`D`$ and $`n`$, and if the two generators spread their values as follows.

- (W) For each nonzero vector $`\mathbf{e}`$ of at most 174,080 bits, fewer than $`2^{14}`$ seeds give weights with $`\sum_j e_j\omega_j = 0`$.
- (S) For each clock, hedge value and string $`n`$, fewer than $`2^{7.2}`$ seeds give the fresh string $`n`$.

Both are properties of a fixed function. The next lemma proves that a random function has each of them except with probability $`2^{-256}`$.

**Lemma 3 (load).** Take $`2^\beta`$ tests on a random table with one row for each key of 32 bytes, where a key passes a test with chance at most $`2^{-256}`$ over its own row. Some test is passed by $`L`$ keys with chance at most $`2^\beta/L!`$. *Proof.* A union over the tests and the $`\binom{2^{256}}{L}`$ sets of keys. $`\square`$

**Theorem 4.** Under (W) and (S), with $`\mathsf{MAC}`$ as an oracle and $`N_r \le 2^{60}`$, Theorem 3 holds with these changes. The terms $`\mathsf{Adv}^{\mathsf{prf}}_{\mathsf{MAC}}`$ in $`\varepsilon_1`$, $`\varepsilon'_2`$ and $`\varepsilon'_3`$, and $`2N_b\mathsf{Adv}^{\mathsf{fresh}} + N_b^2 2^{-256} + N_b\mathsf{Adv}^{\mathsf{prg}}`$, give way to

```math
\Big(2\sqrt{26N_rDQ2^{-256}} + \sqrt{26N_rn2^{-256} + N_b2^{-224}}\Big)^2 + N_b^2 2^{-248.8} + N_b(2^{-242} + 2^{-235}) + 3 \cdot 2^{-256},
```

and the last two arguments of $`\mathsf{luck}`$ become $`N_rN_b^2 2^{-480}`$ and $`N_r^2 2^{-256} + N_r^3N_b^6 2^{-930} + N_b2^{-644}`$. So the term $`4DQ \cdot 26N_r2^{-256}`$ stands for all these keys, and the number of batches enters only terms with no query, guessed strings and cross terms.<sup>proof</sup>

*Proof. Weights.* A corrupt signer's false bits fix a nonzero vector of errors in some lane while the seed is still uniform in its view. A lane has at most 174,080 relations, so (W) bounds the miss by $`2^{-242}`$.

*Fresh strings.* They stay real, and the simulators compute them from seeds of their own, on a drawn hedge value where they lack the key. By (S) a string is new but for $`N_b^2 2^{-248.8}`$ in all. The clock of a string is fixed only when its batch begins, after $`\tau_r`$. So in Lemma 2 draw $`2^{16}`$ uniform candidates for each string. Once the clock and the hedge value give the string's distribution $`P`$, take the first candidate $`u`$ that a coin of chance $`P(u)2^{256}/147 \le 1`$ accepts. It has the distribution $`P`$, and nothing reads the seed again. The game halts if all candidates fail. In the first world, whose view reads no unused candidate, this has chance $`(1 - 1/147)^{2^{16}} \lt 2^{-645}`$ a string. Then $`M = N_b2^{16}`$ and $`\zeta = N_b2^{-240}`$.

*Tags in clear.* After the hop on $`F`$, and before the halt on MACs and step 3, use the argument of Lemma 1 once on $`\mathsf{MAC}`$. A point has one label. Under the labels of key generation, $`S(k)`$ holds all points under $`k`$, for at most $`26N_r`$ keys a label. Under the labels of signing, each input starts with $`\mathsf{sid}`$, so a point meets one key of each pair and run, $`3N_r`$ at most. The dealer's MAC reads padded bytes that name no batch. Draw the padded stream for each pair key and $`\mathsf{sid}`$ in place of its pad, and let $`S`$ hold the key with the prefixes of this stream of 256 bytes or more, which include the dealer's part. No two streams share 256 bytes but for $`2^{-900}`$, so a point meets one key. An honest signer now refuses each part that is no such prefix of its own stream, and we count a pass of the real test as a hit. A part has under $`2^{32}`$ bytes, so by Lemma 3 fewer than $`2^{30.2}`$ keys give a fixed tag on a fixed part, but for $`2^{-256}`$. A refused part ends the batch at its signer, so these hits add $`2N_b(2^{30.2} + 1)2^{-256} \lt N_b2^{-224}`$. All other checks now read independent tables, at the terms $`2^{-256}`$ a check that Theorem 3 keeps.

*Tags under pads.* The MACs under $`\mathsf{xk}`$ are never shown. Fix the table and give it to the attacker. Until a changed body passes, $`\mathsf{xk}`$ is uniform given the view and all other values of the batch. A body under a pad that no sender used, or one that is at least 32 bytes longer than the message sent, ends in fresh bytes of a pad. Otherwise the test is fixed by the bytes of the run apart from MACs, under $`2^{20}`$ of them, the change and the length, in under $`2^{25}`$ bits. It reads the row of $`\mathsf{xk}`$ at an input on which no honest party called it, or it compares a changed tag on the same body. By Lemma 3 fewer than $`2^{21}`$ keys pass, but for $`2^{-256}`$. The signers alternate and a failure ends the batch, so a batch has one such test. $`\square`$

## 4. What the terms come to

| $`Q`$, $`D`$, $`N_r`$ | hidden strings | $`\mathsf{luck}`$ | of it, guessed strings | $`\mathsf{luck}`$ in Theorem 1 | Theorem 4: MAC; $`\mathsf{luck}`$ |
|-|-|-|-|-|-|
| $`2^{96}`$, $`2^{64}`$, 1 | −91.0 | −86.0 | −285.9 | −88.1 | −89.2; −86.0 |
| $`2^{128}`$, $`2^{40}`$, 1 | −83.0 | −78.0 | −254.0 | −80.1 | −81.2; −78.0 |
| $`2^{128}`$, $`2^{64}`$, 1 | −59.0 | −54.0 | −254.0 | −56.1 | −57.2; −54.0 |
| $`2^{128}`$, $`2^{64}`$, $`2^{10}`$ | −49.0 | −54.0 | −244.0 | | −47.2; −54.0 |
| $`2^{128}`$, $`2^{96}`$, 1 | −27.0 | −22.0 | −254.0 | −24.1 | −25.2; −22.0 |

**Table 1.** Base-2 logarithms, rounded up, at $`n = 2^{80}`$ and $`N_b = 2^{64}`$. Hidden strings are $`8N_r\Theta 2^{-256}`$.<sup>[computed](../code/calc/security/nunatak-quantum.py)</sup>

Table 1 holds the terms that count queries to the oracles. Beside **stock** and **mask**, the advantages on fixed functions come on top. Price each at a search on its 32 secret bytes, $`4DQ2^{-256}`$. Then the hybrid over $`9N_b`$ keys in Theorem 3 comes to $`2^{-26.8}`$ and $`2^{-18.8}`$ in the first two rows and is trivial in the others, and Theorem 4 removes it. The $`3N_r^2`$ terms of ML-KEM stay in Theorem 4. They pass $`\mathsf{luck}`$ at 10 runs, come to $`2^{-40.4}`$ in the fourth row and are trivial from $`2^{30.3}`$ runs at $`Q = 2^{128}`$ and $`D = 2^{64}`$.<sup>estimated; [computed](../code/calc/terms/nunatak_quantum.py)</sup>

Among the terms of the table, the search for a false proof in key generation is the largest. The term for hidden strings overtakes it once there are 32 runs, and the term of Theorem 4 for keys of the MAC once there are 10. At $`N_r = 1`$, each entry is at least 21 bits below [the search over challenges](quantum-lift.md#510-the-recipe-lifted) inside SelfTargetMSIS, about $`DQ2^{-225}`$, which a standard key faces too.<sup>[computed](../code/calc/security/nunatak-quantum.py)</sup> The terms that Theorem 4 adds and in which no query appears add up to $`2^{-120.8}`$.<sup>[computed](../code/calc/security/nunatak-quantum.py)</sup> Those that it keeps from Theorem 3 grow with the runs. At 64 attempts a batch, with $`\varepsilon(\mathbf{A})`$ at its mean, they are led by $`2N_rQ_sq^{-9}`$, which is under $`2^{-135.9}`$ at one run and passes $`2^{-120.8}`$ from $`2^{15.2}`$ runs. From $`2^{37.3}`$ runs $`3N_r^2\delta_{\mathsf{kem}}`$ leads, at FIPS 203's $`2^{-174.8}`$, and it reaches $`2^{-53.2}`$ at $`2^{60}`$.<sup>[computed](../code/calc/terms/nunatak_quantum.py)</sup>

## 5. Limits

- The term for hidden strings keeps its factor $`N_r`$, since fresh seeds, the keys behind salts, piece hashes and the tags of key generation are hashed on inputs that name no run.
- In Theorems 1 to 3, $`\mathsf{MAC}`$, the generators and $`F`$ are fixed functions, and Theorem 4 counts $`\mathsf{MAC}`$ among the oracles. All four theorems regard separate uses of one sponge as independent, and no term accounts for this ([section 7 of the lift](quantum-lift.md#7-what-does-not-lift)).
- As in the classical proof, all four theorems assume that no party's state is cloned or reset. [The import proof](nunatak-import.md#6-quantum-queries) gives key import its quantum bound. The constants are those of the specified form. They differ for the AES form, for $`\lambda = 192`$ and for other divisions into levels.
- This proof does not cover the form with [three helpers](nunatak-helpers.md), which has oracles specific to it.
