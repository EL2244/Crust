# Key generation for Glaze against quantum queries

Below is a proof that Glaze's bound against adversaries querying the hash functions in superposition also holds when the key is generated not by a dealer but by the five rounds of [the specification](../specs/glaze-keygen.md), version 1. Three sources feed into it. [The classical proof](glaze-keygen.md) contributes its game, its notation and Lemma G′, none of them altered. The other two are [the quantum proof of signing](glaze-quantum.md) (called "the signing file" in what follows) and sections 1 to 5 of [the lift](quantum-lift.md).

The adversary has superposition access to all of the hash functions and makes $`Q`$ queries in $`D`$ layers. Its messages are classical. It participates in key generation and can corrupt at most $`T - 1`$ parties. Theorem 2 assumes static corruption, while Corollary 3 reaches the adaptive case by guessing the corrupt set. Theorem 2 reduces key generation to the setting of the signing file. Its bound on a win consists of:

- the winning chance against a handed key, the $`R`$ runs entering under a square root;
- the EUF advantage against hedged ML-DSA-87;
- the CCA advantage against ML-KEM-1024;
- terms for searches on 32-byte seeds.

Corollary 4 covers the rate of the key check and the image.

The classical proof puts the list of hash calls to four uses: hiding seeds and roots, fixing the coins of the toss, setting the matrix, and reading off what corrupt parties committed to. When queries are quantum, the first three are recast as rules on oracles. Together they cost about one search for a 32-byte seed in each run.

The fourth cannot be treated the same way. A round-3 commitment hashes the full opening, and when the first honest image appears the solvers must already know the openings of the corrupt parties. To that end they maintain a compressed database dedicated to this label and measure it $`T - 1`$ times.

## 1. Model and counts

The game is that of [section 2 of the classical proof](glaze-keygen.md#2-the-model-and-the-lemma): one description of version 1 on a class with $`N \gt T`$, static corruption, fresh and unseen bytes for each run, no state reset or cloning of a run, one program. Step 0 widens the corrupt set to a set $`U^\ast`$ of $`f = T - 1`$ parties, and $`H^\ast`$ holds the other $`m \ge 2`$. Under each record signing runs as in section 1 of the signing file. The argument's set and the part of the hedge are fixed ahead, and where the adversary may pick them the bounds add. In the exact model Sample is a fixed function of the whole stream of its label, as in [(R7)](resets-glaze-requests.md#1-seven-readings-of-the-rules). The signer of ML-DSA-87 gives up after a fixed number of tries, as [step 13](../specs/glaze-keygen.md#4-the-rounds) asks, since with no cap the count $`n`$ below bounds no branch. [The crate](../code/common/mldsa/src/sign.rs) takes 1,000. The adversary is an algorithm of [the quantum model](quantum-lift.md#1-the-model), with $`Q`$ queries in $`D`$ layers on all hash functions and with classical messages. Labels are independent random oracles, and a query counts once for its whole input and stream. EUF and CCA are read against quantum solvers that get the hash functions of their schemes in superposition, call signer and decapsulation classically, and hold private random functions.

*Honest calls* and the letters $`n`$, $`s = Q + n`$, $`u = DQ2^{-256}`$ and $`\delta_0 = 2^{-512}`$ are those of the signing file. Here $`n`$ also counts the calls of all runs, loads and processes under all keys, with at most $`2^{20}`$ tries for a proof of work, the strings of 64 bytes that replies list, and $`N^2R_0`$. Take $`\varepsilon_{\rm cap}`$ from [Lemma 3 there](glaze-quantum.md#3-three-lemmas), and put $`n_{\rm e} = R_0m(m - 1)`$ and

```math
\begin{aligned}
\varepsilon_{\rm seed} &= 2\big(2\sqrt{DQmR_0\delta_0} + \sqrt{(n + mR_0)mR_0\delta_0}\big)^2 + 3mR_0\delta_0, \qquad \varepsilon_{\rm col} = 4\big(2\sqrt{2DQ} + \sqrt{n}\big)^2s\delta_0, \\
\varepsilon_0 &= \varepsilon_{\rm cap} + \varepsilon_{\rm seed} + m\,\mathsf{Adv}_{\rm EUF} + n_{\rm e}(\mathsf{Adv}_{\rm CCA} + 2^{-174}) + n_{\rm e}^22^{-256} + \varepsilon_{\rm col}, \\
x_{\rm K} &= 2\sqrt{R_0u} + 2\sqrt{DQmR_0\delta_0} + 2\pi\sqrt{6fs\delta_0}\,\big(2f\sqrt{DQ} + fn\big), \\
e_{\rm K} &= (n + 2mN + R_0)R_02^{-256} + R_0\big(\sqrt{n} + 2\sqrt{DQ}\big)^2\delta_0 + n^22^{-510} + 2^{-1000}, \\
x_\rho &= \sqrt{s2^{-256}}, \qquad x_{\rm com} = 8s\sqrt{f\delta_0}, \qquad \varepsilon_{\rm com} = \big(\pi\sqrt{2DQ} + 2\sqrt{2}\,n\big)^2(s + f)\delta_0 .
\end{aligned}
```

EUF is for hedged ML-DSA-87 with this cap at $`R_0`$ signatures, and CCA for ML-KEM-1024 at $`R_0(N - 1)`$ decapsulations.

## 2. The lemma and the theorem

**Lemma 1 (the key of a run).** Let $`P^\ast`$ be the largest chance of a win in the games $`(r)`$ below. Then

```math
\Pr[\text{win}] \le \varepsilon_0 + \Big(\sqrt{e_{\rm K} + RY} + x_{\rm K}\Big)^2, \qquad Y = \Big(\sqrt{P^\ast + \varepsilon_{\rm com} + x_\rho^2} + x_{\rm com} + x_\rho\Big)^2, \qquad R \le R_0 .
```

Game $`(r)`$ counts wins under the $`r`$-th name only and has the properties (a) to (g) of [Lemma G′](glaze-keygen.md#2-the-model-and-the-lemma). It is a still game against an adversary $`\mathcal{A}^\ast`$, which is the adversary with a compressed database of the cells under commit that name a party of $`U^\ast`$. At $`\tau_0`$ it measures $`f`$ marks and sends the points, and these stand for the log in (d). The hidden draws and the pair keys inside $`H^\ast`$ are values of private cells that no oracle of key generation shows, and all stops read messages, honest calls and other draws.<sup>[proof](#3-proof-of-lemma-1)</sup>

**Theorem 2.** For the signing steps, rows and models of [Corollary 2 of the signing file](glaze-quantum.md#5-a-handed-key), on a list that passes CheckList and in either part of the hedge, Lemma 1 holds with $`P_{\rm key}`$ of that corollary, in its form (ii), for $`P^\ast`$. There $`Q_{\rm run}`$, $`Q_a`$ and $`Q_s`$ count under one key. Each solver runs the adversary once, with its $`Q`$ and $`D`$ on the oracles of the problem. Those for EUF and CCA hold no database. All others hold the database of $`\mathcal{A}^\ast`$, beside what the signing file gives them, and measure it $`f`$ times.<sup>[proof](#4-proof-of-theorem-2-and-the-corollaries)</sup>

**Corollary 3 (adaptive corruption).** Let the game draw a long-term seed for each of the $`N`$ places, and let the description hold the keys of each party that is honest when it is named. Let parties be corrupted at any time, with their seeds and whole histories, and let a win ask that fewer than $`T`$ parties are corrupt at the end or approved the message under $`g`$. Let $`R_0`$ bound the runs that each party starts while it is honest, read $`R`$ as $`R_0`$, and let $`n`$, and under one key $`Q_a`$, $`Q_s`$ and $`Q_{\rm run}`$, count for all parties while they are honest. Then the chance of a win is at most $`\varepsilon_{\rm cap}`$ plus $`\binom{N}{T-1}`$ times the bound of Theorem 2.<sup>[proof](#4-proof-of-theorem-2-and-the-corollaries)</sup>

**Corollary 4 (rate and image).** (a) Let $`p_{\rm X}`$ be the bound of G′ (h). Some party of $`H^\ast`$ fails (G5) on the $`r`$-th name with chance at most $`\varepsilon_0 + \big(\sqrt{e_{\rm K} + p_{\rm X} + s\delta_0} + x_{\rm K} + \sqrt{s\delta_0}\big)^2`$. (b) Let at most $`N - T`$ parties be corrupt, and read $`\varepsilon_0`$ with $`N`$ for $`m`$. Then the first claim of G′ (i) fails for some certified record with chance at most $`\varepsilon_0 + \big(\sqrt{(n + 2N^2R_0)2^{-256} + n^22^{-510}} + 2\sqrt{u}\big)^2`$.<sup>[proof](#4-proof-of-theorem-2-and-the-corollaries)</sup>

## 3. Proof of Lemma 1

We use the words of [Pingo's quantum proof](pingo-quantum.md#4-proof-of-theorem-1): *stop*, *halt*, *cell*, *base* table, *symbol*, *class*, *placed*, *exposed* and *plain*. All games are still, so steps on the game's own draws hold by [the shadow lemma](quantum-lift.md#2-the-shadow), and root steps join as there. An encapsulation is *inner* if a run of $`H^\ast`$ makes it to a party of $`H^\ast`$. The *hidden seed* of a run is the seed that it deals for the holder set $`H^\ast`$. One party $`d \in H^\ast`$ deals it.

### Paid once, for all names

**Step 0, values from one seed.** Cap all honest processes, under all records, at $`\varepsilon_{\rm cap}`$. An adversary with fewer than $`f`$ corrupt parties then runs the capped code of the others in $`U^\ast`$. Drop the three tests of (G1) on seed and bytes, at $`3mR_0\delta_0`$. Drop the calls under drawn, guard and store and the host's keyed tags and digests on strings and kept values, whose values never leave and whose tests pass on an unchanged store. Now step 0 for Pingo applies, with $`m`$ for $`N`$. An input under run holds the count, so two runs of a party read two cells with no stop. Two uses of [Never shown](quantum-lift.md#57-values-that-are-never-shown) give $`\varepsilon_{\rm seed}`$. The seeds of the long-term keys and all values Draw are then uniform, independent of all oracles, and addressed by run, kind and index.

**Step 1, the real game.** Log the honest calls under view, list, id and Glaze's label pool-group, and stop at two inputs with one digest, by [Collide](quantum-lift.md#54-databases-by-quarter-turns-and-collisions). Stop if two runs of a party send one cm, which are outputs at uniform inputs. So a name sid fixes its list, and a party has at most one run on it. Stop at a signature that verifies under a key of $`H^\ast`$, in (G8) or in the last test, on a message that its signer has not been given. This is one pointwise reduction for each party.

**Step 2, ML-KEM.** Draw all inner encapsulations ahead, and let receivers look their ciphertexts up, which differs only at a failure. Stop at two equal ciphertexts under one key, and make the inner keys uniform one by one. Each reduction passes all queries on, and no game so far has written into a hash that ML-KEM or ML-DSA calls. The uniform keys stay. Steps 0 to 2 cost $`\varepsilon_0`$ and a part of $`n^22^{-510}`$.

**Step 3, strings.** Two uses of [the step that hides secrets](adaptive-quantum-moulin-unaided.md#3-steps-on-the-oracles-taken-once) serve Table 1. Under toss the second game puts symbols for exposed coins alone.

| Level | Labels | String, bytes | Class | Strings | Exposed |
|-|-|-|-|-|-|
| 1 | pad, tag, same | inner key, 32 | receiver and ciphertext | 1 | never |
| 1 | root | hidden seed, 32 | its place in the input of a group inside $`H^\ast`$ | $`R_0`$ | never |
| 1 | coin, toss | coin, 64 | the party | $`R_0`$ | round 2 |
| 1 | commit | the last 32 bytes of op | (sid, $`i`$) | 1 | round 4 |
| 1 | centre | Draw(5, 0), 64 | the party | $`R_0`$ | never |
| 2 | same, piece, noise, mask, agree, pair | root, 64 | its group | $`mR_0`$ | never |

**Table 1.** The hidden strings, all of parties and groups inside $`H^\ast`$.

*Level 1.* The 32 bytes under commit are read once by the one run on their name, so we take them as a private function of (sid, $`i`$). Let both games halt at a test of (G2) or (G4) under an inner key that passes on a cell whose value the other end has not sent. Short of a halt, a run accepts an inner ciphertext only in the parcel of its sender, at its place and beside its cm. It then takes the seeds from the sender's run, the hidden one as a symbol, and reads no pad. So in the second game a pad enters its box only, and a change of a hidden seed with the pads of its boxes keeps the view. An input has one field for a hidden seed, one for a key and at most $`m`$ for coins, so a program names a point of the difference with chance at most $`R_02^{-256}`$. In the second game each of the at most $`2mNR_0`$ tests meets a uniform value that nobody has sent, which pays for the halt. From here on it is a stop, which compares addresses as honest code holds them, by [the lemma on two codes](pingo-default-quantum.md#2-three-lemmas-on-the-rules).

*Level 2.* A root is placed if its cell holds the symbol of a hidden seed at the first honest read, and any other root is plain. A run forms one root for a group, and a process on its store forms the same one. So a class has at most $`mR_0`$ strings.

*Views.* Let a run of $`j`$ pass (G4) on sid. Each of its tests toward $`l \in H^\ast`$ reads the inner key that it made for $`l`$, so it passed on a cell that a run of $`l`$ sent in round 2, on sid and on its own root for the pair. If $`j \ne d`$, this root is a symbol at $`l = d`$, so $`j`$ holds this symbol, and with it the hidden seed of the run of $`d`$ on sid. Hence each root of $`j`$ for a group inside $`H^\ast`$ is a symbol, and each $`l`$ holds the seeds of $`j`$ for all sets that hold both. This is [Lemma 1 (ii) on views](pingo-keys.md#4-proof-views-seeds-and-order). In particular sid is numbered and all its honest coins are exposed.

Now place each cm by party and count, and each com by (sid, $`i`$). The input of a com is formed when op leaves.

**Step 4, second preimages.** Stop if an honest call under coin or commit, at any cell but the placed one, returns a digest that is placed under the name in its input. These are at most $`R_0`$ values for a point, drawn ahead, so [Search](quantum-lift.md#52-hide-and-search) gives the second term of $`e_{\rm K}`$. Stop also if a placed com equals a string that a reply listed before it was sent.

**Step 5, the toss.** Give each base cell under coin a further value $`\mathsf{v}`$ of 2,048 bits. Answer an input under toss that holds symbols at all places of $`H^\ast`$ from a private entry at sid, these symbols and the values $`\mathsf{v}`$ at (did, $`l`$, $`c_l`$) of its other fields. This renames cells, unless two values $`\mathsf{v}`$ at one place agree, at under $`2^{-1000}`$. Then let $`\mathsf{v}`$ be a private function of place and digest. A query reads at most $`f`$ base cells, so [Theorem 9 of the lift](quantum-lift.md#56-small-range), behind this host, gives the last term of $`x_{\rm K}`$. A run calls toss only after (G3) and (G4). Its list then holds a placed cm at each place of $`H^\ast`$, which only the symbol opens, and a coin that opens a digest at another place has the value $`\mathsf{v}`$ of this digest. So the list behind sid fixes the one entry that honest runs on sid read. No answer reads it before the last honest coin is exposed, so $`\rho`$ and the salt are drawn at the numbering, uniform and apart from all else. Stop if two names draw one $`\rho`$.

Equal hidden seeds and equal values $`\rho`$ cost $`R_0^22^{-257}`$ each. Equal values cm, coins, keys under centre and roots, the classical part of level 2 and the last stop of step 4 cost under $`4n^2\delta_0`$. This gives $`e_{\rm K}`$ and $`x_{\rm K}`$.

### One name

**Step 6, the split.** A record that passes (G8) has a signature of each $`l \in H^\ast`$ on its kid. By step 1 a run of $`l`$ formed this record, on one sid and one list with its own com, after (G4). So sid is numbered, and it has one kid, since a run signs once. Split the win by the number $`r`$. An honest party stores only records of its own runs, so processes under other records hold another $`\rho`$, and by step 1 another $`g`$. This is (a). At the numbering give fresh values to the streams of ExpandA under $`\rho`$, by [Reprogram lists](quantum-lift.md#53-reprogramming) at the mass $`2^{-256}`$. The game draws them, so it may draw $`\mathbf{A}`$ first. This is (b), for $`(x_\rho, x_\rho^2)`$.

**Step 7, draws of the game.** Steps 3 to 5 of the classical proof now speak of messages and of cells under hidden symbols. The aborts of step 3 there are free, by steps 4 and 6. So at $`\tau_0`$ each $`\Pi_l`$ has passed (G4) and sent its com, and the list is fixed. In step 4 there each piece, noise, mask and value agree of a group inside $`H^\ast`$ is a cell under the symbol of its root, and $`\pmb{\psi}_l`$ one under the symbol of its key. The $`\Pi_l`$ share these symbols, sid and the salt, so each use has one address, and other names hold other symbols. All other values come from honest calls on plain strings. This gives (e), the second claim of (d), and (c) but for pair keys.

**Step 8, the openings of $`U^\ast`$.** The cells under commit whose input names a party of $`U^\ast`$ form an oracle of their own, which holds no symbol. Simulate it by a compressed database, with the name and the digest as the mark. At $`\tau_0`$, before op leaves, extract the $`f`$ digests at the places of $`U^\ast`$. Gentle, in [Theorem 12 of the lift](quantum-lift.md#59-online-extraction), gives $`x_{\rm com}`$. Stop at an honest call whose mark was extracted to another point or to none, at $`\varepsilon_{\rm com}`$ in the form with depth. Honest calls to this oracle are tests of (G7) on strings that the adversary sent, so they may show. Hence the adversary with the database is an adversary $`\mathcal{A}^\ast`$ of the model, which sends the extracted points at $`\tau_0`$. If one is missing or malformed, no $`\Pi_l`$ passes (G7), and the game aborts. Otherwise each $`\Pi_l`$ that passes (G7) reads these points and, by step 4, the true honest openings. So step 6 of the classical proof holds with the extracted points for the log, which gives the rest of (d) and one kid. A pair key inside $`H^\ast`$ is the cell under pair at this kid and the symbol of its root, so the game may draw it ahead. Parts (f) and (g) read draws and public values only. $`\square`$

## 4. Proof of Theorem 2 and the corollaries

*Theorem 2.* We turn game $`(r)`$ into an adversary $`\mathcal{B}`$ in the game on a handed key. It runs $`\mathcal{A}^\ast`$, draws all long-term keys, and answers the labels of key generation but own from lists and private functions. It passes each other query on by one call, so it has $`Q`$ queries in $`D`$ layers. It runs all names and all processes under other records by their capped code, on the bytes that the part of the hedge allows, and it ends a process on the counted record at the cap. These read no hidden draw and no pair key of the counted record, by (c), and their calls, those inside ML-KEM and ML-DSA too, are classical calls of $`\mathcal{B}`$, which $`n`$ bounds on each branch. It tests all stops of section 3.

At the numbering $`\mathcal{B}`$ makes its first call, (H1), writes $`\rho`$ and a salt of its own into the entry of the toss, and adds the known pieces to get the estimates. Up to $`\tau_0`$ the messages of the $`\Pi_l`$ read no hidden draw, by (d). At $`\tau_0`$ it ends if a draw on a plain root has failed or an extracted point is missing or malformed. It forms $`\mathbf{u}'`$ and $`\mathbf{t}'`$, ends if the test of size or degree would fail, and makes its second call, (H2), with the list and sets of the description and, as the rule of the key, ShareAndRest with the share kept modulo $`q`$. The aborts there stand in the order of (e).

From $`\mathbf{e}^\ast`$ and $`\mathbf{t}^\ast`$ it forms the honest openings by (d), writes them at the placed digests, and forms kid. It names the pair keys that meet $`U^\ast`$, which are calls on kid and plain roots, names kid as the public field, and signs it. The own key is the value under own at kid, the party and all its pair keys, which is form (ii) of (H3). Load and Keys pass or refuse on public values, by (g), which is (H4). Approvals for other records name another $`g`$, by (a). The values that the challenger hands out only help. So $`P^\ast \le P_{\rm key}`$, where (f) gives $`\Lambda_0`$. $`\square`$

*Corollary 3.* Cap all parties while they are honest. A record counts once it passes (G8), which is a public test and the same in both games. So the proof of [Lemma G (1)](adaptive-tools.md#3-guessing-the-set) needs no party that outputs the key: the static adversary draws the long-term seeds of its set $`C^\ast`$, runs these parties by their capped code, ends all other processes at the cap, and wins if $`C^\ast`$ holds all corrupt parties and approvers. A numbered name holds a run of each party outside $`C^\ast`$, so at most $`R_0`$ names have a number. $`\square`$

*Corollary 4.* (a) Steps 0 to 5 serve each event on messages and verdicts. At the numbering the seeds and roots of all $`\Pi_l`$ are fixed. Give fresh values to all cells under piece and noise that hold the salt, by Reprogram lists at the mass $`\delta_0`$. A run reaches (G5) after (G4), so honest holders of a set or group read one cell, and distinct sets and groups read distinct cells. [Lemma X](glaze.md#the-key-check-over-all-sets) (b) and (c) then apply. (b) Take steps 0 to 2 for all honest parties, log the honest calls under root and commit too, and hide the inner keys alone, with the halt. By step 6 all honest parties formed the record on one sid, salt and list. A pass of (G4) gives equal roots at both ends of an honest pair, and so equal seeds. Each holder set has an honest member, so each honest image is the value at its point of the polynomial $`F`$ of step 6 of the classical proof, over all holder sets. An opening that meets an honest com is the true one. So $`T`$ or more of the tested points lie on $`F`$, which has degree at most $`T - 1`$. $`\square`$

## 5. Figures and limits

If all advantages are zero and game $`(r)`$ is won with chance zero, the terms of Lemma 1 at $`Q = 2^{128}`$, $`n = 2^{96}`$ and $`D = 2^{64}`$ amount to $`4R_0u`$ on all classes, with a relative error of at most one part in 400.<sup>[computed](../code/calc/variants/glaze_keygen_quantum.py)</sup>

The factor $`R_0`$ enters through the class of the hidden seeds, which the proof draws before a name sid exists. The classical count is free of it, and here the factor shifts none of the figures. Both database terms, $`x_{\rm com}^2`$ and $`\varepsilon_{\rm com}`$, are smaller than $`2^{-155}`$ for each name, and this holds up to $`D = 2^{96}`$.<sup>[computed](../code/calc/variants/glaze_keygen_quantum.py)</sup> That leaves the signing terms dominant in the combined bound. Each doubling of $`R`$ costs one bit on each of them, also on those that read no query, which Table 2 leaves out. The signing file's $`2^{-65.7}`$ for the engine and the check of the link, at $`2^{64}`$ runs under one key, becomes $`2^{-45.7}`$ at $`R = 2^{20}`$. Both figures lie above the cells of the table's first row.<sup>[computed](../code/calc/terms/glaze_bound.py)</sup>

| set; $`Q`$ | $`D`$ | $`R_0 = 1`$: all; void from $`Q`$ | $`R_0 = 2^{20}`$: all; void from $`Q`$ |
|-|-|-|-|
| 228; $`2^{128}`$ | $`2^{32}`$ | −67.2; $`2^{195.2}`$ | −47.2; $`2^{175.2}`$ |
| | $`2^{64}`$ | −35.2; $`2^{163.2}`$ | −15.2; $`2^{143.2}`$ |
| | $`2^{96}`$ | −3.2; $`2^{131.2}`$ | void; $`2^{111.2}`$ |
| 192; $`2^{96}`$ | $`2^{32}`$ | −61.6; $`2^{144.3}`$ | −41.6; $`2^{133.9}`$ |
| | $`2^{64}`$ | −29.6; $`2^{125.6}`$ | −9.6; $`2^{105.6}`$ |

**Table 2.** $`\log_2`$ of the terms in queries of Theorem 2, the same at 7 of 10 and at 17 of 25, with $`R = R_0`$ and the counts of Table 2 in the signing file. Sums are rounded up and void points down. At 192 bits and $`D = 2^{32}`$ the term for extraction, which grows as $`Q^2`$, sets the void points. Here $`n = 2^{96}`$ bounds the calls under all keys together. At $`n = 2^{114}`$, which holds $`2^{20}`$ keys at the caps, only one cell of the last column moves by more than a tenth of a bit: at 192 bits and $`D = 2^{32}`$ it rises from −41.6 to −17.4, void from $`2^{130.6}`$. The figures stay if $`\mathsf{Adv}_{\rm CCA}`$ is read as $`4u`$, which adds $`2^{-55.8}`$ at 17 of 25, $`R_0 = 1`$, $`Q = 2^{128}`$ and $`D = 2^{64}`$.<sup>[computed](../code/calc/variants/glaze_keygen_quantum.py)</sup> The void points count only these terms. On ML-DSA-65's verifier [the search among challenges](quantum-lift.md#7-what-does-not-lift) voids the bound on forgery once $`RDQ`$ approaches $`2^{225}`$, at $`D = 2^{64}`$ from roughly $`Q = 2^{161}`$ and $`2^{141}`$ in the two columns.<sup>estimated</sup>

**Limits.**

1. *The database.* The solvers that come after the split all hold it. The solvers for the engine's problems are no exception, because the escrow matrices are written into the oracle under a seed that hashes $`\mathbf{t}_1`$. The database never has more than $`s`$ entries, and an honest entry is as long as an opening. The bound is a count of queries and measurements. [A further file](quantum-database.md#7-what-a-solver-pays) does the gate count, treating the database as a circuit.
2. *Adaptive corruption.* [The guess](glaze-guess.md#2-the-guess) weakens all terms of Corollary 3, by 7.7 bits at 7 of 10 and by 21.0 bits at 17 of 25. The corollary reads $`R`$ as $`R_0`$, so these bits add to the cells of Table 2. At $`D = 2^{64}`$ and $`R_0 = 2^{20}`$ the bound is void at 17 of 25 on both sets, and at 7 of 10 the cells become −7.5 at 228 bits and −1.9 at 192. At 228 bits and $`D = 2^{96}`$ it is void on both classes even for one run.<sup>[computed](../code/calc/terms/glaze_bound.py)</sup>
3. *One description.* The result makes the same assumptions as the classical theorem: one description, fresh bytes, and runs that are never cloned and whose state is never reset. Three results are proved for classical queries only:
   - the corollary of the classical theorem for several descriptions;
   - the last sentence of G′ (h);
   - the second half of G′ (i).

   [Lemma 1 on the lasting engine key](glaze-lasting-quantum-keys.md#2-the-key-of-a-run) gives the key of a run under version 2 of the specification, with either a bare or a padded opening.

   When $`N = T`$, [Rime's rounds](glaze-keygen-all.md#6-quantum-queries) are the ones that apply. They open a pad over the image, and none of their steps has any need of a database.
4. *The hash functions* are modelled as independent oracles, even where ML-KEM, ML-DSA and the labels share the Keccak permutation.
5. *Timing.* The specification leaves [the trace](signer-tries.md#1-what-time-shows) of the signer's tries visible through timing, hints being tested after the low bits. EUF is accordingly read in the game with traces, under the premises of [section 4 there](signer-tries.md#4-in-the-proof-of-a-design). If the cap on tries does not exceed 9,362, this advantage is at most the sum of:
   - the advantage in the game of the standard, given $`10^7`$ more signatures and the running time of a solver;
   - three searches for 32 bytes, which at the counts of Table 2 come to about $`12u`$;
   - $`R_0^22^{-256}`$ and $`2^{-254.7}`$ for each key.<sup>[proof](signer-tries.md#2-the-theorem)</sup>

   The signing terms are $`2^{28}u`$ or more, which leaves the figures of Table 2 where they were.

*Prior work.* The steps on seeds in boxes, coins and roots track [Pingo's quantum proof](pingo-quantum.md). Online extraction from a bare commitment is the technique of [Don, Fehr, Majenz and Schaffner, 2022](https://eprint.iacr.org/2021/280), applied here as the lift formulates it. Thanks to it, the solvers know the corrupt parties' openings by the time the first honest image appears.
