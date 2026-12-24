# Erasing KEM secrets: a linear ML-KEM term under adaptive corruption

[Theorem 1](#3-pair-keys) shows that when pair keys are derived from ML-KEM keys that are erased after use, the ML-KEM term in the bound under adaptive corruption and quantum queries is a simple sum. Besides Theorem 1, two results here are inputs to [the proof on seeds](adaptive-seed.md): the step for early values (Lemma 2) and the erased dealings of Varve (section 5). The argument builds on [the tools](adaptive-tools.md) (sections 1, 5 and 8) and on the rules of [the quantum lift](quantum-lift.md) (section 4).

In the adaptive proofs, long pads are hidden under pairwise keys and fixed when a party is corrupted. If the corruption also reveals an ML-KEM decapsulation key or the coins of an encapsulation, the proof has to show that no query found the secret before it was exposed. Unless the protocol is changed, ML-KEM's advantage then suffers a root and a factor: $`4D`$ by [Lemma N0-Q](adaptive-tools.md#8-quantum-queries), and 7 bits by [Theorem K1](adaptive-quantum-kem.md). The key set-up of section 3 makes the term a simple sum.

The set-up hinges on one rule. A party lets a secret leave under a key only when one part of that key comes from an encapsulation whose coins and decapsulation key have both been erased. Past that point no corruption can open the ciphertext, which allows its secret to be replaced by a uniform string in a single IND-CCA step. The pads that follow all depend on uniform keys, and their cost is the same as in the static proof.

A party can tell immediately that a ciphertext it receives meets this condition, for it erases the decapsulation key itself, and an honest sender erases its coins in the step that sends. This means that a pair key with one half from each end needs no echo. It needs a decapsulation key that serves one step, and one of the three premises of section 3 that authenticate the peer.

*Words.* A party *falls* when it is corrupted adaptively.

## 1. Results

The leak class is *memory*, and all of a party's history but the erased KEM items may leak too. Given the rule above, ML-KEM appears in the bound of Theorem 1 as a sum, carrying no root and no factor in the depth.<sup>[proof](#3-pair-keys)</sup> Lemma 2 generalizes the swap to values that a protocol reads before the test, and section 5 applies both results to the dealings of Varve.

Letters are local to this file. The adversary makes $`Q`$ queries in $`D`$ layers, $`n`$ counts all classical calls, its own and those of honest code, and $`s = Q + n`$. For a key of $`\kappa`$ bits put $`\varepsilon_\kappa = (2\sqrt{DQ} + \sqrt{n})^2 2^{-\kappa}`$, the value of the rule Never shown. Three advantages against IND-CCA security of ML-KEM-1024 occur: $`\mathsf{Adv}_1`$ for one key and one ciphertext, $`\mathsf{Adv}_m`$ for one key and $`m`$ ciphertexts, and $`Z`$ for many keys with $`m`$ ciphertexts each. Each is the difference of two chances, under one challenge bit and with keys and challenges made on demand. The static proof of majority Moulin assumes the last form.

## 2. Secrets that are shown or tested

The first game holds the KEM part of all honest parties. Its player is the adversary together with all other honest code.

**The game $`\mathsf{Swap}^\beta`$.** The player may call these, in any order.

| Call | Answer |
|-|-|
| $`\mathsf{Key}`$ | a new key pair is drawn, and its public half $`a`$ is returned |
| $`\mathsf{Enc}(a)`$ | an encapsulation $`e`$ to $`a`$ is made, and $`ct_e`$ is returned |
| $`\mathsf{Dec}(a, ct)`$ | the decapsulation under $`a`$, for $`ct`$ that no call $`\mathsf{Enc}(a)`$ returned |
| $`\mathsf{Show}(e)`$ | the secret $`K_e`$ |
| $`\mathsf{Open}(a)`$ | the decapsulation key of $`a`$, with its seed |
| $`\mathsf{Test}(e)`$ | $`K_e`$ if $`\beta = 0`$, and a fresh uniform string if $`\beta = 1`$ |

No encapsulation is tested twice, or both shown and tested. No key is both opened and the receiver of a tested encapsulation. There are at most $`n_k`$ keys, $`m`$ encapsulations to one key, and $`n_o`$ opened keys. Put $`\Lambda(w) = (w+1)(1 + 1/w)^w`$ and $`\Lambda(0) = 1`$, so that $`\Lambda(w) \lt e(w+1)`$.

**Lemma 1** (testing is linear). For each quantum player the chances of output 1 in the two games differ by at most

```math
\varepsilon_{\mathrm{swap}} = \min\lbrace n_k m \cdot \mathsf{Adv}_1, \quad 2 n_k \cdot \mathsf{Adv}_m, \quad 2\Lambda(n_o) \cdot Z \rbrace .
```

Each reduction runs the player once and answers no oracle query by a secret of its challenger. That of the last bound plants $`n_k/(n_o + 1)`$ keys on average.<sup>proof</sup>

*Proof.* (a) Index encapsulations by key and ordinal, and let game $`j`$ answer $`\mathsf{Test}`$ by fresh strings on the first $`j`$ indices. Games $`j - 1`$ and $`j`$ agree unless index $`j`$ is tested. The reduction plants its key and ciphertext there, makes the other encapsulations to this key itself, and answers $`\mathsf{Test}`$ by its challenge secret. It halts with output 0 if that index is shown or its key is opened, since then it is never tested.

(b), (c) Give each key a *colour*, and let game $`G_c`$ answer $`\mathsf{Test}(e)`$ by a fresh string if the receiver's colour is at most $`c`$. Two reductions plant challenge keys at all keys of colour $`c`$, take each encapsulation to them as a challenge $`(ct_e, K^\ast_e)`$, and halt with output 0 if such a key is opened. Both answer $`\mathsf{Show}(e)`$ by $`K^\ast_e`$. The first answers $`\mathsf{Test}(e)`$ by $`K^\ast_e`$, and the second by a fresh string. With true secrets they play $`G_{c-1}`$ and $`G_c`$. With random secrets they play one game, since no encapsulation is both shown and tested. So the chances of "output 1 and no halt" in $`G_{c-1}`$ and $`G_c`$ differ by at most two advantages.

For (b) each key has a colour of its own. On a halt the two games agree, and the sum has $`n_k`$ steps.

For (c) colours are independent and uniform in $`1, \dots, M`$. A game reads the colour of a key at the first test under it, so it never reads the colour of an opened key. Given a run with $`j`$ opened keys, no halt occurs with chance exactly $`(1 - 1/M)^j`$, in both games. Let the reductions keep an output 1 only with chance $`(1 - 1/M)^{n_o - j}`$. Then each step has $`(1 - 1/M)^{n_o}\lvert P_{c-1} - P_c \rvert \le 2Z`$ on average over $`c`$, and $`M = n_o + 1`$ gives the bound. $`\square`$

The game is the enhanced security of [Han, Liu and Gu, 2021](https://eprint.iacr.org/2021/1146) (Figure 2), with keys drawn on demand. Part (b), proof included, is their Theorem 2. Part (c), like [Bellare, Riepel, Tessaro and Zhang, 2024](https://eprint.iacr.org/2024/1258) following Coron, counts corruptions instead of users. For games in which no hidden secret, such as one challenge bit, is common to the users, their Theorem 4.2 achieves $`e(c+1)`$. In the one-bit case with classical oracles, they reach $`e(c+1)`$ for hashed ElGamal in Theorem 5.5 and, in Theorem 5.8, $`2e(c+1)`$ for one form of the Fujisaki-Okamoto transform built on any perfectly correct and $`\gamma`$-spread encryption scheme, from its IND-CPA security for many keys. The proof above, through its hybrid over colours, settles the one-bit case for any KEM used as a black box. Section 6 of their paper shows that simple black-box reductions, from stateless games and some others, lose about $`c + 1`$ when secret keys can be re-randomized, a premise that is not shown here for ML-KEM. The counting argument in the proof above only works if no key is opened after a test, for by then the game has read the colour of that key. Enumerating small games confirms the count for 8 of 8 players with one and with two opened keys, and finds that it fails for 8 of 8 once a key may be opened after a test.<sup>[computed](../code/calc/security/adaptive-erasure-colours.py)</sup>

Part (c) needs security for many keys. If ML-KEM is used as a black box, this follows from single-key security only by way of a hybrid, which reintroduces the count of ciphertexts, and the uses below read $`Z`$ on many more keys than the static proof does.

**Early values.** Some protocols use an encapsulation before it can be tested: a confirmation, a key for tags, or a hash that binds the key. Let $`F`$ be a random oracle whose inputs name $`ct_e`$, and $`F'`$ another. In the game $`\mathsf{Swap}_+^\beta`$, $`K_e`$ is never returned. Its *late part* $`B_e`$ is the value of $`F`$ under $`K_e`$ at one input that the sender fixes, and all other values of $`F`$ under $`K_e`$ are *early*.

The sender also fixes an address $`\mathsf{ad}_e`$, and $`h_e = F'(\mathsf{ad}_e, B_e)`$. $`\mathsf{Early}(e, x)`$ returns the early value at $`x`$, or $`h_e`$, at any time. $`\mathsf{Show}`$ and $`\mathsf{Test}`$ act on $`B_e`$. If $`\beta = 1`$, a string $`B'_e`$ is drawn ahead for each index, $`F'(\mathsf{ad}_e, B'_e)`$ is set to $`h_e`$ when $`e`$ is made, and $`\mathsf{Test}(e)`$ returns $`B'_e`$. An optional call $`\mathsf{Coins}(e)`$ returns the coins of $`e`$, which is then never tested. A late part that is hashed has 64 bytes.

**Lemma 2** (early values). Draw all keys and ciphertexts ahead, and let both games end at the start if two ciphertexts are equal. Put $`W = n_km2^{-512}`$ and $`\varepsilon_{\mathrm{rp}} = \sqrt{sW} + sW/2`$. The two games differ by at most $`\varepsilon_{\mathrm{swap}}^+ = 2L(\mathsf{Adv} + \varepsilon_{256} + \varepsilon_{\mathrm{rp}}) + n_km\varepsilon_{512}`$, for each of the pairs $`(L, \mathsf{Adv}) = (n_km, \mathsf{Adv}_1)`$, $`(n_k, \mathsf{Adv}_m)`$ and $`(\Lambda(n_o), Z)`$. With the call $`\mathsf{Coins}`$ the first pair holds. So does $`(\Lambda(n_o)\Lambda(n_s), Z)`$, if there are at most $`n_s`$ such calls. If no late part is hashed, the terms in $`2^{-512}`$ go.<sup>proof</sup>

*Proof.* First set the points at $`B'_e`$ in the game with $`\beta = 0`$ too. It never reads $`B'_e`$, so this costs $`n_km\varepsilon_{512}`$ by Never shown. Then take the steps of Lemma 1, with two reductions also in part (a), where a halt comes at $`\mathsf{Coins}`$ too. Between the two reductions the planted secrets $`K^\ast_e`$ are uniform and never read. Never shown cuts the values that the game reads under $`K^\ast_e`$ loose from $`F`$, at the cost $`\varepsilon_{256}`$, so $`B_e`$ is a fresh draw when $`e`$ is made.

Give the point $`(\mathsf{ad}_e, B_e)`$ a fresh value at that time, which costs $`\varepsilon_{\mathrm{rp}}`$ by Theorem 4 of the lift. Now both points get one fresh value at one time, and the game reads $`B_e`$ and $`B'_e`$ first at $`\mathsf{Show}`$ or $`\mathsf{Test}`$. So exchanging their names at each tested index is exact, also for a program that reads all of $`F'`$. Undo the last two steps at the same costs.

For the last pair colour the encapsulations too, and step through pairs of colours. A reduction takes as challenges only the encapsulations of its two colours, makes the others itself, and halts also at $`\mathsf{Coins}(e)`$ if $`e`$ has its colour of encapsulations. That colour is read only at $`\mathsf{Test}(e)`$, so the two chances of no halt multiply. $`\square`$

At $`Q = 2^{128}`$, $`D = 2^{32}`$, $`s = 2^{129}`$ and $`2^{71}`$ ciphertexts, $`\varepsilon_{\mathrm{rp}}`$ is $`2^{-156}`$. For comparison, $`\varepsilon_{256} = 2^{-94}`$.<sup>[computed](../code/calc/security/adaptive-erasure-numbers.py)</sup> For the exchange in the proof, both points must be set afresh. Reprogramming only the point at $`B'_e`$ is detectable: a program that reads $`F'`$ before and after $`e`$ is made can tell which point changed. An exact computation finds distance 0 with both points set afresh and 1/2 with only one (four points, three values).<sup>[computed](../code/calc/security/adaptive-erasure-colours.py)</sup> The reductions record the list of programmed points, and section 3 of the lift names this cost.

## 3. Pair keys

**The set-up.** An *ephemeral key* is an ML-KEM key whose secret half serves one step. Party $`i`$ runs these steps toward its peers $`j`$.

1. *Draw.* Make an ephemeral key $`(\mathit{ek}'_i, \mathit{dk}'_i)`$.
2. *Send.* For each $`j`$ take the key that was delivered as $`\mathit{ek}'_j`$, encapsulate $`K_{ij}`$ to it on coins of its own, and send the ciphertext. Erase the coins, and all that gives them again, in this step.
3. *Receive.* In one step, decapsulate the delivered ciphertexts, form the keys below, and erase $`\mathit{dk}'_i`$, its seed and all KEM secrets.

```math
k^{(i)}_j = F(K_{ij}, i, j, \mathsf{ctx}) \oplus F(K_{ji}, j, i, \mathsf{ctx}) \oplus (\text{further terms}).
```

The context $`\mathsf{ctx}`$ names the run or the committee, both ephemeral keys and all ciphertexts of the pair, as $`i`$ holds them. Each tag under a pair key names its sender and receiver. One of three premises authenticates the peer.

- (A1) While $`i`$ and $`j`$ are honest, $`i`$ encapsulates to a true ephemeral key of $`j`$. The key is *listed*, that is it stands in the committee's description, or it is signed with the task and the line of $`j`$.
- (A2) The further terms hold $`F(K^\circ_{ij}, i, j, \mathsf{ctx})`$ under a label of their own, for an encapsulation $`K^\circ_{ij}`$ to an authentic lasting key of $`j`$. Its coins are independent of those of $`K_{ij}`$, and coins and secret are erased as above.
- (A3) Keys are authentic as in (A1), and each ciphertext is signed with the names and the ephemeral keys of both ends, which the receiver compares with those it holds.

**Which secrets are tested.** A party *uses* its key toward $`j`$ when it first reads the key for anything but a test of a tag from $`j`$ under a key that is not yet firm. Take an encapsulation $`e`$ from honest $`a`$ to an ephemeral key that $`b`$ drew for the task and the line at which $`a`$ meets it, a *true* key. (The network under (A2), or a corrupt line that signs a copy, can also list a key that $`b`$ drew for another task or line. An encapsulation to it is shown at once, so the player makes it itself and it does not count in $`m`$. The same holds for an encapsulation toward a party that has fallen. A lasting key that the network lists as ephemeral gets a ciphertext on coins of its own, which the player makes itself, and the two terms have different labels.) It is *tested* at the first time when $`b`$ has done step 3, if by then neither has fallen and $`a`$ has not used the key that reads $`K_e`$. Otherwise it is shown, at the fall or at that use. The key of $`i`$ toward $`j`$ is *firm* from the time when it has a term under a tested secret that one of $`i, j`$ sent to the other.

**Lemma 3** (what is firm). Let $`i`$ and $`j`$ be honest when $`i`$ uses $`k^{(i)}_j`$, and let no signature be forged and no ciphertext be delivered before it is made.
- (a) If $`j`$ has not used its key, made its ciphertext for the true $`\mathit{ek}'_i`$, and this ciphertext reached $`i`$, the key is firm by $`K_{ji}`$.
- (b) If $`j`$ has done step 3 and $`i`$ encapsulated to the true $`\mathit{ek}'_j`$, the key is firm by $`K_{ij}`$.
- (c) If the key is not firm, then $`j`$ never holds the context of $`i`$. We call such a key *loose*. Under (A3) no key is loose.<sup>proof</sup>

*Proof.* (a) Party $`i`$ has done step 3 before its use, so $`K_{ji}`$ was tested then. (b) $`K_{ij}`$ was tested at step 3 of $`j`$, or at its making if that came later, since $`i`$ had not used it. (c) Let both contexts be equal, so all keys and ciphertexts are true. If $`j`$ has not done step 3 it has not used its key, and (a) applies, since its ciphertext was made before it was delivered. Else (b) applies. Under (A3), $`i`$ holds a ciphertext that the owner of $`\mathit{ek}'_j`$ made for $`i`$ and its true key, and the same two cases apply. $`\square`$

No violation of parts (a) to (c) of Lemma 3 under (A1) to (A3) turns up in an exhaustive search over all schedules of two parties with one or two runs each, and a search over three parties with copied ciphertexts and a corruption (221,164 states) turns up no violation of part (c) under (A1).<sup>[computed](../code/calc/security/adaptive-erasure-schedules.py)</sup> The search does not run any KEM: it tracks the bookkeeping of section 3 purely on names. The conditions of the lemma are needed, as the search also shows. In five cases it finds a schedule that places a secret under a key that can still be opened: without the erasure of the key or of the coins, with coins kept until the key is used and no wait for the peer's tag, with pads under the sent secret, with a test before the erasure, and when a secret of another pair counts (528 states). That last case explains why a secret of another pair must not make a key firm. Under (A1) the network can deliver to $`b`$ a copy of $`ct_{ab}`$ in the name of an honest $`c`$. Party $`b`$ uses its key toward $`c`$ before $`c`$ has done step 3, and $`K_{bc}`$ is thereby shown. A corruption of $`a`$ between its steps 2 and 3 shows $`K_{ab}`$. In the game of Theorem 1, this key is then left with no hidden term while both ends are honest.

**Uniform pair keys.** In this game each firm key is a uniform string, drawn ahead by index and independent of the oracles and of all KEM items. Two ends hold one string if their contexts are equal, and independent strings if not. A key is given to the adversary when one of its ends falls, and is then *exposed*. A loose key is given to it at the first use. Until a key is firm or exposed, $`i`$ refuses each tag from $`j`$ under it. An exposed key is given with its terms, and a corruption that shows a tested string also gives each term under this string.

Let $`p_{\mathrm{unif}}`$ be the chance of the event in this game for the adversary that runs the real one and sets the entries under each string that a fall shows. It has the same slots and layers. The design's own step for uniform keys (Lemma N0-Q, part 3) leads from here to its ideal keys, in a root form $`(x_U, e_U)`$.

An input names at most two ciphertexts under one label. Let $`n_{\mathrm{ct}}`$ count honest ciphertexts and $`n_t`$ tags of 256 bits that honest parties test, let $`\delta_{\mathsf{kem}}`$ be as in Lemma N0 and $`\delta_{\mathrm{ct}}`$ as in Lemma N0-Q, over all $`n_km`$ places and under (A2) those of the lasting keys too, and put

```math
x_K = 2\sqrt{DQ2^{-255}}, \qquad \varepsilon_{\mathrm{tag}} = \Bigl(x_K + x_U + \sqrt{n2^{-255} + e_U + n_t2^{-256}}\Bigr)^2 .
```

**Theorem 1.** In the class memory, for each efficient event and each quantum adversary,

```math
p_{\mathrm{real}} \le \mathrm{Kem}^\ast + \Bigl(\sqrt{p_{\mathrm{unif}} + n2^{-255}} + x_K\Bigr)^2, \qquad \mathrm{Kem}^\ast = n_{\mathrm{ct}}\delta_{\mathsf{kem}} + \delta_{\mathrm{ct}} + \varepsilon_{\mathrm{auth}} + \varepsilon_{\mathrm{swap}} .
```

Here $`\varepsilon_{\mathrm{swap}}`$ is read on the ephemeral keys, and $`n_o`$ counts those whose holder falls between steps 1 and 3. The term $`\varepsilon_{\mathrm{auth}}`$ holds $`N_{\mathrm{id}}\mathsf{Adv}^{\mathrm{euf}}`$ where signatures serve, for $`N_{\mathrm{id}}`$ identity keys. Under (A1) and (A2) it also holds $`\min\lbrace n_k(\mathsf{Adv}_m + \varepsilon_{\mathrm{tag}}), \Lambda(n_o)(Z + \varepsilon_{\mathrm{tag}})\rbrace`$, read on the ephemeral keys under (A1), and under (A2) on the lasting keys, with all falls of their holders counted in $`n_o`$. In $`\varepsilon_{\mathrm{tag}}`$ the pair $`(x_U, e_U)`$ is read on the keys under the secrets that one reduction plants. The count $`m`$ holds all encapsulations of honest runs to one true key while its holder is not fallen, those of runs in which the key was replayed too.<sup>proof</sup>

*Proof.* *Step 1.* Stop at a forged signature (Lemma R of the tools). Let a receiver of an honest ciphertext take the sender's secret, and stop if a ciphertext is delivered before it is made, or at the start if two places, drawn ahead, have equal ciphertexts.

*Step 2: tags.* Let $`\mathsf{Forge}`$ be the first time when honest $`a`$ accepts, under a key that is neither firm nor exposed, a tag in the name of honest $`b`$. The key has a term under $`K_e`$, for the encapsulation $`e`$ of $`a`$ to an authentic key of $`b`$. Colour the keys of that kind with $`M = n_o + 1`$ colours. A reduction plants challenge keys at colour 1, uses the challenge secrets in all honest code, halts if such a key is opened, and outputs 1 at $`\mathsf{Forge}`$ if the key of $`b`$ has colour 1. With true secrets it plays the real game, which reads no colour, and the key of $`b`$ is not open at that time. So it outputs 1 with chance at least $`\Pr[\mathsf{Forge}]/\Lambda(n_o)`$.

With random secrets apply the rule Hide to these secrets, and then the design's step to the keys under them. Party $`b`$ has not formed this key. If $`a`$ has used it, this is Lemma 3 (c), and if not, $`K_{ab}`$ would have been tested at step 3 of $`b`$. So the term is an entry that only $`a`$ has read, the tag is a fresh value, and the output is 1 with chance at most $`\varepsilon_{\mathrm{tag}}`$. One colour for each key gives the other bound. From here such tags are refused.

*Step 3: the swap.* The whole game is now a player of $`\mathsf{Swap}`$. It calls $`\mathsf{Open}`$ when the holder of a live ephemeral key falls, and $`\mathsf{Test}`$ and $`\mathsf{Show}`$ as the rule above says. Before either call no code needs $`K_e`$, since tags under a key that is neither firm nor exposed are refused, and a test under a firm key is a use. A copy of $`ct_e`$ in the name of another sender meets the tested or shown secret at an input with other names. Lasting keys are the player's own. After its step 3 a party holds no KEM item, and before it a fall shows $`\mathit{dk}'`$ and the secrets that it sent. Lemma 1 makes all tested secrets uniform.

*Step 4: tables.* Draw all keys and ciphertexts ahead, and for each index the string that a test will return. Apply Hide to the inputs that hold such a string beside its ciphertext. Each string is in this set from the start, and leaves it only when its sender falls with it in memory. In the table game honest code reads the entries under these strings, and no query does.

A firm key has such an entry as a term, at an input that names its two ends and its context, and the string is still hidden when the key becomes firm. So the key is a fresh draw, which can be made ahead by index. The entry can show only after an end has fallen. Handing out loose and exposed keys can only help the adversary. $`\square`$

**Two additions.** With early values each end derives the values that it needs and erases $`K_e`$, the sender in step 2 and the receiver in step 3, so that no fall shows $`K_e`$. Then $`\varepsilon_{\mathrm{swap}}^+`$ takes the place of $`\varepsilon_{\mathrm{swap}}`$, and step 4 hides each string $`B'_e`$ until an end that keeps it falls or discloses it. The keys under it are then exposed. If a party derives seed and coins from a lasting secret and a fresh string of 64 bytes, each string on the way must be gone by the end of step 2. One more use of Hide for each layer then comes first, at $`2^{-512}`$ for each string, and the bound has the static shape $`(\sqrt{p + \mathrm{Kem}^\ast} + X)^2`$.

Theorem 1 hands each design one obligation: its proof must tolerate loose keys. Two questions fall to the design's argument. (L1) Does each party that has a loose key toward an honest $`j`$ stop at a tag from $`j`$ before sending anything that the proof hides behind that key? (L2) Can the simulator run real code until each honest party whose dealing counts has passed such tags? If the answer to both is yes, each loose key of these parties from then on leads to a fallen party, and so is an exposed key that was shown early.

A corruption before the erasure is no different from one at any other time: the party concerned counts as corrupted. In the bound, the party adds its live ephemeral keys to $`n_o`$ and nothing more. Theorem 1 assumes erasure of memory, and for a listed key, which waits on disk from its drawing, erasure of the disk too. Nothing can show that an erasure took place. The theorem says nothing about a copy of $`\mathit{dk}'`$ that outlives step 3, whether in a backup, a swap page or a copied process.

**One half.** If secrets flow only from $`i`$ to $`j`$, one half serves: $`j`$ encapsulates to $`\mathit{ek}'_i`$, and $`i`$ pads under the secret that it received. It takes (A3) and one more rule: $`j`$ reads this key only on a message that $`i`$ signs after its step 3. The sender of the secrets is the *receiver* of the ciphertext.

**An echo in place of a half.** If $`i`$ has no ephemeral key, it waits for a tag of $`j`$, sent after step 3 of $`j`$, and case (b) of Lemma 3 makes its key firm. The tests before that tag are no use of the key. The key of $`j`$ toward $`i`$ can still be loose, so $`j`$ needs (L1).

## 4. Where ephemeral keys come from

In the *signed* form the ephemeral key goes with the first message, signed under an ML-DSA-87 identity key on task, line and nonce, which meets (A1). It adds one round unless nonces come first, and 1,568 + 4,627 bytes sent. The dealings of Varve use this form with [the keys of their specification](../specs/varve.md#2-the-log-and-the-process). The long-term ML-DSA-65 key signs the join that carries the session keys, and [the bound on seeds](adaptive-seed.md#2-quantum-queries) already holds its term. The ML-DSA-87 session key signs the ciphertexts on the list of joins, which meets (A3).

Nothing in a task is fresh, and the task recurs with each retry. Because of this, the network can keep the holder of a key waiting, list the key in all $`r`$ runs on the task, and afterwards choose which run continues. All these ciphertexts count in $`m`$, as any of them may turn out to be the tested one, and under (A1) only these prevent forged tags. The network can also leave many runs of one place open until that place is corrupted. Two rules, given next, bound these counts and add no round.

- (B1) *One ciphertext.* A place encapsulates at most once to an ephemeral key in each of its roles, old or new. Before a ciphertext leaves, its host writes a hash of the key, its own place and its role to disk, and it keeps this record while the place lives. For signed keys a serial number under the signature serves, raised on the signer's disk before the key leaves, with the highest number and a window of used numbers for each peer and own role. A number below the window counts as spent, and the window keeps its size.
- (B2) *Few keys.* A place holds at most $`\ell`$ live ephemeral keys, and at this cap ends the oldest run that holds one before it draws another.

Then $`m`$ is at most the number $`g`$ of roles, other than the holder's, that a task names, and $`n_o`$ is at most $`\ell`$ times the number of corruptions.<sup>proof</sup> An encapsulation counts in $`m`$ only if it is addressed to a true key. Hence it comes from an honest place in a role named by the task of this key. Across all retries and restarts, (B1) allows each such role at most one. A key counts in $`n_o`$ only if it is live when its holder falls. By (B2), a fall finds at most $`\ell`$ live keys at the place that falls. Because a listed key may also appear in other lists, the cap on $`m`$ for a listed key is [a premise](adaptive-late-committees.md#4-keys-caps-and-copies). Both rules bind ephemeral keys alone: under (A2) the term on the lasting keys counts all falls of their holders and all ciphertexts that such a key gets in its life. A record kept only in memory multiplies $`m`$ by the number of a sender's restarts plus one. A replayed signature leads either to an erased key or to another live run of $`j`$ on this task. Both are true keys, whose ciphertexts are capped by (B1). Varve's dealings need no record, because each of their steps runs once per key. The signature costs $`\log_2 N_{\mathrm{id}}`$ bits, which ML-DSA-87 absorbs and ML-DSA-65 does not.

**Inputs.** Table A is a [table of inputs](../specs/definitions.md#descriptions-inputs-and-parameter-sets) for the set-up of section 3 in the signed form. [The table for the dealings of Varve](adaptive-seed.md#21-bounds-with-no-root) lists the steps that they add or change, and goes before Table A where the two differ. A refusal ends the run at this party, which erases as at a drop, unless a row says otherwise.

**Table A.** The set-up of section 3 in the signed form.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| admit a task | form, with the kind of record | trusted | from the operator, with the description and for the life of the place; the task names it, and the two are equal; both committees of a move have one form |
| | peers, numbers, roles, their identity keys | as the base | from descriptions that the party holds; the identity key stands for the ML-KEM key in each test, label and erasure of the design |
| draw | 64 fresh bytes | trusted | its own source, after all tests on the task; they give the seed of $`\mathit{dk}'_i`$ and the source of coins under labels of their own; nothing that is sent, stored or kept gives these again |
| | live keys | formed | fewer than $`\ell`$, by (B2) |
| | serial number, where it serves | formed | above the last one on disk, and written there first |
| send | list | formed | one entry for each number of the run; its own entry is equal |
| | signed key | tested | signature under the identity key of line $`j`$, with a label of its own, on task, number, nonce, serial number and key; it names no receiver, since it serves all peers, and no run, since it comes first |
| | each key | tested | the input check of FIPS 203; the key, or its serial number where one serves, is unspent in the record of (B1) for this place and role, and is marked in this act |
| | coins | formed | an input of its own for each ciphertext, fixed by the run, both ends and the receiver's key; erased in this act, with all that gives them |
| receive | ciphertexts | free; tested under (A3) | one for each own key from each peer that task and list give, with the input check; under (A3) signed by line $`j`$ with both names and both ephemeral keys as this party holds them |
| | $`\mathsf{ctx}`$, pair keys | formed | $`\mathsf{ctx}`$ lists keys and ciphertexts by number; $`\mathit{dk}'_i`$, its seed and all KEM secrets are erased in this act, at each party of the run |
| test a tag | tag | tested | under its own key toward the sender, on label, sender, receiver and its own view |
| drop | a refusal, (B2), a deadline, the end of its place | formed | the run ends, and its KEM items in memory are erased |
| start again | record, serial number | trusted | its own disk, which is never restored; no run comes back |

*Free fields.* A false key or ciphertext changes $`\mathsf{ctx}`$ at one end, so Lemma 3 makes the pair key firm or loose. A refusal on a key or on a form reads public values. A refused tag ends the run and counts in $`n_t`$. Refused and dropped runs count in $`n_k`$.

## 5. The dealings of Varve

This section gives a variant of the dealings of Varve, in the signed form, that reverses their direction, with one half and one new step in each session. It argues that the result is charged $`\varepsilon_{\mathrm{swap}}^+`$ of Lemma 2, and [the proof on the secrecy of seeds](adaptive-seed.md) uses this step.<sup>sketch</sup>

A Varve dealer pads under a secret it has just sent and holds on to the coins so that it can answer complaints. Taking one half reverses this direction ([specification](../specs/varve.md#3-dealing)).

1. A process hashes its fresh bytes into three seeds and erases them at once: the seed that the unmodified dealings draw, one for the ML-KEM session key and one for the coins of step 2.
2. *Keys*, a new step after Join. Member $`j`$ encapsulates to the session key of each other member $`i`$ and sets the late part $`B_{ji} = H(\mathsf{late}; \text{digest of the list of joins}, j, i, ct_{ji}, K_{ji})`$, of 64 bytes. Its digest names the list, $`j`$ and $`i`$ too. It posts the ciphertexts with a digest of each late part, signed on the list of joins, and erases the coins, their seed and the shared secrets.
3. The members are the parties whose first signed post on this list of joins is whole, well formed and on the log at the deadline, at least $`T`$, and $`\mathsf{sid}`$ hashes these posts too. Step 10 of the session stores, serves and tests them with the join list.
4. *Deal.* Dealer $`i`$ needs, for each member, the ciphertext at its own place under that member's signature on its own list of joins, from the post that $`\mathsf{sid}`$ hashes. If one is missing, it posts nothing. It decapsulates, forms the late parts, tests the digests, and erases its ML-KEM session key, the seed of this key and each decapsulated secret. The stream of $`j`$ reads $`B_{ji}`$, and a part holds no ciphertext. If a digest fails on two decapsulations, the dealer draws a string, puts it in the part in the clear, and uses it in place of $`B_{ji}`$. At more than $`f`$ failed digests it posts nothing. Member $`j`$ and each judge of an answer run $`\mathsf{Check}`$ under the string if the part holds one, and else under $`B_{ji}`$.
5. *Answer.* The dealer posts the part, and $`B_{ji}`$ if the part holds no string. It passes if the part has its digest in the header and $`\mathsf{Check}`$ passes under the key of step 4, and $`B_{ji}`$ must meet the digest in the post of $`j`$ that $`\mathsf{sid}`$ hashes.

[A table](adaptive-seed.md#21-bounds-with-no-root) lists the inputs and tests of these steps. A member reads $`B_{ji}`$ only on a post that $`i`$ signed under its $`\mathsf{sid}`$. An honest dealer opens the point of an honest member only after a failed decapsulation, a forgery, or a collision of digests or of session keys. The steps have two details that cannot be dropped. Counting withheld or altered data as a failed digest would let one point beyond $`f`$ open each dealer. The input of $`B_{ji}`$ or that of its digest must name the sender, and in step 2 both do. If neither named it, a corrupt member could post a copy of the ciphertext and digest of an honest $`j`$ and complain, and the answer would open the point of $`j`$.

The dealings pay $`\varepsilon_{\mathrm{swap}}^+`$, and tested parts take the place of the shared keys among the layers of step 1 of [Theorem 2 there](adaptive-seed.md#2-quantum-queries), under part 3 of Lemma N0-Q.<sup>sketch</sup> Files go to a party that is absent, under its lasting key, and keep the root term on $`N^2`$ places a session. So does a message that is sealed to a Varve key, since its key opens by design.

## 6. Limits

- (B1) requires a durable write before ciphertexts are sent. (B2) allows new runs to end old ones. Because the record is not publicly verifiable, a corrupt party can sign a number that honest peers have spent and a coordinator has not seen. Afterwards they stop and appear silent, and no step here says how this is judged.
- The number of falls between steps 1 and 3 is a premise that no party counts. For a listed key the count runs from the drawing of the key, which may be long before the run.
- Theorem 1 takes fresh bytes from a secret source. Repeated sources, copied processes and restored stores lie outside it.
- Theorem 1 opens an ephemeral key only at a fall of its holder. It does not cover a protocol that shows a decapsulation key or its seed in a dispute while peers pad or tag under that key, where one provoked dispute lets the adversary act as this party, or a protocol that erases only at the end of the run.
- Uniform keys that open later keep their root term $`(x_U, e_U)`$.
- Replacing a KEM secret by an oracle output and erasing it hides nothing while the decapsulation key lives, since that key opens the recorded ciphertext.

## Credit

Establishing a key, erasing, and then using it is the order that [Beaver and Haber, 1992](https://doi.org/10.1007/3-540-47555-9_26) use. The reasoning behind forward secrecy in key exchange from KEMs is that a receiver can do without an echo. For such key exchange the usual pattern is a signed ephemeral key, which [Han et al., 2021](https://eprint.iacr.org/2021/863) describe in section 1.1. With the bookkeeping of firm and loose keys, the echoes already present in protocols can do this work.
