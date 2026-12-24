# Majority Moulin for changing committees under adaptive corruption

This file proves [majority Moulin for changing committees](../specs/moulin-majority-ahead.md) secure under adaptive corruption. Under adaptive corruption the adversary picks which parties to corrupt as the run proceeds and reads everything those parties ever held. Keys are produced by a dealerless distributed key generation, and queries to the cell hash may be classical or quantum. The proof covers sections 1 to 8 of the specification, as well as the variant of its section 10 with signed key runs and kept encapsulations. It establishes Theorems 7 to 11 together with their supporting lemmas. Section 10 adds a table listing every input of the on-chain steps alongside its test. None of what this file adds to the base proof is covered by a Lean theorem.

We build on the [adaptive proof of majority Moulin](adaptive-moulin-majority.md), referred to here as the *base proof*, and on the [shared tools](adaptive-tools.md). We keep the base proof's game, premises and notation, and continue its numbering (Theorems 1 to 6, Lemmas 1 to 9). The argument first works over ideal keys. Through a game with the signing functionality, it reaches the base proof's premises (P1) to (P3). Moving to concrete bytes then adds one ML-KEM IND-CCA advantage per group of encapsulations. These results are relied on by [majority Moulin](moulin-majority.md), [moulin-strong.md](moulin-strong.md), [key-moves-by-rows.md](key-moves-by-rows.md) (which transfers sections 1.1, 1.2, 2, 6, 7, 9, 10 and 11 and Theorems 8 and 10 to Yedoma's key move), [lists named late](adaptive-late-committees.md) and the [specification](../specs/moulin-majority-ahead.md).

A corrupted party is said to *fall*. The base proof accounts for the past of a fallen party by moving polynomials that vanish on the corrupt set. With changing committees, that argument faces three obstacles:

- Each stored share is an entire row, with every cell bound by a hash.
- An honest party may open its key-generation secrets after the key has already entered the proof.
- Parties exchange messages outside runs, in repairs and claims, and other parties store and erase based on what they receive.

None of the three adds a cost to the core. Rows are moved by symmetric polynomials. A salted hash is a table entry that can be redirected to another cell. A key stays live only if every party that opened its secrets falls.

The overhead is in the machinery. Both the row test and the test of a repaired cell lose the number of possible honest sets on both sides, a loss that the fields of degree 16 and 32 absorb. Batched checks lose a similar union in [Shoup and Smart, 2024](https://eprint.iacr.org/2023/536) (Theorem 5.1). Under adaptive corruption they lose it in [Groth and Shoup, 2023](https://eprint.iacr.org/2023/1175) (Remark 5.2).

The ML-KEM term ranges over every batch and every repair, and it includes a guess among the ciphertexts of key runs. In the variant with signed key runs and kept encapsulations, both counts are replaced by pairs of places and restarts. That variant incurs one forgery term per link key.

The proof further depends on five rules of the specification that are relevant only when keys are renewed or shares erased (section 1.2). For four of these we show an attack on the protocol with the rule removed.

## 1. The game and the theorems

### 1.1 The game

A *place* is a committee with an index. It is a party of the game, with its own KEM key, link key, salt key and hedge and its own requests, and it falls as a whole. In a resharing a place has an old or a new *role*, or both when a committee reshares to itself. A validator that sits in two committees has two places, and the adversary may take them one after the other. $`C_K(\mathsf{t})`$ is the set of places of $`K`$ that have fallen by time $`\mathsf{t}`$. In a resharing we write $`C`$ for the old committee and $`C'`$ for the new one. Where lists stand before keys are drawn, a line with keys counts as fallen from the start unless one honest party drew all its listed keys for it. On a chain keys are drawn before their list is named, and lines are own, pending, copies or foreign as in section 2 of [lists named late](adaptive-late-committees.md#2-the-game). A copy and a foreign line count as fallen, and a line that never becomes own is not sound. A filler does not count as fallen, is not sound and holds nothing. [Theorem 2 there](adaptive-late-committees.md#6-changing-committees) carries the theorems below to this game, under its (L1) and (L3) and with each $`r_\gamma`$ set before its key is shown.

The adversary is the network and each coordinator. In Theorems 7 and 8 it also gives all approvals and admissions, within one bound.

- (B) Each committee that an honest party admits for a key generation or on either side of a resharing, or in which it repairs a share, has at most $`f`$ places that ever fall.

A key *counts* if some party passed the last commit point of its generation while honest. *Signed* is read as in the base proof. A share in memory, or a stored row with its sheet, is *true* if it lies on the one sharing that its name stands for. This is a sharing of degree $`f`$ of the vector $`\mathbf{k}`$ of a key that counts, with $`\mathbf{t} = \bar{\mathbf{A}}\mathbf{s}`$ and a passed key test. A true row is also a row of one symmetric polynomial $`M`$.

$`Q_{\mathrm{kg}}`$ counts the identifiers $`\mathsf{rid}`$ of key generations under which an honest party passes the commit point of the check, and $`Q_{\mathrm{rs}}`$ those of resharings under which an honest old party sends its shares of the coins. Put $`\ell_h = (f+1)N'^2 Q_{\mathrm{rs}}`$, let $`Q`$ count all calls of the hash of cells, honest ones too, and put

```math
\varepsilon_{\mathrm{row}} = \mathsf{n}(N, f)\mathsf{n}(N', f')N'^2\varepsilon_1, \qquad \mathrm{Leaf} = \begin{cases} (Q^2 + Q\ell_h)2^{-640} & \text{classical queries,} \\
23\ell_h(Q + \ell_h)2^{-320} + 296(Q + \ell_h + 2)^3 2^{-640} & \text{quantum queries.}\end{cases}
```

### 1.2 Five rules

| Rule | What fails without it |
|-|-|
| (R1) A request of a repair goes to one place, under the KEM key of that place. The claims and cells of the answer count only for that place. A place answers only on sharings of its own committee, under its own keys. | A key that was read in one committee plants claims in another, and the key is lost (section 10) |
| (R2) A coordinator keeps findings by place. | An honest party is identified (section 9) |
| (R3) A list that has voted and is named again after other voters does not count as voters again, and keeps its standing and its last vote from its first interval. A view misses no last block below its height that changed the voters. | Two committees supersede each other, and the key is lost (section 10) |
| (R4) A new party discloses nothing after its echo of round 6, although its salt key could form the salts again. | The hashes bind cells between honest parties, and the simulation fails. We know no attack |
| (R5) A place erases only when its committee is superseded in its view, whether its validator stays or leaves. | A committee erases itself on true claims, with no fault (section 10) |

Tables A to D in section 10 list each input of these steps with its test.

### 1.3 The theorems

**Theorem 7** (keys). Under (B), (R1) and (R4), over ideal keys, a forgery or a recovered key or share for a key that counts has chance at most

```math
Q_{\mathrm{run}}\varepsilon_{\mathrm{chk}} + Q_{\mathrm{rs}}\varepsilon_{\mathrm{row}} + \mathrm{Leaf} + F_{\mathrm{smp}}p_{\mathrm{sig}} .
```

That some party, while honest, keeps in memory or stores a share that is not true has chance at most the first three terms plus $`Q_{\mathrm{kg}}(f+1)2^{-146}`$. On bytes Theorem 2 of the base proof holds with $`\mathrm{Col}`$ and $`X`$ as in section 2 and with

```math
\mathrm{Kem} = \sum_{\gamma}\bigl(\mathsf{Adv}^{\text{IND-CCA}}_{r_\gamma} + 4Q2^{-256}\bigr).
```

A *slot* is one encapsulation that may be made, and the sum runs over *groups* $`\gamma`$ of slots that are exposed together, the cells of [the weak tests](adaptive-quantum-kem.md#1-the-setting-and-the-theorem). All slots of batches, requests and answers from one sender to one honest key form a group, with a cap $`r_\gamma`$ of its own. Each slot of a key run is a group with $`r_\gamma = 1`$, indexed by the key and an ordinal.<sup>[proof](#8-proof-of-theorem-7)</sup>

**Theorem 8** (identification). Add (R2), Tables B and C of section 10, one honest coordinator, and the premises of section 9 of majority Moulin on channels, under the keys that these tables name. No place outside $`C_K(\mathsf{t})`$ is identified at time $`\mathsf{t}`$, and each dispute pair meets $`C_K(\mathsf{t})`$, except with chance $`2Q_{\mathrm{run}}\varepsilon_{\mathrm{chk}} + Q_{\mathrm{rs}}\varepsilon_{\mathrm{row}} + \mathrm{Leaf} + Q_{\mathrm{kg}}(f+1)2^{-146}`$ over ideal keys. On bytes Theorem 2 applies, and $`n_{\mathrm{ek}}\varepsilon_{\mathrm{cor}}`$ is added, where $`n_{\mathrm{ek}}`$ counts honest KEM keys and $`\varepsilon_{\mathrm{cor}}`$ is the [static term](moulin-majority.md#8-the-variants) for failures under chosen coins. Outside these events, let $`j \le N - T`$ places ever fall or come late, with $`j`$ read at the end. Under the rows of Table D on picks and queues, at one coordinator, job and sharing with no restart, at most $`j + 1`$ batches fail with a finding or for want of a cover, or $`2j + 1`$ if the first queue holds another place.<sup>[proof](#9-identification)</sup>

Identification retains the heuristic treatment of ML-KEM's failure rate.

For the next two theorems the chain gives the approvals, by sections 7 and 8 of the specification, read with Tables A and B of section 10, and one premise takes the place of (B).

- (V) The views of honest parties hold only final blocks of one chain. Each committee that the genesis block or a last block names, the voters of epoch 0 among them, has at most $`f`$ places that ever fall. An operator is honest for a place while this place has not fallen, and hands a client only the value of such a place. It brings $`\mathit{tr}`$ to a new place only from a place of its own on the same setting that has not fallen, and otherwise takes it anew as a later operator. For each of its places in the first committee it names one key. A name states the setting and the line, counts for this line alone, and counts toward the $`T`$ of the first committee. Its word on $`\mathit{tr}`$ is of another kind than a name, and holds the value that it has entered for this place. Names and words pass between operators on authentic channels, and count only from the operator whose name stands in their line. No name or word counts for a filler.

A line that repeats a key of a line of its name in an earlier list that counts is a copy and counts as fallen, so (V) asks that the chain never carry keys over, also when it replaces a next committee.

**Theorem 9** (only final blocks). Under (V), (R1) and (R4), honest operators enter one $`\mathit{tr}`$. A valid signature under the key with this $`\mathit{tr}`$, on a message that is no final block at a due height, has at most the chance of Theorem 7, with its term for shares that are not true.<sup>[proof](#10-claims-and-erasure-on-a-chain)</sup>

Theorem 9 concerns safety alone; finality, links and operators are premises (Section 12).

Call a place *sound* if it has listed keys, never falls, and keeps its disk and its signer until (R5) erases it. The rules on staying give the last if each named next committee votes next. A *trigger* for $`K`$ is the event that a sharing with $`\mathit{tr}`$ on $`K`$ is established at an honest party whose view shows that $`K`$ has voted. The entry of $`\mathit{tr}`$ by an honest operator counts as a trigger for the first committee.

**Theorem 10** (no loss). Add (R3) and (R5), and let each committee that gets a trigger have at most $`g \le N - T`$ places that are not sound. Outside the events of Theorem 7, at each time after an honest operator has entered $`\mathit{tr}`$ there are a committee and a sharing on it, with $`\mathit{tr}`$, such that $`T - g \ge f + 1`$ sound places have stored true rows, and all sound places keep their keys. This assumes nothing of the network or of clocks, and claims need not expire. Let $`K`$ be the greatest committee with a trigger. If the views of its sound places show that it has voted, their views grow, messages flow among them on authenticated links that deliver each message at most once and no request after a newer one, none of them restarts and no higher committee gets a trigger meanwhile, three rounds of requests give all $`N - g \ge T`$ of them their rows, and four if one of them restarted before these rounds. Here the rates of section 7 (Table D) count places and not names, at both ends: each place keeps its own count for each asking place, as the link key of that line proves it. A place keeps the claims of each line as Table B says, and passing cells until it stores its row, and a round waits until the rates have room.<sup>[proof](#10-claims-and-erasure-on-a-chain)</sup>

Beyond these rounds of repair, Theorem 10 claims no progress; Section 12 lists what it leaves open.

**Theorem 11** (signed key runs and kept encapsulations). Theorems 7 to 10 hold with signed key runs, and with kept encapsulations beside them. All slots from one sender to one key form one group in $`\mathrm{Kem}`$, and the bound on bytes gains $`n_{\mathrm{lk}}\mathsf{Adv}^{\text{EUF-CMA}}`$ for $`n_{\mathrm{lk}}`$ honest link keys of ML-DSA-87, inside $`\mathrm{Col}`$ for quantum queries. With kept encapsulations $`r_\gamma`$ is at most two more than the restarts of the sender, [for each list](adaptive-late-committees.md#6-changing-committees) that may still prove to be the key's own.<sup>[proof](#11-signed-key-runs-and-kept-encapsulations)</sup>

**Table 1.** $`\log_2`$ of the terms.<sup>[computed](../code/calc/security/adaptive-ahead-rows.py)</sup> The rows for $`\mathrm{Kem}`$ are estimates as in Table 2 of the base proof, at $`Q = 2^{128}`$ and depth $`2^{32}`$.

| Term | Setting | Value |
|-|-|-|
| $`\varepsilon_{\mathrm{chk}}`$; $`\varepsilon_{\mathrm{row}}`$ | 25 parties | $`-308`$; $`-639`$ |
| | 100 parties | $`-240`$; $`-499`$ |
| | 128 parties | $`-215`$; $`-447`$ |
| $`\mathrm{Leaf}`$, $`2^{22}`$ resharings among 128 | $`2^{128}`$ queries, classical; quantum | $`-384`$; $`-146`$ |
| | $`2^{180}`$ queries, classical; quantum | $`-280`$; $`-91`$ |
| $`\mathrm{Kem}`$ alone; in Theorem 2 | $`2^{50.2}`$ slots: 25 parties, one committee, a cap of $`2^{41}`$ on each of 600 groups | $`-43.8`$; $`-36.8`$ |
| | $`2^{52}`$ slots in key runs | $`-42.0`$; $`-35.0`$ |
| | $`2^{71}`$ slots | $`-23.0`$; $`-16.0`$ |
| | $`2^{40.3}`$ slots, signed key runs and kept encapsulations, $`2^{13}`$ committees of 100, no restart, if the chain lists a key once | $`-53.7`$; $`-46.7`$ |
| | $`2^{53.3}`$ slots: the same, if $`2^{13}`$ lists may show one key | $`-40.7`$; $`-33.7`$ |
| | priced on the $`2^{39.3}`$ ciphertexts made | $`-54.7`$; $`-47.7`$ |
| | priced on $`2^{32}`$ ciphertexts, a count that the rules do not give | $`-62.0`$; $`-55.0`$ |

The estimate reads only the number $`\sum_\gamma r_\gamma`$ of slots. With keys for each committee the caps must follow the lives of the keys, since one cap for all pairs would count far more slots than ciphertexts are made. In the form with signed key runs and kept encapsulations the adversary picks which committees meet, so the groups are all pairs of places that may meet. The last two rows take [Theorem K3 on places that join late](adaptive-quantum-kem-draws.md#1-places-that-join-late).

For quantum queries, the term $`\mathrm{Kem}`$ under the factor $`c_D^2`$ leads; section 12 counts how cheating coordinators can raise the ciphertexts made.

## 2. Keys

As in section 3.1 of the base proof we pass to tables, by Lemma N0 of the tools or by weak tests. The keys derive from each other with no cycle, and Table 2 says when each is exposed.

**Table 2.** Exposure. Each key but a run key is also exposed with the key above it.

| Key | Exposed when |
|-|-|
| $`\mathit{ss}_{ij}`$ of a batch, a request or an answer | $`i`$ or $`j`$ falls |
| $`\mathit{ss}_{ij}`$ of a key run | $`i`$ or $`j`$ falls, or $`i`$ reveals its coins |
| half $`R_{ij}`$ | also when $`i`$ discloses |
| tag key $`U_{ij}`$ | also when $`i`$ complains of $`j`$ |
| run key at $`i`$ toward $`j`$ | $`R_{ij}`$ and the half that $`i`$ derived from the ciphertext it got are both exposed or the adversary's own |
| seed | its owner falls or discloses, or an audit opens it |
| salt key, hedge | its owner falls |
| salt of $`j`$ for $`u`$ | $`j`$ or $`u`$ falls, or $`j`$ discloses in that run |

**The term $`\mathrm{Kem}`$.** The coins of a ciphertext in a batch, a request or an answer open only when its sender falls. So the slots of one group are exposed together. A reduction makes them all challenges, and stops when an end falls. It makes all other ciphertexts to this key itself and can show their coins. A ciphertext of a key run can be exposed alone, so it is a group of its own. Draws pass through the hedge, so the step to tables on hedges comes first. Each input of $`\mathsf{PRF}`$ names its ciphertext, as Theorem 2 asks. Keys of 64 bytes come in five levels. Three come before the step on KEM secrets: the fresh bytes behind the keys of a place, hedges, and the seeds of draws. They take [rule (Dr)](adaptive-quantum-kem-draws.md#3-majority-moulin-with-the-draws-of-its-specification), with any public input for the order number, and [Theorem D](adaptive-quantum-kem-draws.md#2-draws-through-the-oracle) removes them at the terms $`x_S`$ and $`e_S`$ of Theorem 2″ there, with its count of classical queries. So $`e_S`$ joins $`\mathrm{Col}`$ and $`\sqrt{2}x_S`$ joins $`X`$, since the bound of Theorem 2 is $`A^2 + B`$ with $`B = \mathrm{Kem} + 9DQ2^{-256} \le A^2`$, and $`(\sqrt{A^2 + B} + x_S)^2 \le (A + \sqrt{2}x_S)^2 + B`$. Two levels come after the step: halves, tag keys, seeds and salt keys, then run keys and salts. For $`n_h`$ honest calls and $`Q'`$ classical queries the keys of a level have the mass $`\epsilon = n_h/2^{512}`$, so [the rule Hide](quantum-lift.md#52-hide-and-search) adds $`(Q' + n_h)\epsilon`$ to $`\mathrm{Col}`$ and $`2\sqrt{DQ\epsilon}`$ to $`X`$ for each. The other parts of both are [the static terms of majority Moulin](moulin-majority.md#6-the-byte-level-bound-and-quantum-queries), and the term for failed or repeated ciphertexts runs over all slots. The forgery term of Theorem 11 comes after the first three levels, so for quantum queries it joins $`\mathrm{Col}`$. A ciphertext to a fallen line is exposed from the start, also if the line lists the key of an honest place of another committee.

**Lemma 10.** In the table game, outside forged tags, collisions and equal nonces:
- (a) The run key of an honest $`i`$ toward $`j`$ is hidden until $`i`$ or $`j`$ falls, or $`i`$ reveals coins or discloses and so stops.
- (b) Two honest ends hold equal or independent run keys.
- (c) If an honest $`i`$ that has not stopped accepts a tag from $`j \notin C(\mathsf{t})`$, then $`j`$ made this tag on the transcript hash of $`i`$, and both hold one run key. It stays hidden until one of them falls or both disclose.

*Proof.* (a) The key holds a table entry under $`R_{ij}`$, which $`i`$ made. (b) This entry has the input $`(i, j, \mathsf{rid}, \mathit{ct}_{ji})`$, with the ciphertext that $`i`$ got. If the key at $`j`$ holds the same entry, then $`j`$ derived $`R_{ij}`$, so it got $`\mathit{ct}_{ij}`$, both have one $`\mathsf{rid}`$, and $`i`$ got the ciphertext of $`j`$. Then $`i`$ derived $`R_{ji}`$, since $`\mathsf{rid}`$ fixes invitation and nonces, and the keys are equal. Otherwise the entry occurs only at $`i`$. (c) $`U_{ij}`$ is exposed only by a fall, or by a step with which $`i`$ stops. So honest code made the tag, and only $`j`$ can derive $`U_{ij}`$. The tag covers $`\mathit{ct}_{ji}`$ and $`\mathsf{th}`$, so the case is the first of (b). A replayed invitation gives $`j`$ a second run with another nonce, so only one run of $`j`$ has this $`\mathsf{rid}`$. $`\square`$

The bits of round 1 need no secret. A ciphertext and hashes of an honest sender pass if they arrive whole under the same invitation and nonce. An honest ciphertext in another context gives fresh entries, whose hashes the adversary cannot name. All other ciphertexts are decapsulated.

## 3. Each message, and what explains it

Table 3 of the base proof covers all messages of batches, online phases and key generation that keep their form. Table 3 here holds the others.

**Table 3.** How the part of a place is explained when it falls after the first pass of the run.

| Message or state | Explanation |
|-|-|
| nonces, ciphertexts, hashes of halves, tag keys and seeds, bits of round 1, tags, confirmations | real values; they bind keys and seeds, and not the streams under them |
| coins in a dispute, $`U_{ij}`$ in a complaint | real; they expose keys of a party that stops, and no run key of a party that goes on |
| disclosure in a batch or a resharing | real; if a pass follows, the place has fallen by then |
| disclosure in key generation after the check | the history is drawn in private at that time (section 5) |
| integers and pads of the conversion | integers from a pool, with the bytes of the seed's stream; pads under run keys |
| rows and points of the deal | a dealer's polynomials are the kept values of its seed's stream, and each pad takes the difference |
| hashes of cells | uniform strings; the entry under the salt is set on the cell when the salt is exposed |
| coins of a resharing | lists, each its own pivot |
| $`\mathsf{Comb}`$ of points and of rows | lists, with the blinding values as pivots |
| shares of $`\mathbf{k}`$ less $`m(i)`$ | list, pivot $`m`$ |
| sheet, claims, names | public values |
| cell and salt in an answer | the pad takes the difference |
| whether a repaired cell passes | a function of the extended view (section 7) |
| stored row, with the hash at its end | the row is drawn at the fall (Lemma 14), and the hash is a true call on it |

## 4. Batches and stored attempts

A party tests in round 0 that the invited committee is that of its stored sharing. So its ciphertexts go to the keys of places that hold, or may repair, a row of this sharing. Let $`\mathsf{t}_0`$ be the first honest pass of the commit point. By Lemma 10(c) all of $`\mathcal{H}_0`$ sent *committed* on one transcript hash, and they never disclose. Each had passed the echo *dealt*, which goes from all of $`S`$ to all of $`S`$ in both forms, so each two of them hold one hidden run key. These are the facts that section 3.2 of the base proof draws from stored pairwise keys, and Lemmas 1 to 5 follow word for word. After the commit point only tag keys serve.

A ready batch may wait in memory for an epoch, while parties fall, rows are repaired and the key moves on. Nothing of this reaches the attempts. The parts that Open takes are fixed at $`\mathsf{t}_0`$, the pool of Lemma 4 among them, and a fall is answered on all passed runs at once, waiting batches included. An attempt still meets one message, since the echo of round 1 needs the tag of a signer that never falls. The stored share enters a batch through the lists $`\tilde{\mathbf{s}}`$, $`v`$ and the response, each with a pivot of the batch. Whether the share came from a run or from a repair plays no part, once it is true.

## 5. Key generation and disclosure

Fix an identifier $`\mathsf{rid}`$. Let $`\mathsf{t}_0`$ be the first honest pass of the commit point of the check, and $`\mathsf{t}_1`$ that of the last echo.

**Lemma 11.** (a) A party that disclosed before $`\mathsf{t}_0`$ lies in $`C(\mathsf{t}_0)`$. (b) If $`\mathsf{t}_1`$ exists, each party that ever discloses under $`\mathsf{rid}`$ while honest lies in $`C(\mathsf{t}_1)`$. (c) Each sharing that a party stores in a resharing while honest comes from shares that an honest old party held.

*Proof.* (a) A party outside $`C(\mathsf{t}_0)`$ has sent *committed*, so it had not disclosed before. It refuses disclosure while it waits for the reply, and on the reply it passes, at $`\mathsf{t}_0`$ or later, or it stops. (b) A party outside $`C(\mathsf{t}_1)`$ has sent the last echo. It had not stopped before, and it holds no early secret after. (c) Of $`T`$ valid confirmations at most $`f`$ come from fallen places, and Lemma 10(c) applies to the others. $`\square`$

Let $`C^+(\mathsf{t})`$ join $`C(\mathsf{t})`$ and the parties that have disclosed under $`\mathsf{rid}`$. By (a) the two sets agree at $`\mathsf{t}_0`$. By (b), if the key counts, $`C^+(\mathsf{t}) \subseteq C(\mathsf{t}_1)`$ before $`\mathsf{t}_1`$, and the sets agree from then on. So we stop the game, with no win for this key, once $`\lvert C^+\rvert \gt f`$. This reads only the view, and it loses no win.

Now read $`C^+`$ for $`C`$ in Lemmas 1 to 6, in Lemma Z and in the extended view, which holds the whole history of each party of $`C^+`$ in this run. At a disclosure the simulator draws that history by Lemma 3(b) and the pool, fixes the tables under the party's keys, and shows the seed and the halves. The tables open to the adversary's queries by Table 2, which is no sooner. So the step lies inside the table game, and $`\mathrm{Kem}`$ is paid once for all keys.

Two details differ from majority Moulin. The integers of the conversion are fixed by the reply on the deal, but they lie under a hidden seed, so given the view at $`\mathsf{t}_0`$ they are fresh draws, and the pool hands them out with their bytes. Their pads come from run keys, which are equal and hidden among $`S \setminus C^+`$. The hybrid over keys singles out the $`\iota`$-th identifier that reaches $`\mathsf{t}_0`$, for $`\iota \le Q_{\mathrm{kg}}`$, and runs all others by the real code.

At $`\mathsf{t}_1`$ all of $`S \setminus C(\mathsf{t}_1)`$ have passed Key and Tie on one transcript hash. Their shares are true unless the run is not good or Tie passed a false value, which has chance $`(f+1)2^{-146}`$ by the argument of Lemma 6.

## 6. Resharing by rows

### 6.1 The first pass

Let $`\mathsf{t}_0`$ be the first time at which an honest old party passes the echo of round 6, and put $`J = S \setminus C(\mathsf{t}_0)`$ and $`J' = S' \setminus C'(\mathsf{t}_0)`$. By Lemma 10(c) all roles in $`J`$ and $`J'`$ sent this echo on one transcript hash. So they passed all tests of rounds 2 to 5 on the same lists, Own among them, and by (R4) and the rule of section 3 of the specification, which binds old parties too, they never disclose. Each role in $`J`$ passed the echo of round 3, so it shares one hidden run key with each other role in $`J`$ and $`J'`$. No share of $`\mathbf{k}`$ has been read. Before $`\mathsf{t}_0`$ the simulator runs the real code, and a run that never passes needs nothing else.

The run is *good* if the points of $`J`$ lie on a polynomial $`m`$ of degree $`f`$, and the rows of $`J'`$ are rows of one symmetric $`M`$ with $`M(0, 0) = m(0)`$, in each coordinate of a cell. Then $`m`$ and $`M`$ give the *effective* points and rows of all other places.

**Lemma 12** (row test). A run passes and is not good with chance at most $`\mathsf{n}(N, f)\mathsf{n}(N', f')\varepsilon_1`$. In a good run $`\hat M = \mathsf{Comb}(M)`$.

*Proof.* Index the run by the rank of its $`\mathsf{rid}`$, and fix the fallen places of $`S`$ and $`S'`$ at $`\mathsf{t}_0`$, so $`(J, J')`$. By [Lemma R of the tools](adaptive-tools.md#2-partition-exact-and-ratio-steps-are-free) the event has the same chance against the static adversary that holds all other places from the start. Take the first role in $`J`$ that sends its shares of the coins. It had tags of round 3 from all of $`J`$ and $`J'`$, so their rows, points and shares of the coins stand. The reply that it got lies on the common transcript hash, so the listed hashes stand too. The accepted list of a coin fits and holds the shares of $`J`$, so the coin is the value through any $`f + 1`$ of them. This is a uniform value from the dealers in $`J`$ plus a term that stands. It is independent of the rows, which come from seeds.

Take $`f' + 1`$ rows of $`J'`$ and interpolate them in $`X`$. If all rows of $`J'`$ agree in pairs, the result is symmetric on a grid of $`(f'+1)^2`$ points, hence symmetric, and each other row of $`J'`$ meets it at $`f' + 1`$ points. So a run that is not good has a nonzero cell $`y`$, a fixed linear form in values that stand, and it passes only if $`\mathsf{Comb}(y) = 0`$. This is a nonzero polynomial in the coin, of degree at most 2,944 or 1,280. In a good run each listed row has degree $`f'`$ and agrees with the rows of $`J'`$ at $`\lvert J'\rvert \gt f'`$ points, so it is $`\mathsf{Comb}`$ of the effective row. $`\square`$

### 6.2 Moves

Extend the view further. For each $`u \in C'(\mathsf{t})`$, in $`S'`$ or not, it holds the row $`M^{(i)}(u, Y)`$ of each honest dealer, the row $`M(u, Y)`$, and the salts for $`u`$ of all other places. The *coins* now also hold the streams of hidden seeds, the entries of the hash of cells under hidden salts, and the hidden pads of answers. A *move* is a pair $`(\partial M, \partial m)`$ of a symmetric polynomial of degree $`f'`$ in each variable that vanishes on the rows of $`C'(\mathsf{t})`$, and a polynomial of degree $`f`$ that vanishes on $`C(\mathsf{t}) \cap S`$, with $`\partial m(0) = \partial M(0, 0)`$. Moves form a linear space.

**Lemma 13** (moves). Let the run be good. Choose a move for each output of the deal such that $`\mathsf{Comb}(\partial M) = 0`$, $`\mathsf{Comb}(\partial m) = 0`$ and, if the offset has been listed, $`\partial m`$ without its blinding values equals the move of the old sharing. Choose $`\lvert S\rvert - f`$ honest dealers $`\mathcal{D}^\circ`$, and any moves for the other honest dealers. Then an injective map of the coins keeps the view and makes these moves.

*Proof.* The Vandermonde matrix on $`\mathcal{D}^\circ`$ fixes the moves of these dealers, which lie in the space. The kept values of a seed's stream are the coefficients of $`(M^{(i)}, m^{(i)})`$, so a move overwrites them. A row or point for an honest receiver lies under a hidden pad, which is added in its field and takes the difference, so a change on the way stays the same shift. Those for fallen places stay, and so do all lists.

Take places $`j \in J'`$ and $`u`$, both outside $`C'(\mathsf{t})`$. Under the salt of $`j`$ for $`u`$, honest code has read one entry, at the cell $`M(j, u)`$. Party $`j`$ read it to list the hash. Party $`u`$ reads under this salt only if it came in an answer of $`j`$, and $`j`$ reads under it only a cell from an answer of $`u`$. By (R1) such an answer has a valid tag under a hidden secret, so it is the true answer, with the cell of a true row (Lemma 16). Swap the entries at the old and the new cell. The listed hash stays. The pad of each answer between two places outside $`C'(\mathsf{t})`$, in $`S'`$ or not, takes the difference of the cells. Pads and entries move by amounts that the polynomials fix, so the map is injective. $`\square`$

Let $`\mathsf{V}`$ have degree $`\lvert C(\mathsf{t})\rvert`$, vanish on $`C(\mathsf{t})`$ and be 1 at 0, and let $`\mathsf{V}'`$ be the same for $`C'(\mathsf{t})`$.

**Lemma 14** (secrets, lists and falls).
- (a) Given the view at $`\mathsf{t}_0`$, the secret $`M(0, 0)`$ without its blinding values is uniform and independent of $`\mathbf{k}`$. So the offset is uniform.
- (b) Lemma 3(a) holds for the list of the offset, with the effective shares on $`C(\mathsf{t}) \cap S`$.
- (c) Lemma 3(b) holds for a place $`u`$ with $`\lvert C_K(\mathsf{t})\rvert \lt f`$, in all its roles and runs at once. Its history holds, for each passed resharing to its committee, the effective row and the rows of all honest dealers, whether $`u`$ took part, repaired or holds nothing.

*Proof.* (a) Take any cell $`x`$ whose blinding values make $`\mathsf{Comb}(x) = 0`$, and the move $`(x\mathsf{V}'(X)\mathsf{V}'(Y), x\mathsf{V}(X))`$. (b) Move $`m`$ by a polynomial that vanishes at 0 and on $`C(\mathsf{t}) \cap S`$, its blinding value so that $`\mathsf{Comb}(m)`$ stays, and $`M`$ by zero.

(c) Take two histories $`h, h'`$ of $`u`$. *New role.* The two rows agree on $`C'(\mathsf{t})`$, so they differ by $`\mathsf{V}'(u)\mathsf{V}'(Y)\chi(Y)`$ with $`\deg\chi \le f' - \lvert C'(\mathsf{t})\rvert`$, and this bound is at least 1. Put

```math
g(X, Y) = \chi(X) + \chi(Y) - \chi(u) + \bigl(\chi(u) - 2\chi(0)\bigr)\frac{(X - u)(Y - u)}{u^2} .
```

Then $`g`$ is symmetric, $`g(u, Y) = \chi(Y)`$ and $`g(0, 0) = 0`$. So $`(\mathsf{V}'(X)\mathsf{V}'(Y)g, 0)`$ is a move that takes the row of $`h`$ to that of $`h'`$ and keeps the secret. It is linear in $`\chi`$, and both rows have the same $`\mathsf{Comb}`$, so $`\hat M`$ stays. Move the rows of the dealers outside $`\mathcal{D}^\circ`$ in the same way. The forced moves match $`h'`$ at $`u`$, because the outputs do.

*Old role.* Move the polynomials of $`u`$ as a dealer from $`h`$ to $`h'`$, which is a move, since both agree with the extended view. Move $`m`$ and the points of other dealers by multiples of $`B`$, as in Lemma 3(b), with $`\partial M = 0`$ on the outputs. At least $`\lvert S\rvert - f`$ honest dealers remain beside $`u`$. If $`u`$ has both roles in one run, add the two moves on the outputs and on each other dealer.

*Later lists.* The new sharing moves by $`\partial M(X, 0)`$, which vanishes at 0 and on $`C'(\mathsf{t})`$ and is no multiple of $`B`$. A list that reads it changes by a polynomial that vanishes at 0, on the corrupt set, and at $`u`$ if $`u`$ holds its pivot, since both histories give the share of $`u`$. Move the pivot further by the opposite polynomial, which changes no share of $`u`$. The order is that of Lemma 3, after all rows, and $`m`$ is the pivot of the offset. No list feeds back into a row, since all these moves are 0 at 0. Lemmas 1 and 13 carry the moves to the coins. $`\square`$

To sample the row, draw its coordinates but the blinding values uniformly through the cells at $`C'(\mathsf{t})`$, and solve the blinding values from $`\hat M(u, Y)`$. The share is the offset plus the row at 0, and the solve of the base proof goes on from there. A validator on two committees falls as two places in turn. Rank counts on small shapes confirm (a) and (c).<sup>[computed](../code/calc/security/adaptive-ahead-rows.py)</sup> For the count in the step *New role*, a further row is free in $`f' + 1 - \lvert C'\rvert`$ dimensions for $`f' = 1`$ to 4, and fixed at $`\lvert C'\rvert = f'`$.<sup>[computed](../code/calc/security/adaptive-moulin-majority-lemmas.py)</sup>

## 7. Storing and repair

**Lemma 15** (false cells). Take the sheets of good runs. That an honest party passes a cell other than the effective $`M(j, u)`$ of its sheet has chance at most $`\mathrm{Leaf} + Q_{\mathrm{rs}}\mathsf{n}(N, f)\mathsf{n}(N', f')N'(N'-1)\varepsilon_1`$.

*Proof.* We work in the table game, before any entry is fixed late. There the hash of cells is one random function, whose inputs may hold a symbol for a salt. In each run, at each of the first $`f + 1`$ honest old parties that send shares of the coins, and just before that send, *name* a preimage for each hash in the reply that the party holds. These are at most $`\ell_h`$ hashes. For classical queries name the input that gave this value so far. A passing cell and salt differ from the named ones only after a collision, or after a later call that meets a listed value, which is the first form of $`\mathrm{Leaf}`$. For quantum queries use the extractor of [Don, Fehr, Majenz and Schaffner, 2022](https://arxiv.org/abs/2103.03085) (Corollary 4.8 and Remark 4.6, for plain hashes of 640 bits). It disturbs the run and misses by at most the second form. This step is made once, with no union over sets.

Now fix $`(J, J')`$ as in Lemma 12. The first role in $`J`$ that sends is among those $`f + 1`$ parties, and it holds the hashes of the sheet. So each named cell $`x`$ stands before the coin, and so does $`M`$. If $`x \ne M(j, u)`$, it passes only if $`\mathsf{Comb}(x - M(j, u)) = 0`$, since $`\hat M = \mathsf{Comb}(M)`$. This has chance at most $`\varepsilon_1`$ for each of the $`N'(N'-1)`$ hashes. $`\square`$

The argument does not ask who listed a hash. It covers a cheater's own cell, a copy of an honest party's hash, and a party that was honest in round 3 and falls later.

**Lemma 16** (each honest store is true). Outside the events of Lemmas 5, 12 and 15 and a false pass of Tie, each share that a party keeps or stores while honest is true. Honest parties that store in one run store one sheet.

*Proof.* By induction on time. Section 5 treats shares in memory. Let new party $`j`$ store in a run at time $`\mathsf{t}`$. One confirmation comes from an old party $`i \notin C(\mathsf{t})`$, on the transcript hash of $`j`$ at round 6. So $`i`$ passed round 6, the run is good, and $`j \in J'`$ holds a row of $`M`$. All honest old parties hold true shares under the name in the task, and their points fit. So $`i`$ accepted a list with $`f + 1`$ honest entries, and the offset is $`\mathbf{k} - M(0, 0)`$. It also tested $`\rho`$ and $`\mathbf{t}`$ against its share. All parts of the sheet follow from the common replies and the offset.

Let $`u`$ store by repair. Of $`f + 1`$ claims under the keys of its committee one comes from a place outside $`C(\mathsf{t})`$, since the tag lies under a hidden secret. This place stored under the name, so the sheet is that of a good run with the true offset. Each passing cell is $`M(j, u) = M(u, j)`$, and $`f + 1`$ of them give the row. $`\square`$

Without the term for Tie, shares modulo $`q`$ still fit, and their secret is $`\mathbf{s}_1`$ plus a shift that the simulator knows. This only spoils signatures.

**What a repair shows.** A holder encrypts a cell to the key that the committee lists for $`u`$. If $`u`$ has fallen, cell and salt lie in the extended view. If not, the answer is a uniform string, whoever sent the request, and its pad is set when an end falls. It remains to decide whether an honest $`u`$ passes a cell filed under $`j`$.
- If $`j`$ has not fallen, a valid tag shows the true answer. The cell passes exactly if $`j \in S'`$ or $`u \in S'`$, since such a party was honest at $`\mathsf{t}_0`$ and listed true hashes.
- If $`j`$ has fallen, both salts are exposed and their entries are set, so the simulator runs the test. A ciphertext that $`j`$ copies from another answer opens under a fresh pad, since the pad reads the request and the key that was asked, and by (R1) no honest place pads a cell on that key for this committee.

## 8. Proof of Theorem 7

Section 2 gives the step to ideal keys. Remove the events of Lemmas 5, 12 and 15 in the table game. Their sum is the first three terms, since $`1 + N'(N'-1) \le N'^2`$. The simulator sees each event when it happens and stops: the first two at a first pass, where it holds the real coins, and the third since it knows the cells at fallen places. Fix $`\iota`$, and stop as in section 5. The simulator runs each run by the real code up to its first pass. Then it forgets the hidden coins, draws lists by Lemmas 3(a) and 14(b), answers falls by Lemmas 14(c) and 4, and treats padded sums by Lemma Z. It needs the secrets of lists and of closed sums. The only new one is the offset, which is uniform by Lemma 14(a). All others are those of section 3.4 of the base proof, where stored shares fit by Lemma 16. A sharing of another key, and each table under it, is run by the real code. So the view has its real distribution, up to $`F_{\mathrm{smp}}`$, in a game with $`\mathcal{F}_{\mathrm{sign}}`$, and (P3) bounds the win. Lemma 16 gives the second claim. $`\square`$

## 9. Identification

We go through the findings of section 3 of the specification. The coordinator is honest and links deliver whole, under the keys that Tables B and C of section 10 name, so an honest party holds the coordinator's invitation, list and transcript hash. A hash of 192 bytes fixes its secret of 64, outside an event of $`\mathrm{Col}`$.

- *Malformed key, false form, a value that misses its hash.* An honest party gives none of these.
- *Dispute in a batch.* If neither end has fallen, the test fails only on a failed decapsulation of honest coins.
- *Dispute in a key run.* The coins of an honest sender give its ciphertext and both hashes. An honest receiver $`j`$ is identified only if some coins give the ciphertext and hashes that it got, and its decapsulation differs. This event is local to the key of $`j`$. The correctness game of [Hofheinz, Hövelmanns and Kiltz, 2017](https://eprint.iacr.org/2017/604) (Figures 2 and 22) hands the adversary the secret key from the start, so a later fall adds nothing, and a union over keys gives $`n_{\mathrm{ek}}\varepsilon_{\mathrm{cor}}`$.
- *Replay.* An honest $`i`$ takes no set with a party that it disputed. So the half that it derived from $`j`$ has the hash that $`j`$ sent, and equals the half that $`j`$ discloses, or $`j`$ is identified first. The coordinator then forms the run keys of $`i`$. Messages of $`i`$ follow from these, its seeds or salts and the replies, up to the opening of $`\mathbf{t}`$ in a key generation. So $`i`$ replays true.
- *Complaint of $`i`$ on $`j`$.* If $`j`$ was honest when it tagged, it holds the tag key with the hash that $`i`$ sent. So its tag is true under each key that meets this hash, and an honest $`i`$ does not complain. If $`i`$ is honest, its key meets the hash and the tag is false.
- *Decoder.* After the last commit point the shares of all parties that are honest now fit, by Lemmas 5, 12 and 16. By (R2) and induction the identified places lie in $`C_K(\mathsf{t})`$, and each pair that is set aside meets it outside these places. So a polynomial that meets the threshold meets $`f + 1`$ honest shares.

The findings are therefore sound for the set of places that ever fall, and the count of failed batches follows as in [section 1 on the rules of majority Moulin](moulin-majority-rules.md#1-late-parties-the-claims). $`\square`$

**When to forget a finding.** A finding on a place stays true, since $`C_K`$ only grows. This also holds for a machine that is cleaned and goes on under the same keys, because its place still counts as fallen. So nothing needs a reset inside a committee. A finding says nothing of the place that the same validator takes later under fresh keys. If it is carried over by name, it lowers the threshold by one with no corrupt place behind it. At 5 of 7 two cheaters then add $`x(i - h_1)(i - h_2)`$ to their shares, for two honest signers $`h_1, h_2`$ and any $`x \ne 0`$. The false polynomial meets four of five shares, which is now the threshold, and the third honest signer is identified.<sup>[computed](../code/calc/security/adaptive-ahead-claims.py)</sup> A coordinator may still leave such a validator out. It then counts as late.

## 10. Claims and erasure on a chain

**Inputs.** Tables A to D are [tables of inputs](../specs/definitions.md#descriptions-inputs-and-parameter-sets) for the steps in sections 7 and 8 of the specification. The word *there* denotes the specification, and *as the base* refers to its sections 1 to 6 and 10, or to the text that the row names, as changed by section 10 there in the forms that it gives. A place's record also holds its view. Because this form has no rules like [S0 and S1](../specs/moulin-majority.md#11-resharing), its claims hold for stores whose parts never fail or tear. A place builds each description from its setting and the lines in a last block. It compares lists in full, keys included. A list *counts* if it qualifies as a committee under section 1 there and its names are distinct. Its lines are sorted by name before an index, a filler or a comparison is read. It counts as next committee only if, at the block that names it so, it has not voted or is still voting in its first interval. A list that is a committee *has voted* from the first last block naming it as voters onward, and $`K^+`$ lies *above* $`K`$ when both have voted and this block for $`K^+`$ is the higher one. Under (R3), this means that $`K^+`$ voted after $`K`$ cast its last vote. The *target* is the newest next committee that counts. While $`\mathit{tr}`$ is unset, the target is the first committee, once the view holds the last block before the launch epoch. A refusal by these tables neither closes nor changes anything except the name of a channel and the order on a link. Because their tests read only public values, a refused try reveals nothing. Within a step of the base, a refusal behaves as it does there. If Table D admits it, an invitation arriving again on a new channel starts a new run on a fresh nonce, which Lemma 10 bears. A name and a word are sent again in identical bytes, while blocks, headers and keys for clients are taken, under their tests, as often as they come. Bold words go beyond the specification.

**Table A.** The setting, keys, views, operators and clients.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| take the setting | all fields | trusted | from the operator, once; the bounds of section 7 there hold, **the batch size is a multiple of 4 from 4 to 32, and an epoch is longer than a key run and than $`2D`$ blocks and a phase together;** **for keys of a list in the genesis block the digest comes later, once, and is stored with these keys before the place sees a block** |
| draw keys | name | trusted | from the operator; four keys on fresh bytes, stored with setting and name before the public ones leave |
| list keys, at the owner | both public keys; setting, epoch, name | trusted | from the machine that drew them, and each draw is listed once; from the operator; when the chain first names a list, it forms each line from a listing of this name for the epoch in which this list is to vote first, **which no earlier list that counts has used,** or writes a filler; **a listing with no digest serves in the genesis block only;** a line with other keys counts as fallen (section 1.1) |
| see a block | its bytes, from the node | trusted | final, by (V) |
| | its bytes and votes, from a peer | tested | the chain's rule of finality: a quorum of distinct voters, by votes of the kind that finalizes, on the chain, named by its genesis digest, height and the digest that it forms, under the vote keys that its view names for this epoch, also for a list that does not count |
| | an older block | tested | it hashes to the parent digest in a block of the view |
| | height | formed | from the bytes under the digest; an older block has the height of its child less one |
| | digest, epoch, due or not, last block or not | formed | from bytes, height and setting; the block at height 0 has the digest in the setting; lists are read in last blocks only, from the bytes under the digest |
| | its place in the view | formed | the view holds each last block below it, since neither votes nor a list of validators show that voters left and returned, or drew new keys |
| take a list | none | formed | the first list that counts in its view and has a line with its name and both public keys; **these keys have no list yet;** the setting, digest included, is the one that it stored with them |
| name a key | $`\mathit{tr}`$ | free | at a line of the first committee, as its place forms it; once, noted before it leaves; the name holds its kind, setting, committee, line and $`\mathit{tr}`$ |
| enter on names | names | tested | **at any operator;** by (V) from the operator whose name stands in the line that they state; of the kind *name*, on its setting and the first committee; $`T`$ distinct lines with keys, for the $`T`$ of this committee, on one $`\mathit{tr}`$ |
| enter on words | words | tested | **at any operator;** from such operators too; of the kind *entered*, on its setting and one committee that has voted in the view of its place; $`f + 1`$ distinct lines with keys, for the $`f`$ of this committee, on one $`\mathit{tr}`$ |
| enter, in both ways | none | formed | $`\mathit{tr}`$ is unset; its place shows a sharing with this $`\mathit{tr}`$ as established on a committee that has voted; the operator notes $`\mathit{tr}`$, and the place then stores it and erases the shares in memory in one act |
| carry over | $`\mathit{tr}`$ | trusted | from a place of its own on the same setting that has not fallen, by (V); $`\mathit{tr}`$ is unset; operator and place act as at an entry |
| give a word | asker | free | for a line of its own, with the fields of a name; it holds the value entered there, and none goes out before |
| hand a key to a client | $`\mathsf{pk}`$ | tested | $`H(\mathsf{pk}, 64)`$ is the $`\mathit{tr}`$ that it has entered at a place that has not fallen, by (V), on the setting that it means for this client; this setting goes with the key |
| an operator starts | its notes | trusted | the name and the entered value of each line; it hands the entered value of a line again to the place of this line if its $`\mathit{tr}`$ is unset, and never a name |
| a client | setting, $`\mathsf{pk}`$ | trusted | from its operator, both in one message |
| | header, signature | tested | it forms height, digest and $`M'`$ as a place does, and the stock verifier accepts |

**Table B.** A place. All steps but the last two ask for a list.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| open a channel | the other end | tested | **the link key of a line in the committee that a job ranks; the link delivers each opening once, and none after a newer one, ordered as requests are; it draws fresh bytes for the name, keeps one such name for each kind of job, committee and line of the other end, and side, and lets it serve one invitation of this end, admitted or refused, within $`D`$ blocks** |
| each step of a run or of an online phase on its batch, invitation, task and opening among them | sender | tested | the channel on which the invitation came, bound to this run, to its number **and to the committee and line of both ends,** under **the link key of the coordinator's line in the committee that the job ranks; its name holds fresh bytes of this process,** so a recorded invitation does not pass; replies and the online phases of a batch go on this channel only; Theorem 8 reads this row |
| invitation | side; own committee | picked; formed | the side of the number of the channel, on which its list stands |
| | kind | picked | a key generation only on the target and while $`\mathit{tr}`$ is unset; a batch only once it is set |
| | new committee of a resharing | formed | the target, at both sides |
| | old committee, at a new party | picked | the first committee while $`\mathit{tr}`$ is unset, and later a list that counts and has voted |
| | sharing, in a batch | picked | a row on its disk whose sheet gives its $`\mathit{tr}`$ |
| | sharing, at an old party | picked | a row on its disk, or the shares in memory from a key generation of this coordinator, which serve only resharings of this coordinator toward the first committee, for as long as Table D keeps them |
| | job, rank, attempts, ticket, signature | tested | Table D |
| | all other fields | as the base | section 2 there |
| task | $`\rho`$, $`\mathbf{t}`$ | tested | at an old party they are those of the named share, whether or not $`\mathit{tr}`$ is set; at both sides they give its $`\mathit{tr}`$, once this is set; the rest as the base |
| | all other fields | as the base | section 2 there, step 5 |
| other steps of runs and online phases | all fields | as the base | a refusal or a restart sends nothing; a row is written whole |
| approve | height | picked | its view holds this block, and the height is due |
| | $`M'`$ | formed | the pure form, on the context string of the setting, height and digest; for the sharing of this batch |
| ask | none | formed | a line with keys, in the newest next committee that counts, the voters or an older committee that is not superseded, each a list that counts; at the times of Table D, on coins of its own; **it carries a number that rises with each request of this line, also over a start, for which its clock serves;** it names the committee of this line, the cells and sheets of wanted names, and the sheet of a sharing that it has picked as coordinator |
| answer | asker | tested | the link key of its line, in a list that a last block of the view names; **the link of this line delivers each request once, and none after a newer one; this is counted under the committee and line of the asker, so the same bytes from another line close nothing;** the KEM key of this line is the key to which it answers; each place keeps the rates of Table D for itself, under the committee and line of the asker |
| | committee, names, ciphertext, and the nonce of section 10 there | as the base | section 6 there, steps 1 and 2, and (R1) |
| | cells | formed | only if the key to which it answers stands at another line $`u`$ of its own list; the point is this $`u`$, and the ciphertext or kept secret is that of this place |
| | claims | formed | one for each row on its disk, with $`\mathit{tr}`$ from the sheet; none for shares or rows in memory |
| take an answer | sender | tested | the link key of the line that it asked, on the link of this request, **which binds the committee and line of both ends, so an answer to another asker is other bytes;** other bytes are dropped and leave the request open; Theorem 10 reads this row |
| | tag, claims, sheets, ciphertext, cells | as the base | filed under the committee and line that it asked, and kept in memory, cells until the row is stored; **cells and sheets count only under names that the request holds, and the claims of a line are those in its answer to the latest of the requests that got an answer, so a late answer to an older request changes no claim;** **one cell for each line and name,** where a cell that has passed stays and else the newest takes the place of the older; **they serve this place only** |
| established | none | formed | claims of $`T`$ distinct lines, with the $`T`$ of this committee, **on one committee, name and $`\mathit{tr}`$;** a row on its disk counts for its line |
| want | none | formed | claims of $`f + 1`$ distinct lines in the same way, on its own committee |
| store a repair | sheet | tested | it hashes to a wanted name |
| | cells | as the base | section 6 there |
| erase | none | formed | (R5): a sharing with its $`\mathit{tr}`$ is established on a committee above its own; the note comes first, then keys and kept secrets go, then rows and marks of tickets, and the note goes last; the step ends all runs, batches and requests, and no write follows |
| leave | a word of its operator | free | it stops once it has erased; a place that is stopped sooner is not sound |
| start | its store | trusted | one process and no other writer; setting, keys with their name, the list or that they have none, $`\mathit{tr}`$, rows with sheets, marks of tickets and the note; a note ends the erasure before any other step |
| | view | formed | from its store, or anew by Table A; runs, batches, shares in memory, kept secrets, claims, cells and rates are gone |

**Table C.** An honest coordinator. Theorem 8 reads the rows on channels and findings.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| each step | committees, $`T`$, $`f`$, message; job, rank, ticket | formed | from the record of its place, as in Table B; Table D |
| pick a sharing | name | picked | established at its place, with its $`\mathit{tr}`$ once this is set, or from its own key generation |
| | sheet | tested | it hashes to the name; none for its own key generation, whose log gives $`\rho`$ and $`\mathbf{t}`$ |
| screen a committee | none | formed | before it invites: a malformed key that is not the filler of its line is a finding, and a filler is left out (section 3 there) |
| open a channel | the other end | tested | **the link key of the line that the number names, in the committee of its side;** one channel for each run and number, named by fresh bytes, committee and line of both ends |
| take a message | all fields | as the base | Algorithm 9 of majority Moulin, and section 3 there for disputes and complaints; a refusal is no message; a complaint is judged on the run of its batch; in round 10 of a resharing a false confirmation is no finding, and silence, false forms and complaints are findings only if fewer than $`T`$ confirmations come in form |
| file a finding | none | formed | from the screen and its own runs only; under committee and index, where the number $`128 + j`$ is index $`j`$ of the new committee |
| decode a list | identified places; pairs | formed | those filed under the committee whose shares are listed; those of this batch |
| leave a place out | the place | free | it counts as late, and lowers no threshold |
| start | none | formed | findings and queues are gone |

**Table D.** Turns, at a place and then at an honest coordinator. The *ranked* committee is the own one for a batch and the target for a key run, and $`N`$ and $`T`$ are its sizes unless a row says otherwise. $`\mathsf{top}`$ is the greatest height in the view, the *cut* view ends $`D/2`$ blocks below it, and $`D/2`$ is rounded down. Marks live in memory, **but for those of tickets, which are written before the message that they guard.**

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| each step | time; $`\mathsf{top}`$ | trusted; formed | its own clock, which does not run back, also over a start; its view; a copy in a message is dropped |
| take a signature | height, digest | free | from any sender, in their fixed widths; **one that comes with an invitation or an answer travels beside it and is taken first,** as a step of its own |
| | $`\mathsf{pk}`$ | tested | $`H(\mathsf{pk}, 64)`$ is its $`\mathit{tr}`$; none counts while $`\mathit{tr}`$ is unset |
| | signature | tested | the stock verifier, on the $`M'`$ that it forms from the setting, this height and this digest; it is held if this height is above the held one |
| form the jobs | signing job | formed | open if the own committee has voted; $`h_0`$ is the first due height above the held signature (the first due height if none is held), or the last due height up to $`\mathsf{top} - (N - T + 1)D`$ if that is higher; $`\mathsf{ep}`$ is the epoch of $`h_0`$ |
| | key job | formed | open while no sharing is established on the target, with its $`\mathit{tr}`$ once this is set; the base is the height of the newest last block **if this block names the target as next committee,** the one before names another list and the voters have an established sharing with its $`\mathit{tr}`$, and else 0; $`\mathsf{ep}`$ is the launch epoch while $`\mathit{tr}`$ is unset, and then the epoch that ends with the newest last block whose voters differ from those of the one before, or 0 |
| invitation | job | formed | from the kind; it is open |
| | rank | formed | $`a = (l - 1 - \mathsf{ep}) \bmod N`$ for the line $`l`$ of the sender (Table B); $`a \le N - T`$; $`\mathsf{top}`$ has reached the base plus $`aD`$, or $`h_0 - D`$ at rank 0 of signing |
| | attempts | picked | a multiple of 4, from 4 up to the batch size at rank 0, and 4 at other ranks |
| | bar | formed | its clock has passed the bar that it keeps **under the kind of job and the committee and line of the sender, with no height, epoch, sharing or old committee** |
| | the second side | tested | **only where the place stands on both sides: the $`\mathsf{inv}`$ of its live run but for the side, from the same sender, for the side that is missing, once;** it skips the bar, sets none and ends nothing |
| | name in the ticket | formed | the name in the line of the sender |
| | height in the ticket | picked | the newest last block in its view, or the one before |
| | ticket, at an old party | picked | not spent under this ticket and both committees |
| | ticket, at a new party | picked | the test at the echo of round 6 would pass now |
| admit | none | formed | one act, after all tests: it sets the bar ($`\pi/4`$ per attempt, or $`\pi`$, from now) and **ends the older run or batch of this job and sender; shares in memory count as the run that made them, and stay only if $`\mathsf{inv}`$ names them,** on either side |
| echo of round 6, at a new party | none | formed | the ticket is bound to this old committee, or to none **while fewer than 512 are bound; the act that sends the echo binds it,** under ticket and target |
| reply to round 9 | none | formed | the ticket is not spent under both committees; the act that sends the confirmations spends it |
| drop | none | formed | a batch goes one epoch length of blocks after it became ready, **a run that has not ended as long after its admission, and shares in memory as long after the bar of their key generation has passed; once a run names them, they go when it has ended on both sides or is dropped, unless the invitation that ends it names them too** |
| ask | none | formed | at its start, each $`(N - T + 1)D`$ blocks **at the sizes of its own committee,** and each $`D`$ blocks while the key job is open, a name is wanted or $`\mathsf{top}`$ **has reached** $`h_0 + D`$ |
| answer | none | formed | $`D/2`$ blocks since its last answer to this asker, or no answer goes; **none goes while it holds more than 1,024 rows on its committee;** a cell or sheet goes only $`fD`$ blocks after it last went to this asker, at the own $`f`$, and claims go without it; the act that answers sets these marks; **the held signature goes beside the answer,** with $`\mathsf{pk}`$, height and digest |
| hand out a signature | asker | free | **the held one, with height and digest, to anyone, as often as asked** |
| start | marks of tickets | trusted | its store, as in Table B; bars and rates are gone; the held signature is gone, or passes its tests again |
| coordinator: each step | job, rank | formed | as at its place, for its own line; both are open in its view **and in the cut view** |
| invite | kind | formed | while $`\mathit{tr}`$ is unset a key generation, then one resharing on its shares; later a resharing, or a batch if it holds none that serves |
| | time | formed | for a key run, it does not rest; **its clock has passed the bar of its last invitation for this job, with an allowance for delay and drift, and after a start the longest bar** |
| | attempts, signature | formed | the batch size if its rank is 0 **in both views,** else 4, and 4 after a failure until a batch signs; the held signature |
| | old committee | formed | the highest that has voted and has an established sharing with its $`\mathit{tr}`$; while $`\mathit{tr}`$ is unset the first committee, on the shares of its own key generation |
| | sharing | picked | on each committee the first with its $`\mathit{tr}`$ that it met by Table C, also when others follow |
| | ticket | picked | its own name, and the newest height that it has not spent **and that passes in both views;** **a ticket under which it has sent a task serves one old committee,** so a new pick takes the other ticket or waits for the next last block |
| | invited places | as the base | section 3 there, on a queue for each kind of job, committee, side and sharing, **with no height; while $`\mathit{tr}`$ is unset the queues name no sharing, and key generations share the queue of the old side** |
| answer round 9 | none | formed | all of $`S`$ have passed; this act spends the ticket and starts a rest of $`(N - T + 3)D`$ blocks, at the sizes of the larger committee, at whose end the queues of the job are cleared, of places silent in round 10 too |
| begin a phase | batch | picked | that of its last invitation, **while a phase can end before a place drops it:** up to $`D`$ blocks and the length of a phase before an epoch length has passed in its view |
| | height | formed | the newest due height in its view, and none below $`h_0`$; **signers get $`D/2`$ blocks to see this block** before they count as silent |
| end a phase | signature | as the base | it verifies; the coordinator holds it and sends it to all lines that its place asks |
| start | none | formed | its batch, key generation, picks, rest and mark of a failure are gone; **its notes on tickets are marks of tickets, and stay** |

*Free fields.* An operator may name any key, since an entry also needs $`T`$ claims. A word is public. A word to leave moves nothing. Ranks, tickets and signatures in invitations only admit or refuse runs, which the game of Theorems 7 and 8 gives to the adversary. A line of another list gets public answers, and at most a cell under the key of a place of the holder's committee that it copies. A view that comes back lower after a start still misses no last block, so it orders committees as all other views do. A place that is left out is late.

*What reads Table D.* Of the claims on keys, only the three rounds of Theorem 10 read it, in the rows on requests and answers and in the rows on tickets, which keep a place under the count of rows above which it gives no answer. A run that a place ends or drops sends nothing more, as after a restart. A height and digest count only under a valid signature, so by Theorem 9 they name a final due block, and one above the view closes ranks until the view has grown. Three counts read the table.

- *Runs.* An honest place admits from each coordinator at most one key run per period $`\pi`$, and in the mean four attempts. A restart frees one more run for each rank: in a play under all rules a second batch inside the bar is admitted after a restart, and refused without one.<sup>[measured](../code/calc/variants/moulin_turns_inputs.py)</sup> [The count of resharings](moulin-majority-sketches.md#limits-on-a-chain) takes this rate.<sup>sketch</sup>
- *Rows.* A stored sharing needs confirmations from $`T - f`$ honest old places, each of which spends the ticket, and echoes from $`T' - f'`$ honest new places, each of which binds it. Since $`2T - N \gt f`$ on both sides, a committee gains at most one sharing per ticket, and fewer than 1,024 in all, which is that count.<sup>proof</sup> Twenty random walks among seven with two old committees agree: 40 sharings, at most one for each ticket.<sup>[measured](../code/calc/variants/moulin_turns_inputs.py)</sup> Without the cap on tickets, a network that keeps the key job open for 30 last blocks lets 33 cheating ranks among 100 bring two or more honest places over this count. If cheaters then claim a true sharing until the old committee has erased, while no honest coordinator has picked it, nothing is established again, and the key neither signs nor moves. In a play among seven, with 8 rows for 1,024, the key neither signed nor moved in seven epochs; the count gives 30 last blocks, or 31 if the ranks open late.<sup>[measured](../code/calc/variants/moulin_turns_inputs.py)</sup> One honest place over the count is not enough: in the play among four it still counts $`T`$ claims with its own row and signs in its turns. With the cap they use up the tickets in 14 last blocks by count, or 15, and honest ranks whose runs fail after round 5 bind tickets too. The key then stays on the old committee until another list comes, and a launch needs a new setting.<sup>sketch</sup> A play under all rules with 4 tickets for 512 bears this out: the key stays until a third list is named, by a fallen rank or by honest runs, and a launch gives no signature.<sup>[measured](../code/calc/variants/moulin_turns_inputs.py)</sup>
- *Failed batches.* An honest place that refuses counts as late in the count of Theorem 8. The coordinator's rows on time avoid refusals at the opening of its turn, by places whose views lag by at most $`D/2`$. They do not avoid them once a place holds a higher signature, a higher view or more claims, or once its view grows by $`D`$ blocks between an opening and its invitation. Cheaters that show each signature to some places only bring this about at each due height, and the count then bounds nothing.<sup>[measured on a toy](../code/calc/variants/moulin_turns_failed_runs.py)</sup> In a play under all rules among four, one cheater brought about more than three failed batches, and no more when it showed no signature.<sup>[measured](../code/calc/variants/moulin_turns_inputs.py)</sup> By the rows *ask* and *answer*, answers pass the signature on within $`(N - T + 1)D`$ blocks.<sup>sketch</sup>

**Lemma 17** (claims). Under (B) and (R1), and outside forged tags and the events of Lemma 16, a claim that an honest party accepts at time $`\mathsf{t}`$ from a place outside $`C_K(\mathsf{t})`$ is true: that place has stored a true row under this name, for a key with this $`\mathit{tr}`$. So if a sharing is established at an honest party, all but the claimers that ever fall had stored it.

*Proof.* The tag lies under the secret of the asker's ciphertext to the key of this place, which is hidden, and it covers request and answer. Lemma 16 makes the row true. $`\square`$

**Proof of Theorem 9.** By Tables A and B each committee that a place takes, admits or asks counts in its view, so (V) gives (B). Take the entries of $`\mathit{tr}`$ in the order of time. Two sets of $`T`$ lines of the first committee share $`2T - N \gt f`$ of them, so one that never falls, whose operator names one key for it. Hence all entries on names give one $`\mathit{tr}`$. An entry on words holds the word of an honest operator, and a carry-over comes from a place on the same setting that has not fallen, so each repeats an earlier entry. The first entry is thus on names, and its operator saw $`T`$ claims on one name and this $`\mathit{tr}`$ at its own honest signer, so by Lemma 17 the key counts. A signed message has a signer set of $`T \gt f`$ places, of which one began the phase while honest, and so held the block as final at a due height. $`\square`$

**Proof of Theorem 10.** By (R3) the votes of a committee that count form one interval of epochs, and these intervals order the committees that have voted. By (R5) an honest place of $`K`$ erases only if its view shows a vote of $`K`$ and a trigger for a committee $`K^+`$ that voted after the last vote of $`K`$. So $`K^+ \ne K`$, and both votes count, since the view has no gap. Hence $`K^+`$ lies above $`K`$.

Before the first entry honest places store rows on the first committee only, so this entry saw its $`T`$ claims there. Let $`K`$ be the greatest committee with a trigger so far. No sound place of $`K`$ has erased. At least $`T - g`$ claimers are sound, so by Lemma 17 they stored true rows, and they still hold them with the sheet. Now let messages flow. Sound places ask $`K`$, since it has voted and is superseded at none of them, and growing views pace requests and answers. Counted by name, the rate of a sound place could be spent under the link key of another place of its validator, or by its own request to another place of the holder's validator. In a play, both moves kept a sound place from its row for 16 rounds, and under all rules it had its row.<sup>[measured](../code/calc/variants/moulin_chain_inputs.py)</sup> An answer counts only on the link of the asked line, so nobody else closes a request. A late answer to an older request changes no claim, and a sound holder claims its row in each answer to a request of these rounds. A request from before these rounds can arrive in the first round only, and its answer holds the claims too. If either end has restarted since it was sent, this round can be lost, and the three rounds follow it. In the first round each hears $`f + 1`$ claims and wants the sharing. In the second it gets the sheet, and each sound $`u \in S'`$ passes the cells of the holders under its own hashes. At least $`T - g \ge f + 1`$ places of $`S'`$ are sound, so in the third round each other sound place passes their cells under their hashes. $`\square`$

The holders that a trigger shows may lie outside $`S'`$, and then a party outside $`S'`$ cannot repair from them. This is why a place keeps its salt key, and why the third round is needed, as at 5 of 7.<sup>[computed](../code/calc/security/adaptive-ahead-claims.py)</sup> The stronger statement that holds for key files, that each place which was not read has *stored* its share ([base proof](adaptive-moulin-majority.md#7-key-files-are-whole), section 7), is false here, since a resharing ends beside late parties. A place that is only read counts in $`g`$ at any time before it is erased, because the reader can answer requests in its name.

**Claims need keys and an order, and no expiry.** A claim from a sound place stays true until that place erases, and then a higher trigger exists. A stale claim can only cause erasures below its own committee. Many short corruptions of places of one committee all count in its bound. The bound must hold for old committees too, until their keys are erased, since a new party accepts any committee that has voted as the old side. A search over all schedules at four parties keeps the key under the rules, and finds these runs without them.<sup>[computed](../code/calc/security/adaptive-ahead-claims.py)</sup>

- *Without (R1).* Validator $`a`$ is read before it draws its keys for $`K_2`$, and $`e`$, who is new in $`K_2`$, cheats. Each committee is within its bound. Only $`b`$ stores in $`K_2`$. It hears claims from $`e`$ and, under the old key, from $`a`$, and erases its share of $`K_1`$. Then $`K_1`$ has two sound places and $`K_2`$ one row.
- *Without (R3).* The chain names $`K_1`$, $`K_2`$ and $`K_1`$ again, and $`a`$ is read. Party $`c`$ hears three claims on $`K_2`$ and erases $`K_1`$. Party $`b`$ still holds the claims on $`K_1`$, and erases $`K_2`$ when $`K_1`$ votes again. Each committee keeps two sound places. Dropping claims at an erasure does not help.
- *Without (R5).* Let a leaver erase on any committee that votes after the last block that named the leaver. A last block names the voters of the next epoch, so the leaver's own committee is such a one. Take $`K_1 = abcd`$ and $`K_2 = abef`$, and delay the resharing. Once $`K_2`$ is named as voters, $`c`$ and $`d`$ hear three true claims on $`K_1`$ and erase. Two rows are left, and nobody has cheated.

**Mobile adversary (sketch).** We expect the compiler of [the rule on old shares](adaptive-mobile.md#5-secrecy) (Theorem 1) to extend Theorems 7 to 10 to a mobile adversary, with exposed places taking the role of fallen ones, because the messages reveal when a place erases. A machine may share a request among the places that are live at the moment it makes the request. A single read captures all of these places together. A committee is queried only once it has been named, hence only after the keys of its places were drawn. If each named next committee votes next, this also holds for the keys of all lower committees. An operator outlives its erased place and keeps giving $`\mathit{tr}`$ to newcomers, so Theorem 9 additionally requires premise (E4) of that file for operators.<sup>sketch</sup>

## 11. Signed key runs and kept encapsulations

**Signed key runs.** After the step to tables on hedges, and before the step on KEM secrets, remove two events. In the first, a signature verifies under the link key of a place that has not fallen, on a string that this place did not sign. In the second, two honest parties form one leaf from different values, which $`\mathrm{Col}`$ counts. For the first, a reduction for one place runs all else itself and stops at the fall, so the cost is the term of Theorem 11. Now let an honest $`i`$ reveal the coins of $`\mathit{ct}_{ij}`$ while $`j`$ has not fallen. Then $`j`$ signed the string that $`i`$ rebuilt from its own invitation, nonce and leaf. Its signatures on roots hold the nonce and the number of one role, and this string holds the nonce of $`i`$ and the number of $`j`$, so it is a dispute. So $`j`$ tested the ciphertext and the hashes that $`i`$ made, in the same context, and its decapsulation failed on honest coins, which $`\mathrm{Col}`$ counts. Outside these events each $`\mathit{ss}_{ij}`$ is exposed only by a fall, and all slots of a pair join one group. A party goes on after it has revealed coins, but these served one ciphertext, toward a fallen place. So Lemma 10 holds, and the later sections read nothing else of rounds 0 and 1. In section 9, the signature, tree and leaves of an honest sender pass, an honest receiver signs the string that the coordinator holds, and the verdict on coins is as before.

**Kept encapsulations.** One secret now serves many runs and requests, under inputs that must not repeat on different data.
- Halves and tag keys read the sender's fresh nonce, so they are new entries in each run, and a disclosure or complaint exposes only these. The ciphertext no longer marks the run, but the proof of Lemma 10(b) takes invitation and nonces from $`\mathsf{rid}`$.
- A request holds a fresh nonce, and the tag covers it. So an old answer does not pass, and Lemma 17 holds.
- The pad of a cell reads the request, the holder's key and the name, under a secret that is kept for one place. These fix cell and salt, since a row is never replaced. A replayed request repeats the whole padded string, and a move changes its one entry once.
- Secrets are kept by place. So a fallen line that lists an honest key gets ciphertexts of its own, which are exposed from the start, and only these open on its disputes.

*Failed batches.* Other runs and batches that used a ciphertext go on after its coins open. Outside a forgery, a collision of leaves and a failed decapsulation an honest $`i`$ opens coins only toward a place $`j`$ that has fallen, so the adversary holds the secret already, and tags from $`i`$ rest on the other ciphertext. So these runs lose nothing, and the count of failed batches in Theorem 8 keeps its form. A rule that ended them would let one cheater's false disputes in a key run silence all honest signers of a live batch.

A ciphertext is drawn anew at a restart, or after the machine has erased the receiver's committee, or after its coins have opened toward a fallen place, where it is no challenge. This gives $`r_\gamma`$. $`\square`$

## 12. What is checked, and what is open

No Lean theorem covers the additions to the base proof. [One script](../code/calc/security/adaptive-ahead-rows.py) checks the linear part (Lemma 14). [A second](../code/calc/security/adaptive-ahead-claims.py) checks the claim and erasure rules at four parties with two committees and one resharing, the rounds of repair, and the decoder beside a stale finding at 5 of 7.

Two toy models run the rules of section 10 with rules dropped, and Tables 4 and 5 record the outcomes. A row shows what its dropped rule lets through; the rows give no evidence of security or of progress.

The Table 4 toy contains places, operators, clients and a coordinator, which receive messages and perform the tests of Tables A to C. In it, key generation, resharing, signing, $`\mathsf{Comb}`$, hashes, the KEM and signatures are idealized. The same holds for channels between operators, consensus, clocks, byte encodings, the late digest, the sorting of lines and malformed keys. Table D, except for the answer rates, is omitted, as is section 10 of the specification. Shares and rows are modeled as linear forms, and the rank of the view determines whether a key is exposed. With every rule in place, seven honest runs among four and seven had 22 of 22 signatures accepted. In 100 random walks among four (170 resharings, 95 erasures, 296 falls) the key was never lost and every stored row was correct; the walks use a single key and test neither entries nor secrecy. The toy runs 102 moves against Tables A to C in roughly two minutes. All 103 plays for the rows of Table 4 failed with every rule in place and succeeded when their row's rule was dropped. For 17 further rules, a play fails even when that rule alone is dropped; six of these are halves of the bracketed pairs.<sup>[measured](../code/calc/variants/moulin_chain_inputs.py)</sup>

The Table 5 toy contains places and coordinators, which receive messages and perform the tests of Table D. Key generation, the rounds within a run, signing, cells, hashes and signatures are idealized in it. A run is instantaneous, every block is final and clocks agree. A place does not answer above eight rows and binds four tickets (for 1,024 and 512), and fallen places retain the tests of the base. With every rule in place, eight runs of six epochs among four and seven brought the key to the last list. Old places erased and 81 signatures were produced; 12 runs failed, all in runs with fallen places. The toy runs 69 moves against Table D in roughly two minutes. All 71 plays for the rows of Table 5 failed with every rule in place and worked once their row's rule was dropped. Four of the bracketed rules were also dropped individually and produced nothing. Eight moves printed by the toy work with every rule in place, within the limits below and those in [the page](../ideas/chain/moulin-majority-ahead.md). Each stop lasted until the end of its play, and every row records that duration.<sup>[measured](../code/calc/variants/moulin_turns_inputs.py)</sup>

**Table 4.** Moves of the network, of lying coordinators and of fallen places, within the bound of (V) on each list, at most one in a list of four or two of seven, unless the row drops this bound. The moves also use the lists that the chain names (lists that return or are replaced, copies and fillers), names that operators are led to give, second chains and, in five plays, restarts of honest places; the restarts serve the digest at height 0, the gap in a view, claims from the disk and the two plays on the note. The last column says what followed with a rule of the row dropped. Rules in brackets are dropped together, six pairs in all; every other rule is dropped alone. The key is *lost* when no sharing has $`f + 1`$ true rows at places that have not fallen and keep their keys, and a forgery includes a false header that a client accepts.

| Table | Rule dropped | What followed |
|-|-|-|
| A | a quorum of votes; distinct voters; vote keys from the view; the digest that it forms; the digest at height 0 (after a restart that rebuilds the view); last blocks by height (with a final block inside an epoch that holds lists); a copy counts among the fallen lines (a bound of the game) | the key showed, in each of 7 plays, one for each rule<sup>[measured](../code/calc/variants/moulin_chain_inputs.py)</sup> |
| A | votes that finalize; the parent digest; the height from the bytes; a key is established at an entry on names; $`\mathit{tr}`$ comes from a place that has not fallen; it comes from one on the same setting; $`\mathsf{pk}`$ gives $`\mathit{tr}`$; the setting of the client; a client forms the digest | a forgery, in each of 9 plays, one for each rule; for the last three rules the forgery is a false header that a client accepts, and where the client does not form the digest the signature is a true one<sup>[measured](../code/calc/variants/moulin_chain_inputs.py)</sup> |
| A | the bound of (V) on lists of the genesis block | with all four voters of epoch 0 fallen, a forgery in one play and the key lost in the other<sup>[measured](../code/calc/variants/moulin_chain_inputs.py)</sup> |
| A | no gap in a view (with a list that returns and a restart that rebuilds the view); first votes only; a list is a committee (three lines, all fallen) | the key was lost in each of 3 plays: fewer than $`f + 1`$ true rows were left at sound places that keep their keys<sup>[measured](../code/calc/variants/moulin_chain_inputs.py)</sup> |
| A | [one list for its keys, the first list] (on a chain that carries keys over, outside (V)); [one list for its keys, the setting] (a second chain) | places erased the keys that they share with another list and kept their rows on disk, which no run could use, so the key neither signed nor moved, in 2 plays<sup>[measured](../code/calc/variants/moulin_chain_inputs.py)</sup> |
| A | a list from the view; the setting of the keys | the key could not move: in 2 plays no resharing to the next committee ended, on any three or four of its lines, and the old committee kept the key<sup>[measured](../code/calc/variants/moulin_chain_inputs.py)</sup> |
| A | the name is sought with the keys; the first list (at a place that first looks when two lists show its keys) | a place that was listed by the rules got no row after six or seven rounds, in 2 plays, where under all rules it repaired<sup>[measured](../code/calc/variants/moulin_chain_inputs.py)</sup> |
| A | one list for its keys (a further place on the same keys takes the same line) | a sound place got no row after six rounds, in 1 play, where under all rules it repaired<sup>[measured](../code/calc/variants/moulin_chain_inputs.py)</sup> |
| A | the launch; one name; names of the first committee; $`T`$ of them; the $`T`$ of this committee; distinct lines; the operator of the line; lines with keys; the kind of a word; the entered value; $`f + 1`$ words; words of one committee; the $`f`$ of that committee; a committee from the view; the committee in a name or word | two keys were entered, in each of 18 plays for these 15 rules<sup>[measured](../code/calc/variants/moulin_chain_inputs.py)</sup> |
| B | [the own list, key generation on the target]; the target; cells go to a line of the own list | a key showed, in 4 of 4 plays; in the first it is the key of the false key generation, which no operator enters<sup>[measured](../code/calc/variants/moulin_chain_inputs.py)</sup> |
| B | the old committee from the view | the key was lost in one play, and a forgery passed in the other, where honest operators name the adversary's key, which Table A leaves free<sup>[measured](../code/calc/variants/moulin_chain_inputs.py)</sup> |
| B | final; due; $`M'`$ is formed; claims on one $`\mathit{tr}`$ | a forgery, in 5 of 5 plays; without the test on due heights the signed message is a final block at a height that is not due<sup>[measured](../code/calc/variants/moulin_chain_inputs.py)</sup> |
| B | a batch under $`\mathit{tr}`$; a sheet hashes to its name | a second key signed; a share off by one was stored<sup>[measured](../code/calc/variants/moulin_chain_inputs.py)</sup> |
| B | [$`\mathit{tr}`$ in the task, $`\mathit{tr}`$ at erasure]; an old party tests the key of its share; claims from the disk (with restarts before a write); claims count for the asked line; they serve the place that asked; $`T`$ claims, not $`f + 1`$; the $`T`$ of that committee; one name; [claims of distinct lines, the replacement of older claims]; its own committee has voted; a leaver erases as others do; it stays until then | the key was lost, in 13 of 13 plays<sup>[measured](../code/calc/variants/moulin_chain_inputs.py)</sup> |
| B | the other committee has voted | the key could not move, since by section 8 of the specification the places of the replaced list keep their shares; where they stop, the key was lost<sup>[measured](../code/calc/variants/moulin_chain_inputs.py)</sup> |
| B | it asks older committees; the link proves the asker; [no request after a newer one, a request that comes once]; once is counted by asker; rates by place at the asker's end; rates by place at the holder's; the link proves the holder; an answer names its asker; cells are kept; one cell for each line | a sound place got no row to the end of the play, in each of 10 plays (16 rounds; 24 for kept cells, 6 for one cell for each line); under all rules it had its row<sup>[measured](../code/calc/variants/moulin_chain_inputs.py)</sup> |
| B | a request comes once; no request after a newer one; claims follow the latest request | a sound place had no row after three rounds; with the first rule dropped it had its row in round 4, with the second in round 7 on six rounds of held requests, and with the third in round 8 on six rounds of held answers, against round 2 under all rules<sup>[measured](../code/calc/variants/moulin_chain_inputs.py)</sup> |
| B | the note; it goes last (with a crash between the erasure of keys and of rows); no write after an erasure | a row outlived its committee in 3 of 3 plays<sup>[measured](../code/calc/variants/moulin_chain_inputs.py)</sup> |
| B, C | the link key of the coordinator's line (an invitation, a reply, an old party); a channel names its coordinator; a refusal sends nothing; the link key of the numbered line; a channel for each run; one for each number; no finding from outside; findings by place; a number is read on its side; a place that is left out lowers no threshold | an honest place was named in 13 of 13 plays at 5 of 7; in these plays the coordinator runs one round, names of channels hold no fresh bytes of the place, and complaints on tags that were handed out are not judged<sup>[measured](../code/calc/variants/moulin_chain_inputs.py)</sup> |

**Table 5.** Moves of the network and of fallen places, at most one in each list of four, two of seven or three of ten. In each play the network drops or delays only the messages that the play names, and delivers all others at once, and in several plays nobody cheats. Each row says what follows with one of its rules dropped (rules in brackets together).

| Rule dropped | What follows |
|-|-|
| at a place: its own clock; the highest signature is held; the rank is formed, and is in range; at least 4 attempts; the bar (on a sharing, a height and an old committee); it counts attempts; it names nothing else; a second side has the same invitation; it comes once (at one place that has stored, while its old side has not confirmed or was never invited); [once, and the missing side]; [once, and a live run] | a run over the pace or outside the ranks, in each of 15 plays; the missing side and the live run, each dropped alone, give nothing<sup>[measured](../code/calc/variants/moulin_turns_inputs.py)</sup> |
| from Table B: fresh bytes in a channel; their lapse | a recorded invitation was admitted after a restart; a held one was admitted $`2D`$ blocks late, 4 at $`D = 2`$; both had an open rank in the view of the place, which held no bar (a start clears bars), and both were refused under the rule<sup>[measured](../code/calc/variants/moulin_turns_inputs.py)</sup> |
| $`\mathsf{pk}`$ gives $`\mathit{tr}`$; the verifier; $`M'`$ is formed; $`h_0`$ follows the view (the network drops the requests of one place); a second side passes; named shares stay; shares outlast the bar (at a pace that lasts an epoch); each opening once (Table B) | signing stopped, or never began: no further signature to the end of six epochs, in each of 8 plays, where under all rules signing goes on; in the plays on the second side and on shares nobody cheats<sup>[measured](../code/calc/variants/moulin_turns_inputs.py)</sup> |
| from Table B: no opening after a newer one, on openings that the network held back for three epochs | no signature came in blocks 24 to 47, after the hold ended at block 24, in 1 play, where under the rule signatures came; this is a delay, since each held opening serves once<sup>[measured](../code/calc/variants/moulin_turns_inputs.py)</sup> |
| base 0 for a list that was named before, and while the voters lack the key (each with $`(N - T)D`$ above the epoch length, the first on a chain that names one next committee while the voters stay); the bar names its coordinator; the name in a ticket; its height (at the toy's cap of four tickets); the cap on tickets; binding at the echo and no sooner (an outage of three epochs, at the toy's cap of four tickets) | the key had not moved after four to six epochs, in each of 7 plays, and under all rules it moved<sup>[measured](../code/calc/variants/moulin_turns_inputs.py)</sup> |
| $`\mathsf{top}`$ from the view; the key job is open; the rank has opened; one old committee for a ticket; requests each $`D`$ blocks while the key job is open | a further sharing was stored while all requests were timely (a second sharing, in four plays); for one old committee, more sharings than tickets (more than two on two tickets, in the fifth play); with one round of requests dropped, a fallen rank has a further sharing stored under all rules too<sup>[measured](../code/calc/variants/moulin_turns_inputs.py)</sup> |
| [both tests on spent tickets]; marks of tickets on disk, beside restarts | rows passed the count for answers: more than the count of 8 rows at one place, in 2 plays, where no honest rank gets through; with one of the two tests alone, no more than three rows on three tickets<sup>[measured](../code/calc/variants/moulin_turns_inputs.py)</sup> |
| the batch size; 4 at other ranks; one run for each coordinator; other shares go; the drop of runs | more runs, attempts or shares in memory than the rows allow, in each of 5 plays; the rows allow the batch size plus four attempts for each further rank, within the ranks of one epoch<sup>[measured](../code/calc/variants/moulin_turns_inputs.py)</sup> |
| the two rates of answers | more than the 4 answers, and more than the 2 cells or sheets, that the rates allow in eight blocks at $`D = 4`$, in 3 plays<sup>[measured](../code/calc/variants/moulin_turns_inputs.py)</sup> |
| from Table B: no request after a newer one; its number rises over a start; an answer names its asker | a place had no row after three, four and 16 rounds, in 3 plays, where under the rules it had its row by then; the first two are delays, for as many rounds as the network held back and until the number passes its old value<sup>[measured](../code/calc/variants/moulin_turns_inputs.py)</sup> |
| signatures beside answers; the signature comes first | a place lacked a signature after $`2D`$ blocks; an honest run failed; each in 1 of 2 plays, where the network delivers what comes beside an answer or an invitation<sup>[measured](../code/calc/variants/moulin_turns_inputs.py)</sup> |
| at the coordinator: the pace; queues with no sharing at launch; the allowance for delay | signing stopped, with no signature in six epochs; it never began, with none in five epochs after a launch; no signature came in five epochs; one play for each rule, where the allowance and the delay are one clock step each, and a longer delay does the same under all rules<sup>[measured](../code/calc/variants/moulin_turns_inputs.py)</sup> |
| the highest old committee; cleared queues | the key did not move, in five epochs in one play and in three in the other; the first play takes the lowest committee in place of the highest, and in the second a fallen old place sends false confirmations in form, since silence in round 10 is queued<sup>[measured](../code/calc/variants/moulin_turns_inputs.py)</sup> |
| a new pick takes another ticket; round 9 spends the ticket; notes on tickets on disk, beside a restart | the key had not moved by the end of the epoch, in each of 3 plays<sup>[measured](../code/calc/variants/moulin_turns_inputs.py)</sup> |
| the first sharing; queues with no height | beside $`j`$ cheating or late places, more than $`j + 1`$ batches failed at one coordinator, over all heights and sharings, at $`j = 2`$ and at $`j = 1`$, in 2 plays, and no more than $`j + 1`$ under the rules; the first play takes the newest sharing in place of the first<sup>[measured](../code/calc/variants/moulin_turns_inputs.py)</sup> |
| the cut view (a key run and a batch); the size in both views; the wait after a start; a batch retires; time for signers | an honest run failed, in each of 6 plays on five moves; views lag by one block at $`D = 2`$, and a phase has no length<sup>[measured](../code/calc/variants/moulin_turns_inputs.py)</sup> |
| the rest; it sends each signature (nobody cheats, and the network drops all requests and delivers signatures) | a further sharing, while all requests are timely; a height was signed twice; in 2 plays. Under all rules a network that drops signatures too, or a fallen rank that keeps its signature, has a height signed twice<sup>[measured](../code/calc/variants/moulin_turns_inputs.py)</sup> |

**Limits.**

- *Quantum queries.* The term $`\mathrm{Kem}`$ under the factor $`c_D^2`$ dominates. Outside the variant with signed key runs and kept encapsulations, cheating coordinators can inflate the slot count. Inside it they choose which committees meet, and each start queries every committee that has voted (in the toy a place queried one committee, and after a restart all four that had voted<sup>[measured](../code/calc/variants/moulin_chain_inputs.py)</sup>). On this count the ciphertexts made rise from $`2^{28}`$ to $`2^{38.3}`$, that is, 100 squared times the pairs of $`2^{13}`$ committees. They rise to $`2^{39.3}`$ if the network delays erasure.
- *Blame* still uses the heuristic reading of ML-KEM's failure rate.
- *Finality, links and operators* are premises, for old committees as well. Vote keys of old committees that are read later can feed a lagging party a false chain, breaking (V). In one play the adversary recovered the key from three vote keys of an erased four-member committee, two holders that had restarted with no view, and one fallen holder. With a single vote key it did not.<sup>[measured](../code/calc/variants/moulin_chain_inputs.py)</sup>
- *Progress* is not claimed, beyond the rounds of repair in Theorem 10. Even with every rule in place, one silent signer and a delay beyond the allowance leave five epochs without a signature.<sup>[measured](../code/calc/variants/moulin_turns_inputs.py)</sup> Theorem 10 does not account for disk space, the rate of answers or stray sharings. A place stops answering once it holds more than 1,024 rows on a committee, a count bounded only by the rows of Table D on tickets. No row places a bound on the requests that remain open.

**Attribution.** Premises (P1)–(P3), the limits of the game and the credits for the simulator are taken from the base proof (section 10), and the sources for the protocol's components are given in [the page](../ideas/chain/moulin-majority-ahead.md). [Bingo](https://eprint.iacr.org/2022/1759) gives a proof that a bivariate sharing with row repair is adaptively secure, using KZG commitments and against algebraic adversaries (Theorem 1).
