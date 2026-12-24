# Gyre with a coordinator: adaptive corruption against quantum queries

The proof below shows that majority Gyre with a coordinator stays secure when the adversary corrupts parties adaptively, at any point in the run, and queries the engine's hash $`H_E`$ in superposition. No dealer takes part in key generation, and the protocol is the one in [the specification](../specs/gyre.md), with nothing altered. The bound reduces to three things:

- the online game of the main proof, in which masks accompany a stock signer and FIPS 204's $`H`$ and ExpandA are fixed functions;
- the unforgeability of ML-DSA-87, under which the parties' identity keys sign records, hellos and approvals;
- ML-KEM-1024, on which the links are built.

The theorem extends Theorem 1 of [the adaptive proof](adaptive-gyre.md#2-gyre-with-a-coordinator) to quantum queries. It reuses that proof's game, rules E1 through E6 and Table 1. It takes [the static quantum proof](gyre-links.md#3-quantum-queries) and sections 1 through 4 of [the quantum lift](quantum-lift.md) as given. For the hash terms at the sizes in Table 3, the adaptive bound is at most 2.1 bits weaker than the static one.<sup>[computed](../code/calc/terms/product_form.py)</sup> At 17 of 25 and 67 of 100 the ML-KEM term is the largest beside the online game. It appears under a root with the factor $`c_D^2`$ and gets larger with each resharing. Of the circuit depths $`2^{40}`$ and $`2^{64}`$, it sets the level only at the second, and there after many resharings (section 5).

The classical proof inspects the adversary's hash calls at three points. It stops once a hidden key is queried. It extracts a cheating dealer's points from the preimages of the digests in its header. It also stops at collisions and late preimages. With queries in superposition there is no list of calls to read. The static quantum proof manages without that list, but it knows the corrupt set from the outset. It replaces the KEM secrets of honest pairs once, and the only dealers it reads are those corrupt from the beginning.

Two changes remove the need for that knowledge.

- Each 32-byte key is drawn in advance for its address. This way the set of hidden inputs only ever shrinks as parties are corrupted. A point that the adversary may already have queried never joins it, and a quantum adversary would find such a point.
- Any $`f + 1`$ members that continued while honest judge a batch. They pin down their own dealings through their seeds and all the others through the digests they computed, which keeps corrupt sets out of the count.

The name of a sharing in a purpose is the one late preimage that still matters, and Lemma 3 bounds it. [Weak tests](adaptive-quantum-kem.md) take care of the ML-KEM secrets opened later.

| | Static, quantum | Adaptive, classical | Adaptive, quantum (this file) |
|-|-|-|-|
| online game (stock signer, masks) | $`N_G`$ | $`N_G`$ | $`N_G`$ |
| ML-DSA-87 | honest keys | all keys | all keys |
| ML-KEM-1024 | honest links | all links | all links, times $`c_D^2 + 1`$ |
| search for a 32-byte key | $`16DQ/2^{256}`$ | $`3q_E/2^{256}`$, [with secrets read beside their ciphertexts](adaptive-gyre.md#2-gyre-with-a-coordinator) | $`67DQ/2^{256}`$ |
| rate of a lucky challenge | $`\varepsilon_1`$ | $`(\binom{T+f}{f+2}\Lambda + n_{cl} + 30)/q^{16}`$ | $`\varepsilon_1`$ |

**Table 1.** Leading factors. In units of $`DQ/2^{256}`$, the searches $`E_K + (x_1 + 4\sqrt{DA_K})^2`$ of section 2 come to $`8 + (2 + 4\sqrt{2})^2 \lt 67`$, and the two terms $`x`$ of [the static theorem](gyre-links.md#3-quantum-queries) to $`(2 + 2)^2 = 16`$. In the quantum columns the terms stand under roots that are squared again, which costs up to one bit on their sum in the first and 1.6 in the last. The constant $`c_D^2 + 1`$ is 7.6 bits at $`D = 2^{40}`$ and 8.9 at $`2^{64}`$.

*Words.* A party *falls* when it is corrupted adaptively; the *host* is the machine or program, with its store and all processes on that store, that runs a party, and in the game of a rule of [the lift](quantum-lift.md) it is the honest code that runs around the adversary.

## 1. Model and counts

The game is that of [section 1 of the adaptive proof](adaptive-gyre.md#1-the-game). Parties fall at any time and show their whole history, and committees may be [named during the run](adaptive-late-committees.md#2-the-game). The adversary $`\mathcal{A}`$ is an algorithm of [the quantum model](quantum-lift.md#1-the-model). It makes $`Q`$ queries to $`H_E`$ in superposition, in $`D`$ layers, and its messages are classical. A party is *whole* until it falls. An identity key that no honest machine drew counts as a party that has fallen from the start. An *honest call* is a call of $`H_E`$ by the code of a whole party, in a batch or outside one, as at the draw of a seed, an approval, a store or an erasure. The checks of a store, which are the digest of a stored share and the host's digest or tag on the rest, are left out, as in the static proof. Keys and their addresses are those of [the table of the static proof](gyre-links.md#1-model-and-counts).

All counts are caps on each branch, fixed before the game.
- $`n`$ counts the honest calls, the classical calls of $`\mathcal{A}`$, and one call for each identity key.
- $`N_{id}`$, $`N_L`$ and $`N_P`$ count identity keys, link seeds and processes of parties that are whole at the draw. $`N_T`$ counts tags that honest processes test, and $`N_G`$ is as in Theorem 1 there.
- $`N`$ is the largest committee. A link key has $`N - 1`$ senders in its own committee and $`N`$ in the committee that reshares to it, so $`n_{ct} = (2N - 1)N_L`$, or $`(N - 1)N_L`$ in a game with no resharing.
- The shapes $`(T, N, f)`$ that honest parties admit lie in a set that is fixed ahead. With $`m = \min(N, T + f)`$, the numbers $`\varepsilon_1`$, $`\ell`$ and $`\nu`$ below are the largest over this set, and $`\Lambda`$ caps the rows of a dealing.

We take five premises. The first two are those of the static proof, and the last two are rules of B.1.
- (P1) A party draws one link seed for each purpose.
- (P2) The old record in a task that an honest caller approves is the true one. [It can be dropped](second-committees.md#6-majority-gyre), with the halts False and Late read for fit records only.
- (P3) No public key of ML-KEM-1024 or ML-DSA-87 comes from more than 128 of the $`2^{256}`$ seeds. Each key holds 32 bytes of a hash of its seed, so for a random function this fails with chance under $`2^{-460}`$.
- (P4) The caller of a party that draws a link seed computes the purpose from its contents, which list the party's identity key, as B.1 and B.10 give them. This counts as an honest call. If callers take the digest on trust, the theorem holds with $`n_{ct} = N_L^2`$.
- (P5) The first half of the master seed is the seed of ML-DSA-87's key generation and, apart from the checks of a store, serves nothing else.

The hash functions inside ML-KEM and ML-DSA-87 are fixed functions, or oracles apart from $`H_E`$ that all solvers get. Put $`\delta = 2^{-174.8}`$, the failure rate of ML-KEM-1024.

## 2. The theorem

Let $`c_D`$ be [the constant of weak tests](adaptive-quantum-kem.md#1-the-setting-and-the-theorem), at most $`0.472\ln D + 1`$ from $`D = 16`$ on. Let $`\mathrm{Kem} \le n_{ct}\mathsf{Adv}^{\text{IND-CCA}}`$ bound the sum of the advantages in each family of reductions of Theorem K1, each against one key and one ciphertext. Put $`\mu' = 1/(2^{256} - n)`$, and let $`8DQ\mu' \lt 1`$. The prices of hidden keys are

```math
\begin{aligned}
A_K &= \frac{2Q\mu'(1 + \mathrm{Kem})}{1 - 8DQ\mu'}, \qquad E_K = \Big(2\sqrt{DA_K} + \sqrt{2n\mu'(1 + \mathrm{Kem} + 4DA_K)}\Big)^2, \\
x_0 &= 2\sqrt{DQ/2^{512}}\big(2\sqrt{N_L} + \sqrt{N_P}\big), \qquad x_1 = 2\sqrt{DQ/2^{256}}, \qquad x_K = c_D\sqrt{\mathrm{Kem}} + 4\sqrt{DA_K}, \\
e_0 &= n_{ct}\delta + \frac{n_{ct}^2}{2^{256}} + \frac{(n + N_L)N_L + N_{id}^2}{2^{249}} + \frac{n(2N_L + N_P) + N_L^2 + 2N_P^2}{2^{512}} .
\end{aligned}
```

The price of luck with digests and challenges is the rule [Hash chain](quantum-lift.md#55-hash-chains) with one part. With $`\varrho = \sqrt{(Q + n)/2^{512}}`$ it is

```math
\mathsf{ch}(\varepsilon, \ell, \nu) = \Big(A_c + \sqrt{n\varepsilon + 2A_c\sqrt{n\varepsilon}}\Big)^2, \qquad A_c = 2\sqrt{DQ}\Big(\sqrt{\varepsilon} + \sqrt{(\ell + 1)\nu + 2} \cdot \varrho\Big) + n\sqrt{\nu + 1} \cdot \varrho .
```

We use it twice. Put $`\varepsilon_1 = \max(\binom{m}{f+2}\Lambda, \binom{m}{f+1}16^6)/q^{16}`$, $`\ell = 2(m - f - 1)(f + 1) + 32`$, $`\nu = 2m^2 + 2`$, and

```math
\mathsf{chain} = \mathsf{ch}(\varepsilon_1, \ell, \nu), \qquad \mathsf{late} = \mathsf{ch}\big(\nu N_L/2^{512}, 32, \nu + N_L\big) .
```

**Theorem 1.** Under E1 to E6 and P1 to P5, for all functions $`H`$ and ExpandA and each such $`\mathcal{A}`$, there are quantum programs $`\mathcal{B}_g`$ and $`\mathcal{F}_a`$, which run $`\mathcal{A}`$ once with its $`Q`$ and $`D`$, such that

```math
\begin{aligned}
\sqrt{\Pr[\text{forge}]} &\le x_0 + \sqrt{\mathrm{Kem} + E_K + e_0 + \big(x_K + x_1 + \sqrt{Z}\big)^2}, \\
Z &= \sum_{g \lt N_G}\Pr[\mathcal{B}_g \text{ wins the online game}] + \sum_{a \lt N_{id}}\mathsf{Adv}^{\mathsf{euf}}_{87}(\mathcal{F}_a) + \mathsf{chain} + \mathsf{late} + \frac{n + N_T}{2^{256}} + \frac{8DQ + 2n}{2^{512}} .
\end{aligned}
```

<sup>[proof](#4-the-proof)</sup> [Theorem 1 of the main proof](gyre.md#2-online-game) bounds each online game for every $`H`$, and for quantum adversaries ([section 5](gyre.md#5-quantum-adversaries-and-unreleased-signatures) there). If keys may take either setting of the circuit, the first sum runs over both. Master seeds are drawn here, and hedged ones add [two small terms](adaptive-mobile.md#5-secrecy).

Corrupt sets are counted in $`\varepsilon_1`$, the rate of the static proof, and in no other term. Nor does any term grow with the number of falls. Batches appear via $`n`$, $`N_P`$, $`N_T`$ and the queries of the online game, and key generations appear via $`N_G`$. Purposes, retries of them included, appear via $`N_L`$. Where hosts draw a master seed for each label as B.1 requires, purposes also appear via $`N_{id}`$. For any $`a \gt 0`$, a term $`(x + \sqrt{Z})^2`$ is bounded above by $`(1 + a)Z + (1 + 1/a)x^2`$. When classical calls dominate, [Theorem 8′](quantum-lift.md#55-hash-chains) can stand in for $`\mathsf{ch}`$.

At 17 of 25 and 67 of 100 the ML-KEM term leads all terms but the online game. For one committee, at $`Q = 2^{128}`$ and $`D = 2^{40}`$ or $`2^{64}`$, it stays 7 to 12 bits under the estimate for [the search over challenges](quantum-lift.md#7-what-does-not-lift) that this game holds for any ML-DSA-65 key.<sup>[estimated](../code/calc/terms/product_form.py)</sup> In the first four rows of Table 4 it binds only at circuit depth $`2^{64}`$, at 17 of 25 with $`2^{15}`$ resharings and at 67 of 100 from $`2^{10}`$, and never beside short masks priced on MLWE-65.<sup>[estimated](../code/calc/security/adaptive-quantum-gyre.py)</sup> Under the root it has the factor $`c_D^2`$, and resharings to new keys make it grow. Its values are in [section 5](#5-what-the-terms-come-to).

**Corollary 1.**<sup>proof</sup> The same bound holds in three more readings.
1. *Band opening.* For keys in the setting of A.9 the game with wide masks takes the place of the online game, as in Corollary 1 of the adaptive proof. [Theorem 4 on band opening](band-opening.md#the-theorem) then ends at the stock ML-DSA-65 signer, with no MLWE term.
2. *Approvals.* With the signed approvals of B.6, a signature on $`m`$ is a forgery in the sense above, or some record of its key has $`T`$ parties that each fall or approved $`m`$ for it while whole. [The argument](adaptive-late-committees.md#8-unaided-moulin-and-gyre) reads only forged signatures and equal digests among honest calls, which are halts of section 4.
3. *Epochs.* [Theorem 1 on old shares](adaptive-mobile.md#5-secrecy) holds for quantum queries, so it carries the bound to a mobile adversary under the rule and premises of that file, with the calls of honest code for read places, receipts and triggers added to $`n`$. Corollary 1 there does so for the rules of the specification, in which a master seed serves one committee and goes with its share, with two small terms more if master seeds are hedged. Where a host keeps its master seeds, a fall counts against a record until the record is [closed](second-committees.md#6-majority-gyre).

## 3. What replaces each classical step

| Classical step | What it reads or counts | Here |
|-|-|-|
| 1, equal draws | nothing | the same, inside $`e_0`$ |
| 1, collisions | all calls | honest calls alone, by Hash chain |
| 1, late preimages | the order of all calls | not needed behind headers and views, where only honest calls are read; Hash chain for the name in a purpose (Lemma 3) |
| 1, seeds | a call at a hidden seed | three uses of [Hide](quantum-lift.md#52-hide-and-search): $`x_0`$ |
| 1, signatures | nothing | the same, moved to the last game |
| 2, link keys | a call at a hidden KEM secret | the one-sided form of Theorem K1 for named inputs: $`x_K`$, $`\mathrm{Kem}`$, $`E_K`$ |
| 2, named keys | a call at a hidden key, with its address given late | keys drawn ahead for each address, then one use of Hide: $`x_1`$ (Lemma 1) |
| 3 (a), tags | tests by honest processes | the same |
| 3 (b) and (c), luck | preimages behind headers and views | witnesses among honest calls, by Hash chain (Lemma 2) |
| 4, quorums | nothing | the same, with members that passed in place of members that fit (Lemma 4) |
| 5, oblivious game | sets entries under hidden keys | the same, by [the shadow lemma](quantum-lift.md#2-the-shadow) |
| 6, online game | nothing | a pointwise reduction |

**Table 2.** The steps of Theorem 1 of the adaptive proof.

## 4. The proof

All games are still: the oracle answers from tables and the present state. So an exact or statistical step on the game's own draws holds as in a classical proof. Honest code reads the game's tables directly, and both games of a step share this code. Root steps join by the inequality $`\sqrt{(a + x)^2 + e} \le \sqrt{a^2 + e} + x`$.

### Halts

A *halt* ends the game and counts as a win until the step that pays for it. Each halt reads the state of the game alone, so all rules and reductions carry it as a part of the event.
- *Coll:* two honest calls under the labels digest, view or key-name have different inputs and one value. The game begins with one such call for the digest of each identity key.
- *Zero:* an honest call under digest returns the zero string, which marks a purpose of key generation.
- *Forge:* an honest process accepts a signature under the key of a whole party on a label and digest that this party did not sign.
- *Early:* an honest process makes a link to a key that a whole party shows only later as its link key.
- *Late:* an honest process is about to give a share to a whole newcomer on a link that is not *known*. A link from the seed of a purpose $`\pi`$ to a link key of a purpose $`\pi'`$ is known if $`\pi = \pi'`$, or if an honest call hashed a record of $`\pi`$ to the digest that $`\pi'`$ names before this link was first computed. The purpose of a key is that of the seed behind it, whichever record lists the key.
- *Tag:* an honest process that has not disclosed accepts a tag from a whole member that did not make it.
- *Split:* $`f + 2`$ members other than its dealer *passed* one header, which means that they ended the test of B.2 with success while whole, on points that lie on no polynomials of degree $`f`$.
- *False:* an honest process locks on a transcript that holds a false value, as Lemma 2 defines it.

Before a halt, and outside equal draws and failures of decapsulation, four facts hold in each game. An entry of a record, or a hello, is valid under the key of a whole party only if that party signed it.
- (F1) All honest processes that join one $`\mathit{sid}`$ hold one task, list, set of hellos and set of objections, and at most one of them joins as $`i`$.
- (F2) A link between two whole parties in a batch or a gift is known. A known link has a *kind*, own if $`\pi = \pi'`$ and old otherwise, and a *point*, at which $`\pi`$ lists the sender's identity key. A key has at most one known link for each kind and point. For the digest that $`\pi'`$ names has one preimage among honest calls, which fixes $`\pi`$, P4 fixes the contents of $`\pi`$, and P1 the seed at each point.
- (F3) A parcel or gift that an honest process accepts under the signature of a whole party is the one that this party made for it.
- (F4) No whole party objects to a whole dealer, by F2 and F3. So spare keys serve only pairs with a fallen end.

### Step 1: seeds of 64 bytes

We hide three layers in turn, each until its owner falls. Draw the $`N_L`$ strings of fresh bytes behind link seeds at the start. Let the oracle answer a link-seed input that holds string number $`e`$ from a private table at $`e`$ and the rest of the input. On distinct strings this only renames inputs. In the second game the oracle shows this table at the strings of fallen owners, and an independent table at the others. The set on which the two oracles differ only shrinks, and in the second game its strings are independent of all that a program sees. So a program names one of its points with chance at most $`N_L/2^{512}`$, and Hide costs $`2\sqrt{DQN_L/2^{512}}`$ beside the root and $`nN_L/2^{512}`$ under it.

An entry under a hidden string is now read by its owner alone, so its value may be drawn at the start and placed at the first read. Do so for the link seeds, and hide them in the same way. Then do so for the batch seeds, one for each process, and hide these. Nonces, spare seeds and hedge seeds are fresh entries under link seeds. Equal strings, link seeds, draws $`v_i`$, nonces or batch seeds end the game, at $`(N_L^2 + 2N_P^2)/2^{512}`$ in all. The three steps give $`x_0`$ and the last term of $`e_0`$.

### Step 2: values drawn ahead

*Keys.* Draw the seeds of all link keys and identity keys at the start. Equal keys end the game. A link key that has not been shown is independent of the view, so each of at most $`n`$ links that honest processes compute meets it with chance $`2^{-249}`$, by P3. This pays Early and gives the third term of $`e_0`$. It must come before step 3, whose adversary holds ciphertexts to all keys.

*Places.* For each link key draw coins for $`2N - 1`$ *places*, one for each kind and point but the holder's own point in its own committee. A link from a seed to its own key serves only a fallen newcomer that lists this key, and needs no place. When a whole sender first computes another known link to the key of a whole party, set the entry of link-coins to the coins of its place. The entry is hidden and has not been read. This first use may lie in another record, where a fallen party lists the key as its own, which is why the game must tell a place at once. All other links of a whole sender read fresh coins and get no place. Without P4, draw one place for each pair of a seed and a key, so that all links are known.

*Addresses.* Draw a uniform function $`\Sigma^\circ`$ on all pairs $`(\mathit{sid}, i)`$. When a process joins $`\mathit{sid}`$ as $`i`$, set its entry of session-seed to $`\Sigma^\circ(\mathit{sid}, i)`$. By F1 each value serves one process. The last two changes are exact.

### Step 3: ML-KEM

Keys and coins are now fresh and independent of the tables under key-mask, spare-mask and give. These are the only labels whose inputs hold a KEM secret, each in one field and beside the ciphertext that it came from. So inputs are named, with $`\nu = r = 1`$ in [Theorem K1](adaptive-quantum-kem.md#1-the-setting-and-the-theorem). Each place is a cell. It is exposed when the holder of its key, or a sender that has used it, falls. No rule shows its coins or its secret earlier, and a disclosure shows only the value of one entry. All keys have the same number of places, as [Lemma 5 on caps](adaptive-late-committees.md#4-keys-caps-and-copies) asks.

A failure at a place, or two places with one ciphertext, has chance $`n_{ct}\delta + n_{ct}^2/2^{256}`$: given one ciphertext and the other key, only one value of the coins gives it with true decapsulation. A reduction answers other ciphertexts to its key by classical calls of its oracle. Secrets of spare keys, of links with no place and of the adversary's ciphertexts stand as strings in counted calls.

The one-sided form of the theorem gives $`x_K`$, $`\mathrm{Kem}`$ and $`E_K`$, and passes to the table game against $`\mathcal{A}^\ast`$. This adversary holds all ciphertexts and secrets of places, has the queries and layers of $`\mathcal{A}`$, and tests each layer against the unexposed ones. The three conditions hold. Seeds left in step 1, the later reductions run the tests, and no later step uses that a string of ML-KEM is secret or fresh. An entry under an unexposed place is now read by honest code alone.

### Step 4: keys of 32 bytes

Let $`T_1`$ be the oracle's table under the labels sign-coins, dealt-key, spare-coins, key-name, points, pad-half, tag-key, tag and pads. The function $`\Sigma^\circ`$ and $`T_1`$ fix one key for each address of each row: $`\sigma`$ at $`(\mathit{sid}, i)`$, then $`k`$ and its tag key at $`(\mathit{sid}, i, l)`$, and the pad key at $`(\mathit{sid}, \lbrace i, l \rbrace)`$, for $`i \ne l`$. The second half of identity seed number $`a`$ has the digest of its key as address. All these keys start hidden, for all strings $`\mathit{sid}`$. A half leaves the hidden set when its party falls. A key of a batch leaves it once an honest process has joined $`\mathit{sid}`$ and a party at one of its points has fallen. Also $`\sigma`$, and each $`k`$ and tag key below it, leave when $`i`$ discloses, and a pad key when both ends have disclosed. Let $`S`$ hold the inputs whose key field is the hidden key of their address. In the game $`\mathcal{G}`$ the oracle answers from an independent table $`T_2`$ on $`S`$, while honest code reads $`T_1`$. By F3 and F4 it reads at a hidden address only under the key of that address.

**Lemma 1.** In $`\mathcal{G}`$ no program in the place of $`\mathcal{A}^\ast`$, with any number of queries, names a point of the present $`S`$ with chance above $`2^{-256}`$.<sup>proof; [computed](../code/calc/security/adaptive-quantum-gyre.py) on a toy</sup>

*Proof.* Fix the view and the point, and so a row and an address whose key $`u`$ is hidden now. It has been hidden from the start, since $`S`$ only shrinks. For two values $`u, u'`$ we give a bijection of the game's coins that changes $`u`$ to $`u'`$ and keeps the view. At this address, under each label of the row and for each rest of the input, move $`T_1(u)`$ to $`T_1(u')`$, $`T_1(u')`$ to $`T_2(u')`$, $`T_2(u')`$ to $`T_2(u)`$ and $`T_2(u)`$ to $`T_1(u)`$. This keeps all answers of the oracle and all values that honest code reads under the key. It remains to change the source of the key, and each other value that reads it.
- A half is a draw, which the identity key does not read (P5). It also stands in inputs of link-seed, whose entries are hidden while its party is whole.
- $`\sigma`$ is a value of $`\Sigma^\circ`$, which only the entry under a hidden batch seed shows.
- $`k`$ is an entry of $`T_1`$ under $`\sigma`$, which is hidden whenever $`k`$ is. Its one other use is the masked key $`c`$. By F2 and F4 the mask is an entry under an unexposed place, at an input with $`\mathit{sid}`$, both ends and $`\kappa`$, which serves this pair alone. Add $`u \oplus u'`$ to it.
- A tag key is an entry under a hidden $`k`$.
- A hidden pad key has an end that has not disclosed, and no end has been corrupted if an honest process has joined $`\mathit{sid}`$. The half of the end that has not disclosed is an entry under a hidden $`k`$. Add $`u \oplus u'`$ to it.

No halt reads a key, so $`u`$ is uniform given the view. $`\square`$

So Hide gives $`x_1`$ and $`n/2^{256}`$. The order matters. A key that joined $`S`$ only when its process joins $`\mathit{sid}`$ would change the oracle at a point that was read before, and a program with many queries would find it: on keys of one bit the seed shows with chance 109/128 from reads before and after the join, and 1/2 from the first read alone<sup>[computed](../code/calc/security/adaptive-quantum-gyre.py)</sup>. This is why [Lemma 4 on late addresses](adaptive-late-committees.md#3-four-lemmas-on-names) fails for quantum queries. Here the hidden batch seed lets the key follow its address.

### Step 5: the halts

*Forge.* In $`\mathcal{G}`$ the coins of a whole party's signatures are fresh entries, and equal inputs give equal signatures. $`\mathcal{F}_a`$ plants its key at number $`a`$, asks its signer once for each new input, and gives up if the party falls. It needs the first half of that seed only at the fall.

*Tag.* The true tag is an entry under a hidden tag key, at a statement that the sender has not tagged, outside Coll. Only tests read it, so all tests together pass with chance $`N_T/2^{256}`$.

*Zero* is the rule Search at $`2^{-512}`$, which costs at most $`(8DQ + 2n)/2^{512}`$.

*Coll, Split and False.* Let the oracle of the rule Hash chain be the tables under digest, view, challenge and key-name (in $`T_1`$). All other tables, draws and keys are data that the player gets at the start. The host of the rule passes a query on by one call, or answers it from $`T_2`$ if it lies in $`S`$. Heads are the values of 64 bytes, and a challenge has a spare head that nothing reads. The one part holds the inputs under challenge, each of which names its own 64 bytes. Take two kinds of witness, for shapes in the fixed set.

1. A challenge $`\gamma`$, the entry for its input, the entries for $`\mathit{sid}`$, task, record and purpose, and the entries for the parcels and values $`\kappa`$ of $`f + 2`$ members other than the dealer. Their points, stream plus item, lie on no polynomials of degree $`f`$, and their sums under $`\gamma`$ lie on one.
2. A challenge at $`V`$, the chain from $`V`$ down to the purpose with the digest of the matrix, a set $`J`$ of $`f + 1`$ dealers of $`P`$, and for each dealer outside $`J`$ the entries for its parcels and values $`\kappa`$ toward $`J`$. The *values of* $`J`$ take the polynomials of a dealer $`i`$ in $`J`$ from the keys under $`\Sigma^\circ(\mathit{sid}, i)`$, and those of another dealer through its points at $`J`$. At a challenge the transcript is *doomed* for $`J`$ if, on these values, a value that was opened since the last challenge is false, or the claim that the last challenge reached is false. The witness is a challenge after which a doomed transcript reaches a true claim.

**Lemma 2.** These witnesses meet the premises of the rule with $`\varepsilon_1`$, $`\ell`$ and $`\nu`$. Call a value in the transcript of a lock *false* if it is false for some set $`J`$ of $`f + 1`$ members whose echoes the lock counted and that were whole at that time. Then Coll, Split and False together have chance at most $`\mathsf{chain}`$ in $`\mathcal{G}`$.<sup>proof; counts of bad challenges [computed](../code/calc/security/adaptive-quantum-gyre.py) on a toy</sup>

*Proof.* Witnesses read entries and the data of the start, and no message. Each entry but the last is named by another one, and the first view names the most heads: $`\mathit{sid}`$, the matrix and $`m^2`$ parcels in each of its two readings, with a key and without. A chain has at most 25 views before the last challenge and 5 further entries, and at most $`m - f - 1`$ dealers lie outside $`J`$. In a table with no equal heads a point of the part has one preimage at most, so one kind, and each digest below it has one preimage at most. So each set of $`f + 2`$ members gives one nonzero polynomial of degree $`\Lambda`$ in $`\gamma`$. Each $`J`$ gives one vector of values. Earlier challenges stand in the transcript as values, and whatever they are, the join leaves under $`16^6`$ challenges, a fold 30 and the last fold 2, as in [step 6 of Theorem 3](gyre.md#8-engine). (A rule that read all values opened so far would fail here, since a table may hold a root of the joined error in place of an earlier challenge: over the field of 101 this makes all 101 challenges of a fold bad, against at most 6<sup>[computed](../code/calc/security/adaptive-quantum-gyre.py)</sup>.)

Members that pass a header compute each entry of the first kind, so Split gives a witness among honest calls. Now let $`l`$ lock, short of the other halts. It holds $`T`$ echoes on $`V`$, of which $`T - f \ge f + 1`$ come from whole members. Take any $`J`$ among them. Each member of $`J`$ computed the chain of $`V`$, passed all headers and found its own header in $`V`$. So all entries of the second kind are honest calls. The ends opened on $`2f + 1`$ tags, of which $`f + 1`$ come from whole members on $`V`$. These hold points of the values of $`J`$: from a dealer in $`J`$ by equal digests, from another dealer outside Split, and from themselves since $`J`$ holds their parcels. So the ends are true for $`J`$ and meet $`F_1F_2 = F_3`$. If a value was false, its stage was doomed, and a doomed stage passes a false claim on unless its challenge ends a witness. A resharing has no claims, so no false value. $`\square`$

The static witness reads the $`f`$ corrupt dealers from entries and all others from their seeds. Under falls this would need a union over the sets of dealers that cheat. A set $`J`$ decides the reading for all dealers, at the price of a longer witness.

*Late.* This is the one place where the order of calls matters, and we put the order into a point of the oracle. Use the rule again, on the tables under digest and view and on a table with points $`(x, \mathcal{X})`$ and $`(x, \bot)`$, for inputs $`x`$ of key-name and lists $`\mathcal{X}`$ of at most $`N_L`$ names. When honest code first reads key-name under a hidden key, at $`x`$, let the value be that of $`(x, \mathcal{X})`$, where $`\mathcal{X}`$ lists the names of sharings in the purposes of all seeds drawn so far. All other inputs $`x`$ read $`(x, \bot)`$. This is exact, since the oracle shows $`T_2`$ at $`x`$ while the key is hidden, and the host of the rule passes a later query at $`x`$ to the point that the state fixes. The part holds the points $`(x, \mathcal{X})`$, each of which names its list. A witness is such a point with its value $`\kappa`$, the entry of a name in $`\mathcal{X}`$, its chain of views, and a parcel that the first view names and whose input holds $`\kappa`$.

**Lemma 3.** Late has chance at most $`\mathsf{late}`$ in $`\mathcal{G}`$, short of the other halts.<sup>proof</sup>

*Proof.* In a table with no equal heads, $`N_L`$ names lead to at most $`\nu N_L`$ parcels, each with one $`\kappa`$. A name lies above at most 23 views. So the premises of the rule hold. Now let $`i`$ be about to give under the name $`X`$, which it stores with the record $`R`$ under its seed. The newcomer's purpose names $`X`$ and the digest of $`R`$, and $`X`$ joined the list when the newcomer drew its seed. The link was first computed after that, outside Early, and no honest call had hashed $`R`$ by then. The task of the batch that made $`X`$ holds $`R`$, so all its honest processes started later. One whole member $`a`$ of that batch computed all views below $`X`$: $`i`$ itself in a key generation, and by P2 a giver in a resharing. Its own header stands in the first view. The list has $`2f + 1`$ members or more, so another member $`b`$ was whole when $`a`$ dealt. Then $`a`$ first read $`\kappa_{ab}`$ under a hidden key, at a point whose list holds $`X`$. It also computed the digest of that parcel, and $`i`$ computed the name. $`\square`$

### Step 6: the rest is exact

**Lemma 4.** Short of a halt, let $`f + 1`$ members have passed all headers of a first view. Then each dealer of this view has one family of *true* polynomials through the points of all members that pass, early or late, and a header that its dealer made while whole has the dealer's own. A lock shows that its transcript is true on them.<sup>proof</sup>

*Proof.* A member that passes a header which its dealer made while whole holds the dealer's parcel and key, outside Coll. For another header, any $`f + 2`$ members that pass lie on one family outside Split, so all do. The values of each $`J`$ are then these, and False is excluded. $`\square`$

Fix all that the oracle shows in $`\mathcal{G}`$. By the shadow lemma $`\mathcal{A}^\ast`$ is a classical program, and entries under hidden keys and unexposed places are independent draws that only honest code reads. Steps 4 to 6 of the classical proof use three facts on hashes: equal digests among honest calls stand for equal data (views, tasks, names, statements and labels of pads), members that go on hold points of one true family, and a lock shows a true transcript. Coll gives the first, and Lemma 4 the others. A newcomer computes neither $`\mathit{sid}`$ nor $`V`$, and relies on F3 and on the $`f + 1`$ whole givers among its signers, which P2 gives. Its decoder reads only the errors of fallen givers, whose gifts read genuine entries. The two conventions of step 5 there give each fallen position its points, member or not, and count each computed answer as sent. Lemma 0 there treats resharing, and is a statement on the game's draws. The counts of quorums read only the rules E1 and E3 to E5, the thresholds of echoes, votes and robust openings, that a party echoes once and that at most $`f`$ fall. Two points differ from that proof.
- *Points that arrive late.* There the call for $`\gamma`$ fixes a fallen dealer's points at all members. Here they come one member at a time. But a release follows $`T`$ echoes, so the challenger reads the true polynomials from $`f + 1`$ whole members that passed. A later test of such a header reads messages, exposed entries and, behind a copied ciphertext, a fresh entry under a place. All these are genuine, so the test is the same in the real and the oblivious game, and its success off the family is Split.
- *Entries that are set at a fall.* Table 1 there sets streams, pads and the masks on gifts under keys that were hidden until then. These are finitely many: the streams of the party's dealings, gifts and parcels, and the pads under labels on which an honest part was sent. No query has read them, so the change is exact, and from then on the oracle shows them as overrides. A gift or parcel for a fallen party counts as opened when it is sent, also under a copied link key, and its entries stay genuine. Digests, values $`\kappa`$, challenges, tags and signatures stay genuine. The inputs of honest calls under digest, view and key-name are functions of messages and keys, so Coll, Zero, Forge, Early, Late and Tag are the same events in both games. A header that was made while whole cannot split before Coll. After the release each lock of the batch is on the one view with $`T`$ echoes, which is true, so False cannot come first.

So the view reads the values at 0 only through the box, and $`\mathcal{B}_g`$ plays the online game for the key generation number $`g`$. It leaves $`H`$ alone. $`\square`$

## 5. What the terms come to

**Table 3.** Base-2 logarithms, rounded up, at $`\Lambda = 2^{20}`$ rows, $`n = N_T = 2^{80}`$, $`N_P = 2^{66}`$ and $`2^{15}`$ resharings to new keys, with all advantages and the online game set to 0. The searches are $`E_K + (x_1 + 4\sqrt{DA_K})^2`$. The static figures are those of [Theorem 5](gyre-links.md#3-quantum-queries), with $`\mathsf{coll}`$ taken at $`\mathsf{chain}`$, which pays for hash chains twice.<sup>[computed](../code/calc/security/adaptive-quantum-gyre.py)</sup>

| | 17 of 25 | 67 of 100 | 86 of 128 | 127 of 128 |
|-|-|-|-|-|
| $`f`$ | 8 | 33 | 42 | 63 |
| $`Q = 2^{96}`$, $`D = 2^{64}`$: searches; $`\mathsf{chain}`$ | −89.9; −161 | −89.9; −93 | −89.9; −67 | −89.9; −57 |
| the whole bound; static | −89.9; −91.9 | −89.1; −90.1 | −67.8; −66.8 | −57.8; −56.8 |
| $`Q = 2^{128}`$, $`D = 2^{40}`$: searches; $`\mathsf{chain}`$ | −81.9; −153 | −81.9; −85 | −81.9; −59 | −81.9; −49 |
| the whole bound; static | −81.9; −83.9 | −81.1; −82.1 | −59.8; −58.8 | −49.8; −48.8 |
| $`e_0`$ with the last three terms of $`Z`$ | −148 | −145 | −144 | −144 |

The longer witness does not appear in $`\mathsf{chain}`$, and $`x_0^2`$ is under $`2^{-275}`$. For the hash terms, that puts the adaptive level two bits below the static one at 25 members and one bit below at 100. Above that adaptivity costs nothing: the adaptive bound is one bit smaller, since the static one pays for hash chains twice. With $`\mathsf{coll}`$ at [the rule on collisions](gyre-links.md#3-quantum-queries) it pays once, and the two agree.

The loss in the ML-KEM term is larger. Its advantage, taken as that of a search for the 32-byte message, is $`4DQ/2^{256}`$. At 17 of 25 with $`Q = 2^{128}`$ and $`D = 2^{40}`$, the bound comes to $`2^{-69.1}`$ for one committee and to $`2^{-53.1}`$ after $`2^{15}`$ resharings. For the same cases the static proof gives $`2^{-76.6}`$ and $`2^{-60.7}`$. At $`D = 2^{64}`$ the adaptive bounds move to $`2^{-43.8}`$ and $`2^{-27.8}`$, and the static ones to $`2^{-52.6}`$ and $`2^{-36.7}`$.<sup>[estimated](../code/calc/security/adaptive-quantum-gyre.py)</sup>

**Table 4.** Margins in bits beside a stock key, by [the method of the margins file](../security/margins.md#the-method), at $`2^{64}`$ signatures and one key generation, for band opening and for short masks at their own width. At circuit depth $`2^{40}`$ the first four rows are 0.0, and the last reads −0.1, −0.1, −0.3 and −1.1. With short masks priced on MLWE-65 the margins stay at −66.4 and −64.5.<sup>[estimated](../code/calc/security/adaptive-quantum-gyre.py)</sup>

| Circuit depth $`2^{64}`$ | 3 of 5 | 7 of 10 | 17 of 25 | 67 of 100 |
|-|-|-|-|-|
| static, $`2^{15}`$ resharings | 0.0 | 0.0 | 0.0 | −0.4 |
| adaptive, $`2^{15}`$ resharings | −1.1 | −1.9 | −3.6 | −6.9 |
| adaptive, $`2^{10}`$ resharings | −0.2 | −0.5 | −1.0 | −2.9 |
| adaptive, one resharing | 0.0 | 0.0 | −0.1 | −0.2 |
| adaptive, $`2^{15}`$ resharings, without P4 | −12.1 | −14.1 | −16.7 | −20.7 |

The bottom row of Table 4 shows what is lost when a caller skips P4. With P4 skipped, a corrupted party can list a newcomer's link key in another record before any honest party has seen the purpose behind it. To cover this, the proof draws a place for each pair of a seed and a key, and $`n_{ct} = N_L^2`$. The static quantum theorem counts links in the same way, so under resharing it has two options. It can take P4 as a premise and include the term $`\mathsf{late}`$. Or it can count [<i>N</i><sub><i>L</i></sub><sup>2</sup> links](gyre-links.md#3-quantum-queries) and have no such term. The second option comes to −8.2 for 17 of 25, $`2^{15}`$ resharings and depth $`2^{64}`$.<sup>[estimated](../code/calc/margins/other_counts.py)</sup>

We know of no attack that reaches the loss in Table 4. Three alternative approaches strike the balance differently.

- For one committee, [a guess of the corrupt set](adaptive-tools.md#3-guessing-the-set) reaches the static bound. This comes at the expense of 2.6 bits on all terms at 3 of 5 and 20.8 bits at 17 of 25.
- [The find game](adaptive-quantum-kem.md#5-what-the-count-of-cells-can-be) counts keys, not links. Under a further assumption on ML-KEM this gives −0.9 instead of −3.6.
- For a protocol whose proof bears loose keys, [ephemeral keys that are erased](adaptive-quantum-erasure.md#3-pair-keys) reduce such a term to a plain sum in the class memory. The specification does not use them, and this file has no theorem for them.

## 6. What the reductions cost

The reductions of Theorem K1 also test each layer weakly and measure its inputs at a find, and that theorem gives their counts. Each other reduction is pointwise, so [the wrapping lemma](quantum-lift.md#3-pointwise-reductions) makes it a quantum program. In $`\mathcal{G}`$ let $`F`$ be $`T_2`$ at the drawn key of each address and $`T_1`$ elsewhere, and let $`P^\circ`$ hold the entries of $`T_1`$ at drawn keys. By the map of Lemma 1, $`F`$ is uniform and independent of $`\Sigma^\circ`$, the halves of identity seeds and $`P^\circ`$, which holds the lower keys. The oracle shows $`P^\circ`$ at an exposed key and $`F`$ at all other inputs. A key that nobody has read is drawn when it is exposed, and kept as a set entry. So each solver answers a query by one call of a private random function, after look-ups in four lists: exposed seeds, exposed keys, entries that were set, and all $`n_{ct}`$ places. The last list has $`2^{25.3}`$ entries at 17 of 25 with $`2^{15}`$ resharings. The lists of keys and set entries grow with the processes, and pass $`2^{66}`$ entries at the counts of Table 3 once parties have fallen. These look-ups are cheap only in quantum-readable memory.

A function that is independent on $`2Q + n`$ points serves exactly once lengths are capped, and a pseudorandom function that resists quantum queries is cheaper and adds its advantage, as in the static proof. With $`H`$ fixed, the solvers cannot [borrow](quantum-lift.md#3-pointwise-reductions) the function from $`H`$. The classical work at a fall is that of Table 1 of the adaptive proof. Each signature reads sign-coins, so $`\mathcal{F}_a`$ asks for at most $`n`$ signatures. A reduction for ML-KEM calls decapsulation at most $`f`$ times for each process of the holder and each delivery of gifts, as in [Game 6 of the static proof](gyre-links.md#2-classical-queries). The counts of Table 3 let one key serve up to $`2^{66}`$ processes, each with a signed hello, which is past [the 2<sup>64</sup> chosen messages of NIST's definition](adaptive-other-forms.md#3-the-whole-signer-under-fhe). The prices of section 5 read neither count.

## 7. Limits

- *The ML-KEM term* appears under a root with the factor $`c_D^2`$. The static proof has a plain sum instead.
- *The union over sets* $`J`$, at the sizes and the $`\Lambda`$ of Table 3, is 3 to 4 bits above the classical rate read with $`m`$ substituted for $`T + f`$, as in the static quantum proof, since $`\binom{m}{f+1}16^6/\binom{m}{f+2}\Lambda = 16(f + 2)/(m - f - 1)`$ at $`\Lambda = 2^{20}`$. It becomes the binding hash term from about 100 members on, and a larger field $`\mathbb{K}`$ would bring the level back. The rate $`\varepsilon_1`$ passes the $`2^{-225.3}`$ of a challenge of ML-DSA-65 only from 123 members on, and at 128 members from $`f = 48`$. At 127 of 128 it lies 5.5 bits above, and Table 4 has no column at these sizes. With all advantages at 0, the bound in the last two columns of Table 3 exceeds 1 around $`DQ = 2^{227.8}`$ and $`2^{217.8}`$.<sup>[computed](../code/calc/terms/product_form.py)</sup> [The search among challenges](quantum-lift.md#7-what-does-not-lift) voids the bound on forgery near $`DQ = 2^{225}`$ for one key.<sup>estimated</sup>

- *Premise P3* is a property of SHA-3 on 32-byte seeds. The classical theorems call on it as well, for link keys that repeat or are met before they are shown.

- *Premise P4* is a duty of the caller, which the code does not enforce. A caller that skips it ends up with [the last row of Table 4](#5-what-the-terms-come-to).

- *Not covered:* names and progress, and the import of B.9, whose adaptive proofs are for classical queries only ([Corollary 1](gyre-progress.md#6-the-rate-of-signing), under an honest coordinator, and [Theorem A](gyre-options.md#2-import-of-a-stock-key), for a holder that is never corrupted); shared seeds, for which the proof is both static and classical; faults in computation, whose guards in B.8 have [a static proof](gyre-options.md#3-guards-against-faults); a source whose bytes at a join or a signature are stuck, known or chosen, since the proof takes these draws as uniform and [the step for the hashed draws of B.8](gyre-links.md#draws-that-never-repeat) is static; and cloned processes under the specified tags. For released signatures the strong form holds in both settings ([proof](gyre-joins.md#2-strong-forgery-on-real-links)). For ordinary forgery, the variant with tags under link keys tolerates cloned processes within its budget ([Theorem 2](resets-lift-gyre.md#2-the-theorems)). The bounds count queries and layers. Gates and memory are not counted.
- *Gyre on a log and sparse signing on a chain* have only a [sketch](adaptive-gyre.md#4-quantum-queries) for quantum queries under adaptive corruption. Gyre on a log has [a static quantum bound](gyre-async-quantum.md), which does not carry over because it takes seeds and keys that are never shown, and the links of a variant of it have [a proof](gyre-async-links.md#4-quantum-queries). The other forms on a chain lack a quantum bound.

## Lean

Lean has the following parts:

- the rules Hide, Search and Hash chain ([Table 1 of the quantum lift](quantum-lift.md#4-the-rules));
- [Theorem K1 for named inputs](../lean/Adaptive/Tables/Statement/Named.lean) with equal secrets under the root;
- [a coarser form](gyre-links.md#6-what-lean-covers) of the static quantum chain on real links;
- steps 3 (b) to 6 of the classical adaptive proof [for one committee over ideal parts](../lean/Gyre/Adaptive/Main.lean).

Theorem 1 and Lemmas 1 to 4 assemble these parts in this file. They are proved on paper, not in Lean.

## Credit

We use the rules Hide, Search and Hash chain, the shadow lemma and the wrapping lemma of [the quantum lift](quantum-lift.md). We also use Theorem K1 with its weak tests from [the file on ML-KEM under quantum queries](adaptive-quantum-kem.md). Those files credit each one.

Specification: [Gyre](../specs/gyre.md) · Classical adaptive proof: [adaptive-gyre.md](adaptive-gyre.md#2-gyre-with-a-coordinator) · Static quantum proof: [gyre-links.md](gyre-links.md#3-quantum-queries) · Figures: [adaptive-quantum-gyre.py](../code/calc/security/adaptive-quantum-gyre.py) · Margins: [margins.md](../security/margins.md#the-method)
