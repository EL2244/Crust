# Frazil for large groups as specified, against quantum queries

This file proves a bound against quantum queries for the parties of Frazil for large groups running on their engine, both under static and under adaptive corruption. The setting is the quantum random oracle model, with each label of the specifications answered by an independent oracle. Key generation and a key dealt by an honest dealer both lie within the theorem; a corrupted dealer does not. The bound bottoms out in ML-KEM and in key-only forgery, and [Theorem 2 (d) on key-only forgery](key-only-routes.md#2-quantum-queries) takes the latter the rest of the way to the standard's own game.

Addressing keeps the count small. Theorem 9 of [the adaptive proof](seed-engine-large-adaptive.md) handles own streams and notes as drawn bytes, because giving each batch a 32-byte key would put into the bound a term that grows with the number of batches. Inside the engine, each call under such a key carries the name of its batch and of its owner. This makes it possible for the game to draw all these keys beforehand, each at the address its calls name, and between them they cost a single search.

The static bound, for $`2^{128}`$ queries, one run and one key, and with all advantages set to zero, is $`2^{-54}`$ at depth $`2^{64}`$ and $`2^{-78}`$ at depth $`2^{40}`$, for each group size in Table 1. If each advantage against ML-KEM is counted at the cost of a search for 32 bytes, the static bound at depth $`2^{64}`$ among 100 holders climbs to $`2^{-48.6}`$. The bound breaks down under adaptive corruption. At depth $`2^{64}`$ and on the specification's rings, it overshoots the search among challenges that any stock key faces ($`2^{-33}`$) in the largest groups of Table 1. For 100 holders with whole keys it stands at $`2^{-12.2}`$, 21 bits over that search. With keys on parts it crosses that search already at 50 holders, where it is $`2^{-26.1}`$.

The proof draws on [the adaptive proof](seed-engine-large-adaptive.md) [C], [its key generation](tables-large-keys-adaptive.md) [K], [the variants as specified](frazil-variants-as-specified.md) [V], [the adaptive bound as specified](frazil-large-adaptive-specified.md) [A], [the lift of the engine](seed-engine-quantum.md) and section 2 of [the ledger](seed-engine-falls-quantum.md#2-the-ledger), whose notation we adopt. [S] refers to the specification of [Frazil for large groups](../specs/frazil-large.md), and [E] to that of [its engine](../specs/large-engine.md).

## 1. The theorem

**The game** is that of Theorem 1 of [A], against an adversary of [the quantum model](seed-engine-quantum.md#1-model-and-counts) with $`Q`$ queries in depth $`D`$. Keys are *whole* or *on parts.* In the static game all corruptions come first. Neither option (Q1) nor (Q2) of [C] is taken. $`Q_a \le 2^{65}`$ counts the attempts under one key, and $`n`$ the classical calls, strings of fresh bytes and showings together. $`N_b`$ counts the batches, with those of key generation and loads, $`N_s \le n`$ the salts and deals, $`Q_t`$ the tested sums of MACs, and $`n_{\mathsf{key}}`$ the key generations that an honest holder joins and the deals that a dealer starts. Two duties lie with callers.

| | Duty | Otherwise |
|-|-|-|
| (M1) | All runs and set-ups have one list of $`N`$ holders, with one ML-KEM key each, in one order that callers fix before the first run and that does not follow from the keys. These keys, the runs and the set-ups serve [S] alone. | The counts on keys grow by the factors in [section 4 of the lift](seed-engine-quantum.md#4-keys), and Table 2 lacks labels. |
| (M2) | A holder joins at most $`R`$ runs of pair keys and $`R'`$ set-ups of keys of three. It caps the key generations that it joins, and a dealer the deals that it starts. Each count rises before the first message and holds over all restarts. So $`n_{\mathsf{key}}`$ is at most $`N`$ times the cap of a holder plus the caps of dealers. | The network alone can force new runs and deals, and the bound grows with them (Table 3). |

**Terms.** Put $`n_{ct} = RN(N - 1)`$, $`R'' = \max(1, R')`$, $`N_3 = R'\binom{N}{3}`$, $`N' = n_{ct} + N_3`$ and $`\sigma = 2 \cdot 2^{-256} + q^{-11}`$. Read $`n_F`$ and $`n_{\mathsf{sys}}`$ as [A] does for the class of the winning key, and read 1 for them and for $`n_0`$ in the static game. Put $`\varepsilon_F = n_Fq^{-11}`$, $`\varepsilon_R = 14n_{\mathsf{sys}}\sigma`$, $`\omega_0 = N2^{-256}`$ and $`\omega = 2^{-256} + Q_a2^{-627}`$, let $`(x_L, e_L)`$ be the pair of Lemma 2 of the ledger at $`\varepsilon_L = 2^{-255}`$, and

```math
\mathsf{luck} = \Big(\sqrt{\mathsf{HC}(\varepsilon_F) + \mathsf{HC}(1.02\varepsilon_R) + \mathsf{HC}(2^{-263}) + nN_s\delta + (n + s)\omega_0} + \sqrt{s\omega_0}\Big)^2,
```

```math
\varepsilon^\circ = (Q_t + n)2^{-256} + N_b(n_{\mathsf{sys}} + f + 2)\sigma + 2^{-256}, \qquad \varepsilon_{\mathsf{keys}} = (1 + 2R + R'')\Theta2^{-256} + n\Theta\delta,
```

```math
x_2 = 2u\big(1 + \sqrt{2R} + \sqrt{R''}\big) + v\big(\sqrt{n_{ct}} + \sqrt{N_3}\big) + x_0, \qquad e_2 = \big((2 + 2R + R'')n + sN' + N'^2\big)2^{-256} + e_0 + \mathsf{Col},
```

```math
\mathsf{B} = \mathsf{Col} + \Theta\delta + n_{\mathsf{key}}\kappa_{\mathsf{key}}e^{\Lambda_{\rm n}}\Big(2^{-216} + \big(\sqrt{Y' + 2s\omega} + \sqrt{2s\omega}\big)^2\Big),
```

```math
Y' = n2^{-256} + Q_a2^{-370} + 2Q_a2^{-166} + n_0^{1/\alpha}e_{\rm s}^{3Q_a}e^{Q_a\Lambda_\alpha}\big(\mathsf{Adv}_{\mathsf{KO}} + 2^{-320}\big)^{1 - 1/\alpha} .
```

Here $`\kappa_{\mathsf{key}} = (1 + 2^{-13})/p_{\mathsf{key}}`$ as in [K], with $`p_{\mathsf{key}} \ge 0.98`$ by [the lemma on the share of keys](serac-large-keys.md#3-the-share-of-keys), or 1 for a dealt key, $`\Lambda_{\rm n} = Q_aN2^{-88.4}`$, and $`\Lambda_\alpha`$ is read with $`\bar\Xi_\alpha + 2^{-200}`$.

**Theorem 1.** On each row of section 1 of [S], at $`\alpha = 256`$, the chance of a win under a key of one class is at most
- (a) $`\mathsf{W}\big(\mathrm{Kem},\ x_K + x_L,\ \mathsf{luck} + \varepsilon^\circ + \varepsilon_{\mathsf{keys}} + e_L + \mathsf{Col} + (5n + n_{ct}^2)2^{-256} + \mathsf{B}\big)`$ for static corruption, and
- (b) $`\mathsf{W}\big(e'_K,\ x'_K + x_2 + x_L,\ \mathsf{luck} + \varepsilon^\circ + e_2 + e_L + \mathsf{B}\big)`$ for adaptive corruption.

Both bounds also hold on each further row that meets [the conditions of the proof](frazil-large.md#1-setting-and-key) at $`w = 8`$, and on the rings of profile (W) of [C], with one weight for each run of wires as in [E], the largest $`1/\mathsf{k}_F`$ for $`q^{-11}`$ in $`\varepsilon_F`$, the sum of $`1/\mathsf{k}`$ over three rings for $`\sigma`$, and $`\varepsilon_R`$ raised to $`2^{-300}`$ if it is smaller. The solver for key-only forgery holds a private random function and compares each query with its lists. In (a) it sets no value of $`F`$, and in (b) it runs the tests of $`\mathcal{A}^\ast`$.<sup>proof</sup>

Not counting the square roots and $`\log_2n_{\mathsf{key}}`$, the reduction to key-only forgery at advantage $`2^{-128}`$ loses 0.72 bit in (a), and in (b), among 100 holders, 1.07 bits.<sup>[computed](../code/calc/variants/frazil_large_quantum_specified.py)</sup> At the counts of Table 1 the search among challenges alone gives an advantage of about $`2^{-33}`$ at depth $`2^{64}`$ and $`2^{-57}`$ at $`2^{40}`$. At these two values, and with the advantages against ML-KEM at zero, the whole bound for one key, with its roots and oracle terms, lies 0.35 and 0.45 bit above them in (a), for each size. In (b) on whole keys it lies 0.44 and 0.53 bit above them among 25, and 0.66 and 0.74 among 50.<sup>[computed](../code/calc/terms/frazil_large.py); the search estimated</sup>

**Table 1.** Base-2 logarithms of all oracle terms, rounded up, at $`Q = 2^{128}`$ and depth $`2^{64}`$; $`2^{40}`$. The counts are $`n = 2^{100}`$, $`N_b = 2^{64}`$, $`Q_t = 2^{76}`$, $`Q_a = 2^{65}`$, one run and one key, with the advantages put to zero and the far end left in. *Priced* takes each advantage against ML-KEM as a search for 32 bytes, at $`4DQ/2^{256}`$. Keys of three move no entry. [The search among challenges](quantum-lift.md#510-the-recipe-lifted) that any stock key faces has $`-33`$; $`-57`$.<sup>[computed](../code/calc/variants/frazil_large_quantum_specified.py); priced figures and the search estimated</sup>

| $`T`$ of $`N`$, $`f`$ | static | priced | adaptive, whole keys | priced | adaptive, on parts | adaptive, whole keys, rings of (W) |
|-|-|-|-|-|-|-|
| 5 of 7, 2 | −54.0; −78.0 | −53.7; −77.7 | −50.7; −74.7 | −46.8; −71.7 | −50.0; −74.0 | −52.6; −76.6 |
| 9 of 13, 4 | −54.0; −78.0 | −53.3; −77.3 | −48.7; −72.7 | −44.9; −69.8 | −46.9; −70.9 | −51.0; −75.0 |
| 17 of 25, 8 | −54.0; −78.0 | −52.2; −76.2 | −45.0; −69.0 | −42.4; −67.1 | −39.9; −63.9 | −49.1; −73.1 |
| 34 of 50, 16 | −54.0; −78.0 | −50.5; −74.5 | −35.8; −59.8 | −35.5; −59.6 | −26.1; −50.1 | −47.3; −71.3 |
| 67 of 100, 33 | −54.0; −78.0 | −48.6; −72.6 | −12.2; −36.2 | −12.2; −36.2 | void; −14.9 | −45.3; −69.3 |

The check, at $`2^{-54.7}`$ for depth $`2^{64}`$, is the biggest term in the static bound. The term $`\varepsilon_{\mathsf{keys}}`$ and the secrets of ML-KEM are each worth about $`2^{-60}`$, shut values $`2^{-61}`$, notes $`2^{-119}`$ and the coin $`2^{-124}`$, among 100 holders.<sup>[computed](../code/calc/variants/frazil_large_quantum_specified.py)</sup>

## 2. Labels and strings

By [premise (A1)](frazil-as-specified.md#1-the-theorem) the labels split $`H'`$ and $`F`$ into independent oracles, and an entry is the whole stream of one input. The prefix tells two labels of one name apart, and we write it where both occur.

**Table 2.** The labels of [E] and [S], with the hidden string that an input holds.

| | Labels | Hidden string | Fields that name it | Step |
|-|-|-|-|-|
| T | seen | the 32 bytes of a join; the first 32 behind its salt | | 1 |
| L0 | salt, group-salt; setup-salt, setup-coins; frazil-large/deal | 64 fresh bytes | none is used | 1 |
| K | setup-pair | two secrets of ML-KEM | run, pair | 2 |
| L1 | large-engine/own; note; frazil-large/own; noise | fresh bytes: 32; 32; 32; 48 | $`(\mathsf{rid}, j)`$; $`(g, j)`$; $`(\mathsf{kid}, j)`$; $`(g, j)`$ | 3 |
| L1 | masks; salt in the test below | 64 fresh bytes | none is used | 1, 3 |
| G | keys, stored (both prefixes), string, group-hash, group-both | pair keys, stored forms, shares, dealt strings, keys of three | | 4 |
| L2 | setup-echo, group-key, group-send, group-echo, layer, large-engine/deal, pad, mac, list | a pair key | the pair | 5 |
| L3 | wedge; commit, frazil-large/pad, mac; large-engine/deal with equal ends; key | a key of three; a layer key; the own key of a batch; the long-term own key | the group; $`\mathsf{kid}`$ and pair; $`(\mathsf{rid}, j)`$; $`(\mathsf{kid}, j)`$ | 5 |
| L4 | the streams of the sampler | a private seed, 64 bytes | none | 5 |
| N | name, plan, large-engine/chain, list-name, points, setup-name, group-name, holders, profile, keygen, dealt, attempt, frazil-large/list, number, release | none | | 6 |
| C | large-engine/weights, coin, form; frazil-large/weights | none | | 6 |
| V | wrap, frazil-large/chain, lock, next, body | a key of a list, a chain value | Lemma 3 | 8 |
| H | shift | the coin | $`d_1`$ | 9 |

Each call of a party takes fresh bytes of its own, and one label reads them, with three exceptions. The bytes of a run serve setup-salt and setup-coins. Outside key generation the bytes of a join and the first 32 behind its salt also go to seen, for a test of equality. The call that takes the first request of a key generation gives its 64 bytes to masks and, for a test against its salt, to salt, and their first 32 to the own key of the batch.

*Clash* is the event that two honest calls under the labels of row N, or under chain and next of [S], have unlike labels or inputs and one digest. *Early* is the event that two salts are equal, that an honest call under name holds a salt which its party draws later, or that an honest call under the chain of [E] on a digest $`g`$ holds a note at the place of a party which draws this note on $`g`$ later. *Lucky* is that of [section 6 of [C]](seed-engine-large-adaptive.md#6-quantum-queries), with its addresses, on the names that [Lemma 4 of [A]](frazil-large-adaptive-specified.md#4-several-profiles) counts for the class at hand. It reads the honest calls under weights, coin and form, and those for the weights of list 2 as in section 1 of [K]. In the static game let $`A`$ hold the parties that the address lists. There a call is lucky only if $`A`$ has $`M - f`$ members or more. The test of form reads $`A`$ for the set $`J`$, and weights and coins read the one system on $`A`$, if $`A`$ fits. Clash and Early halt the game and count as a win up to step 6, so no party meets the refusal of a repeated salt. The value of the test above counts as a salt, in Early and in $`N_s`$. Lucky halts nothing, and only steps 6 and 7 read it.

A step is *free* in the sense of the ledger. Of the steps in [V] and [A], these read calls of the adversary: the stops of (T1), all of (T3) and (T6), the stops on keys in Lemma 2 of [A], and the shares of lucky calls. Section 4 replaces them. All others cut entries into values, put parties and programs into the class of [C] and [K], on whole lists or on parts, change the adversary, or count views. So they are free.

Notes and coins are short, and there are many of them. Yet every input names a digest, and few notes or coins have a digest in common, so there is no need to add their masses. This is the content of Lemma 0.

**Lemma 0 (writes by blocks).** In [Theorem 4 of the quantum lift](quantum-lift.md#53-reprogramming) cut the cells into blocks that are fixed ahead. Let the branch fix before each call the blocks that its list may meet, which the call *uses.* If each call has mass at most $`\mathsf{m}`$ and no branch uses a block more than $`k`$ times, all calls cost the pair $`(\sqrt{sk\mathsf{m}}, sk\mathsf{m})`$.<sup>proof</sup>

*Proof.* Take the letters in the proof of Theorem 4. For a block $`\mathcal{K}`$ and a node of the tree let $`\nu_\mathcal{K}`$ sum $`\lVert(1 - \Pi_x)\Psi\rVert^2`$ over the cells $`x`$ of $`\mathcal{K}`$, with $`\Phi`$ for $`\Psi`$ in the third run. It is zero at the root. On a basis state of the inputs a layer commutes with $`\Pi_x`$ for each cell $`x`$ that no slot holds, a classical query counts as one slot, and instruments and the projections $`\Pi_L`$ raise nothing. So from a node to its children $`\nu_\mathcal{K}`$ grows in sum by at most the weight of the slots in $`\mathcal{K}`$, and these weights sum to at most $`s`$ over all blocks and nodes. In the mean over its list a call adds to $`\Gamma`$, or to $`\Lambda`$ in the third run, at most $`\mathsf{m}`$ times $`\nu_\mathcal{K}`$ at its node, summed over the blocks that it uses. For a block and $`i \le k`$ no branch holds two $`i`$-th uses, so $`\nu_\mathcal{K}`$ at these nodes sums to at most the weight of all slots in this block. Hence $`\Gamma`$ and $`\Lambda`$ are at most $`sk\mathsf{m}`$, and the last step there gives the pair. □

## 3. Three lemmas

In rows L1 and L3 of Table 2 an *address* is a kind of string with a value of the fields that name it. Its *owners* are the holders that it names, so both ends for a layer key, whether or not they have stored $`\mathsf{kid}`$. The *cells* of a string at an address are the inputs under the labels of this kind that hold these values and this string, whatever their other fields hold. A string that is first taken when an owner is corrupt is *plain:* real code reads it on the real oracle.

**Lemma 1 (strings at addresses).** Let each string of a level that is not plain be a fresh draw or an unread entry when an owner first takes it, let it have one address, and let no address serve two strings short of a halt. Then the level costs the pair $`(2u, n2^{-256})`$ under adaptive corruption, and $`\Theta2^{-256}`$ under static corruption, whatever the number of strings. In the item [*Keys* of the ledger](seed-engine-falls-quantum.md#2-the-ledger) such strings add nothing to $`W_i`$ and $`E_i`$. The strings of rows L1 and L3 meet these premises, but for keys of three and the bytes under masks. After step 1 below, the level of row L1 hides these bytes too, at the same price. Then an entry under a string of this row may be indexed by its address or symbol and its public fields alone.<sup>proof</sup>

*Proof.* Before the run draw a string $`e(a)`$ and a table $`\Gamma(a, \cdot)`$ for each address $`a`$. Let the oracle answer from $`\Gamma(a, \cdot)`$ at the cells of $`e(a)`$. It is a uniform function, apart from all $`e(a)`$. So an owner may take $`e(a)`$ as its string, which is exact, and it then reads $`\Gamma(a, \cdot)`$. In the late game the oracle answers from $`\Gamma(a, \cdot)`$ only once $`e(a)`$ was taken and an owner is corrupt, and nothing reads $`e(a)`$ before. An input has one label and names one address, so [Hide](quantum-lift.md#52-hide-and-search) gives the pair. For static corruption no string shows, and [Lemma 1 for Nunatak](nunatak-quantum.md#2-proof) gives the term, where sets may read the history as in [Theorem 10 of the quantum lift](quantum-lift.md#57-values-that-are-never-shown). In a level with other strings the set of Hide is the union, and no string at an address needs fresh values or a test for equality.

*Addresses.* Short of Clash and Early a party forms $`\mathsf{rid}`$ once, a digest $`g`$ fixes $`\mathsf{rid}`$ and its round, and note and Commit leave once. A holder refuses a stored $`\mathsf{tr}`$ or dealt $`\mathsf{kid}`$, and $`\mathsf{kid}`$ fixes $`\mathsf{tr}`$ and the set-up. So it stores a $`\mathsf{kid}`$ once. Off the stop at a MAC in step 5, honest ends that store a run hold one pair key, so they read one entry under layer. The 48 bytes of a Commit have one address for all attempts.

*Masks.* The cells of these 64 bytes are all inputs under masks or salt that hold them. Step 1 gives them fresh values at the draw. If the call forms a name $`\mathsf{rid}`$, take the first 32 bytes as $`e(\mathsf{rid}, j)`$, which is exact. Add these cells to the set of Hide, for all strings that are drawn and have not shown. The late game reads neither half of such a string, so an input under masks or salt holds one with chance at most $`n\delta \lt 2^{-256}`$. After a corruption the oracle compares the field with its list and reads no other table.

*Other fields.* In row L1 an owner makes one call at the cells of an address, or one for each attempt under noise, and one under each of masks and salt. In the late game all other entries there are unread. The other fields of these calls hold the vectors, the long-term own key or a digest under stored of the owner's keys. The value that it reads is uniform whatever these are, and the game may write it at the full input when the owner is corrupted. □

**Lemma 2 (luck).** In the game on tables a stop has chance at most $`\mathsf{luck} + 2^{-256}`$. Off the stops, Lemma 3 of [C] and the comparison of the two forms of the key in section 1 of [K] hold for the names that Lucky reads.<sup>proof; loads [computed](../code/calc/variants/frazil_large_quantum_specified.py)</sup>

*Proof.* Follow Lemma 8 of [C], in its world with the fresh start at notes, since there is no link. A note is an unread entry when its owner forms it, so it is a fresh draw of 256 bits. At this draw give fresh values to the inputs under chain that hold it at the place of its party, on its digest $`g`$. The inputs on one $`g`$ form a block, fixed ahead, which at most $`N`$ draws use. So Lemma 0 prices all draws at the pair $`(\sqrt{s\omega_0}, s\omega_0)`$. An honest call on $`g`$ meets at most $`N`$ later draws, so Early costs $`n\omega_0`$ for notes and $`nN_s\delta`$ for salts. Off Early each honest call on the notes reads a cell whose address lists all honest parties whose notes stand in it.

Three games remain, each on the labels of Clash and one part, with all other tables as data. A witness is a point of the part with the chain behind it, down to its name. Its address gives profile and records, and the request gives body and part, so program, systems and rows are fixed. A record holds the given points, those of loads among them, so no walk leaves the batch.
1. *Points under form.* A call names one ring, and each run of wires has one uniform weight. By Proposition 3 of [A] a share $`n_F/\mathsf{k} \le \varepsilon_F`$ is lucky. In the static game one set of $`f' + 2`$ members of $`A`$ on which an entry, raised or not, does not fit gives the share $`1/\mathsf{k}`$.
2. *Points under chain.* Call a digest lucky if its expansion under weights or coin is lucky in some ring, on the view behind it. A batch has at most two binary check rings and one over $`\mathbb{F}_q`$, so this has chance at most $`\varepsilon_R`$, apart for each digest. A test, with all records and earlier coins as strings, has under $`2^{50}`$ bits, and $`2^{500}\varepsilon_R \ge 2^{200}`$. So by the proof of [Lemma 3 of the lift](seed-engine-quantum.md#2-three-lemmas-on-coins) the share of lucky digests is at most $`1.02\varepsilon_R`$ for all tests, but for $`2^{-256}`$.
3. *Points under the weights of list 2.* The witness also holds the entries under keygen for $`\nu_2`$ and for the body of the second request, which holds $`e`$. The share is $`(2/q)^{12} \lt 2^{-263}`$, for one system.

A batch has under $`2^{16}`$ rounds and an input names under $`2^{16}`$ digests, so the caps $`w`$ and $`\nu`$ serve. An address holds the profile, so a witness can ask for its class. In the static game, off Clash and a false sum of MACs, all honest members have their notes in the view of an honest pass of the test of form. So off Early its address lists them all, and $`H(\tau_F) = A`$. □

*Entry, short value, long value, adopts, open, shut, hit* and $`\mathcal{G}'`$ are those of Lemma 2 of the ledger. Draw an entry for each pair $`(d, j)`$, each triple $`(d, i, j)`$ and each chain value. Under a key of the class an honest signer $`j`$ adopts them, in this order, as $`\xi_j`$ when it sends Number on $`d`$, and as $`\xi'_j`$ and $`\xi''_j`$ when it forms body $`i`$ on $`d`$ with this chain value, in the entries under its own key. They are the short values under wrap and chain, under lock, and under next. Chain values under keys of the class are the long values. A value opens when its owner is corrupted or when it stops being shut in the sense of [section 5 of [C]](seed-engine-large-adaptive.md#5-frazil), but not before it is adopted, and $`\xi''_j`$ only with its chain value.

**Lemma 3 (shut values).** Under static and under adaptive corruption the pair $`(x_L, e_L)`$ leads from the game after step 7 to $`\mathcal{G}'`$, cut at the first hit. There Lemma 7 of [C] and item 2 of its step 5 hold with this cut in place of the stop at calls and showings in $`\mathsf{B}`$.<sup>proof</sup>

*Proof.* The proof of Lemma 2 of the ledger reads of its first game only that no oracle shows the values that are set, and that each is uniform and unread when it is set. After step 5 no oracle shows an entry under the own key of an honest signer. Short of Clash each Number, Release and Next has a digest of its own, which fixes $`\mathsf{kid}`$, and a signer answers each once and forms each body once. So each entry is adopted once at most, and no stream is set. The end at two equal long values stands for Clash on chain values.

For (N1) take a wide view up to a time $`\tau`$, an input whose owner $`l`$ is honest, and a set $`U \supseteq C(\tau)`$ of $`f`$ holders without $`l`$. An entry that is not adopted is unread. An adopted key stands in one term, under pads. If its label has not closed, the view does not read this term. At a dead position the body of $`l`$ is shut, so move the key with the message of $`l`$ and the entry under body. Else the sum is the key plus $`\varphi\lambda_l`$, and $`\varphi \ne 0`$ while the key is shut. By Lemma 7 of [C] no other sum that shows reads this blind. Move the key by $`-\beta\varphi`$, the piece of $`\lambda_l`$ at $`U`$ by $`\beta`$, and the word of $`b_y`$ in its batch so that $`y`$ stays. A closed sum at a dead position that reads this blind is restored by the message of a signer outside $`U`$ and its entry under body. This keeps the view and all factors, so the key is uniform on $`\mathbb{K}`$. Each input has one field for a short value. For (N2) the game reads a shut chain value only under body, through its symbol, and as the address of $`\xi''_l`$.

Lemma 7 there reads digests of honest calls, tests of MACs and showings. A Show and the joint test of section 7 of [S] count as calls at the input of the lock or wrap, so short of a hit they pass only on an open key. The halt of step 7 at a false pass of a keeper stands in both games, and $`Q_t`$ prices it in $`\mathcal{G}'`$, where a MAC under a shut wrap is unread. □

## 4. Proof of Theorem 1

Put the front end $`\mathcal{W}`$ of [V] into the adversary. It makes classical calls on public inputs, which $`n`$ counts. Steps 1 to 5 hold for the event of a win, Clash or Early, since these stops read honest calls and draws that are sent, and no hidden string.

1. *Rows T and L0.* Drop the refusals of zero bytes and the test under seen. This changes the game only at a draw whose first 32 bytes are zero, at a join whose bytes are the first 32 behind its salt, or where these two strings differ and have one digest. For this count draw the bytes of a join ahead with its salt, as in (T3) of [V]. No query moves these chances, which are $`2^{-256}`$ for a draw or a join and $`2^{-512}`$ for a salt. Charge the first to the strings and the others to the calls under seen, which gives the term $`n2^{-256}`$ in $`\varepsilon^\circ`$. These calls now wait for the corruption of their holder, and no step sets them. One use of [Lemma 1 (a) for helped Gyre](gyre-helped-quantum.md#3-two-tools) at 64 bytes hides the strings of row L0 until they show, at the pair $`(x_0, e_0)`$ of $`\mathsf{W}`$. [Lemma 5 (a) on salts](seed-engine-quantum-specified.md#4-dealt-set-ups-names-and-labels) treats the seed of the ML-KEM key under both labels of a run. Salts, coins and all that a dealer reads are now draws. The bytes under masks take only the half of this lemma that gives fresh values, and count among its $`n`$ strings.
2. *ML-KEM.* Each key gets at most $`R(N - 1)`$ encapsulations of honest senders, whichever runs end. Section 4 of the lift gives $`\mathrm{Kem}`$ and $`x_K`$ in (a), where solvers play all honest parties and so test the event, and $`(x'_K, e'_K)`$ in (b).
3. *Row L1,* by Lemma 1. Notes, masks, private seeds and both kinds of own keys are now unread entries.
4. *Row G.* End the game as lost at two honest calls of this row with unequal inputs and one digest. A host that plays all parties bounds this by $`\mathsf{Col}`$. Only tests and other calls of this row now read the digests under keys, stored and string. So a test may compare inputs, as in [Lemma 1 on salts](seed-engine-quantum-specified.md#3-proof-of-theorem-1), where the link of a deal is private and authentic by [duty (S2)](seed-engine.md#8-set-up-and-keys). Nobody else writes a store, and a holder forms a name once, so names decide these tests. Drop the loss for these three labels, which only raises the chance of the event, and make their calls when a holder is corrupted, which exposes all keys in its digests, or at the send of a string to a corrupt one.
5. *Rows L2 to L4.* A label under a pair key names the pair and may fix the run through a digest only. By [the rule on labels](seed-engine-quantum.md#4-keys) it meets $`2R`$ keys. Stop at a MAC of a run or set-up that its honest sender did not make. An echo of a set-up between honest ends is now a test on symbols, and all groups under its digest are exposed with either end. So the calls under group-hash and group-both wait for this time too, and the loss drops. By [Lemma 2 of [A]](frazil-large-adaptive-specified.md#2-runs-and-set-ups), whose part on set-ups now reads tables only, nothing reads a hidden key of three before a member stores it. Draw it at this time, or as a plain string if a member is corrupted first. At a store all members have sent their echo under its name, so its maker has joined this set-up. Hence a label under wedge meets $`R'`$ keys, and at most $`N_3`$ are drawn. The other strings of row L3 come under Lemma 1, and at most $`n`$ private seeds are drawn.

   In (b) the item *Keys* of the ledger sums steps 3 to 5 to $`(x_2, e_2)`$. In (a) number the keys of pairs and of three by the count of runs or set-ups at the end or maker, as the rule on labels does. Four uses of Lemma 1 for Nunatak then give $`\varepsilon_{\mathsf{keys}}`$.
6. *Luck.* Add Lucky to the stops, and bound all three by Lemma 2.
7. *Batches and keys.* [Proposition 3](frazil-large-adaptive-specified.md#3-the-engine) and Lemma 4 of [A] and section 1 of [K] lead to $`\mathsf{G}_0`$, with Lemma 2 for their lucky calls and Clash and Early for $`\mathsf{B}_1`$ and $`\mathsf{N}`$. The programs keep the duties of that proposition, by section 5 of [A]. The calls under points are honest calls at both ends of a MAC. The tests, the fresh $`S`$ and the last list read unread entries and cost $`\varepsilon^\circ`$. Halt, as a win until $`\mathcal{G}'`$, at a pass of an honest keeper under a key of the class on a sum that holds an honest MAC which was not sent on these points or lies under a shut wrap. All pads of counted names and keys pass to the simulator of [Lemma Z](adaptive-tools.md#6-zero-sums-show-a-sum-and-nothing-else). A stream is exposed whole, so its bytes are drawn from its values by (T2) of [V], refused strings included. None of these moves changes an input or a message under the labels of step 8.
8. *Shut values,* by Lemma 3.
9. *The bracket* is that of [Theorem 5 of the ledger](seed-engine-falls-quantum.md#5-frazil), on steps 3 to 6 of Theorem 6 of [C] as [K] and section 5 of [A] read them. Moves, swaps and cells change entries that no oracle shows, those under masks among them, so they are free. The term for known errors drops, and two points differ.

*The coin* has 256 bits. When a list closes, draw it then, which is exact unless an honest party took it as a reply, at $`n2^{-256}`$, and write fresh values under shift. Just before this act the coin is uniform, by its piece at a set $`U`$ that holds the corrupt set after the act. The inputs with one $`d_1`$ form a block, and one list closes on $`d_1`$, while one corruption may close several lists. So Lemma 3 (a) of the ledger, with Lemma 0 at $`k = 1`$ for the theorem that it cites, gives the pair $`(\sqrt{s2^{-256}}, s2^{-256})`$. The writes on $`\mathsf{G}`$ keep their masses, which sum to $`Q_a2^{-627}`$. Both roots add to $`\sqrt{2s\omega}`$ at most.

*Pick* reads 256 bytes. The 16 values of an attempt are drawn apart from the table of $`\mathsf{G}`$ on 48 bytes, so the stop at a short challenge costs $`16Q_a2^{-420}`$, inside $`Q_a2^{-370}`$.<sup>[computed](../code/calc/variants/frazil_large_quantum_specified.py)</sup> At a dead position the body stays shut, and the number is uniform by its kit for each challenge. All rows and forms have the constants of row 3 and entries of one shape, so no step asks for one profile.

The last game draws an entry when it is adopted and answers queries from lists, so the solver is [pointwise](quantum-lift.md#3-pointwise-reductions). In (a) no key between honest parties shows, so it holds no list for $`F`$. Pairs add along the chain, and additive terms join the last root. A row enters through Lemma 4 of [V] and the counts, and a ring through the shares in Lemma 2 and $`\sigma`$. □

## 5. The engine

**Proposition 4.** Let corruption be static, and let programs meet the rules in [Lemma 3 of [V]](frazil-variants-as-specified.md#3-the-engine-for-large-groups), with under $`2^{16}`$ rounds, under $`2^{16}`$ digests in an input and under $`2^{50}`$ bits in the plan and all records of a batch. Under [(P1) to (P4)](seed-engine-large.md#4-the-theorem), the three statements of that lemma on sections 1 to 8 of [E] hold against quantum queries, with the same simulators, at the distance $`\mathsf{luck} + Q_t2^{-256} + 4N_b\sigma + 2^{-256}`$. Here $`\mathsf{luck}`$ has no term $`\mathsf{HC}(2^{-263})`$, and $`\sigma`$ sums $`1/\mathsf{k}`$ over the check rings of a batch.<sup>proof</sup>

*Proof.* Under (P2) no oracle shows a hidden stream, and salts and notes are draws. Replace the adversary by [its shadow](quantum-lift.md#2-the-shadow), and cut the middle game off at the three stops in place of $`\mathsf{B}_1`$ and of its lucky calls. Lemma 2 bounds them with the plan for the profile in an address. Points under sums join the first game, since the test on bytes has the share $`2^{-256}`$ by Proposition 3 of [A]. So off the stops the batch fits, and no weight or level was lucky, by Lemma 2. All other steps compare digests of honest calls, messages and hidden values, and the simulator neither reads nor sets $`H'`$. □

Steps 1 to 5 of section 4 lead from real keys to these premises, for the chance of an event and at the terms of part (a).

## 6. Counts, rules and limits

**Table 3.** Base-2 logarithm of the least count of runs $`R`$ at which the bound passes $`2^{-33}`$, at $`Q = 2^{128}`$ and depth $`2^{64}`$, where 0 means one run. *Named* puts both ciphertexts into the input of a pair key, for which [the named form of the lift](seed-engine-quantum.md#5-yedoma) serves in step 2. Its second figure is for keys of three with $`R' = R`$.<sup>[computed](../code/calc/variants/frazil_large_quantum_specified.py); priced figures estimated</sup>

| $`N`$ | static; priced | adaptive, whole keys; priced | rings of (W); priced | rings of (W), named |
|-|-|-|-|-|
| 25 | 28; 20 | 17; 11 | 17; 11 | 28; 27 |
| 50 | 28; 18 | 14; 8 | 15; 9 | 28; 27 |
| 100 | 28; 16 | 0; 0 | 13; 7 | 28; 27 |

The only way batches enter the bound is through $`n`$, $`N_b`$, $`N_s`$ and $`Q_t`$. For 100 holders at depth $`2^{40}`$, the static total with $`2^{96}`$ batches, $`n = 2^{122}`$ and $`Q_t = 2^{106}`$ matches the one with $`2^{64}`$ batches.

The following rules of the specifications hold the terms down.<sup>[computed](../code/calc/variants/frazil_large_quantum_specified.py)</sup>

| Rule | What the proof loses without it, among 100 |
|-|-|
| own and the own stream name $`\mathsf{rid}`$ and owner, and note names $`g`$ and owner | one input meets $`2^{70}`$ strings, so the term is void at depth $`2^{64}`$ and $`2^{-15}`$ at $`2^{40}`$ |
| the call on the notes holds the digest before them | the masses of all notes add, to $`2^{-55}`$ in any depth |
| shift holds $`d_1`$ | the masses of all coins add, to $`2^{-60}`$ in any depth |
| masks reads all 64 bytes | one input meets the strings of all holders and key generations, at $`2^{-256}`$ each |
| a holder stores a $`\mathsf{kid}`$ once | an address under own serves two strings |

**Limits,** the worst first.

1. *Adaptive corruption and the built rings.* At depth $`2^{64}`$, the adaptive bound on the rings of the specification lies above the search among challenges that any stock key faces: on whole keys by 21 bits among 100 holders, and on keys on parts already among 50 holders. With whole keys the rings of (W) keep below that search for each size in Table 1, but they are not built.
2. *Callers count runs and keys.* No step of the protocol checks (M1) and (M2). It is up to the callers themselves to keep the list of holders and the caps on runs, set-ups, key generations and deals. With the factor $`n_{\mathsf{key}}`$ in front of the bracket, the number of key generations and deals multiplies the terms inside it, key-only forgery among them. With the search among challenges for this advantage, at $`Q = 2^{128}`$ and depth $`2^{64}`$, the static bound is $`2^{-12.6}`$ at $`n_{\mathsf{key}} = 2^{20}`$, $`2^{-2.6}`$ at $`2^{30}`$ and void from $`2^{33}`$ on, which (M2) admits among 100 at a cap of $`2^{27}`$ for a holder. At depth $`2^{40}`$ the first two are $`2^{-36.5}`$ and $`2^{-26.5}`$. The search itself gains nothing from further keys, since each trial hashes the $`\mathsf{tr}`$ of one key.<sup>[computed](../code/calc/terms/frazil_large.py); the search estimated</sup>

**Differences from the model.** The labels are all built on one sponge but enter the proof as independent oracles, and the solvers read their lists in superposition. Both parts program $`\mathsf{G}`$ and the label shift, and they program the labels of step 8 at keys and chain values that open. Part (b) additionally programs $`F`$ and $`H'`$ at the cells of each string of Table 2 that shows, among them the pads and the streams that deal. Were $`F`$ taken instead as a PRF, the terms would count each key of each batch. The theorem addresses the specifications as written. Beyond its reach are streams from AES, a corrupted dealer, cloned or reset state, time and the strong form. Lean checks no more than [the rules](../lean/Quantum/Statement/All.lean) that the lift names.

**Credit.** The device of drawing keys beforehand at their address comes out of [Gyre's adaptive lift](adaptive-quantum-gyre.md#step-4-keys-of-32-bytes), that of writes by blocks out of [the robust forms](robust-seeds-adaptive.md#8-quantum-queries). Putting a name into each call, as a countermeasure to search among many targets, is due to [Hülsing, Rijneveld and Song, 2016](https://eprint.iacr.org/2015/1256). The ledger gives credit for the other rules.
