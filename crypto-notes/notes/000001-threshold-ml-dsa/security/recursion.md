# Security of recursive aggregation: hashing inside a circuit

Below we set out what the aggregates assume beyond ML-DSA, formulate the heuristic on the inner hash as a decidable game with a concrete price, and ask what precomputation can achieve against it. Notation follows [two-layer Moraine](../ideas/aggregate/moraine-two-layer.md) and [its proof](../proofs/aggregate.md), whose results are cited by number.

The signers are untouched by aggregation: each runs stock ML-DSA (FIPS 204 with no modification). For every form considered here, the security proof ends in a forgery under one stock key, as the proof for an unaggregated list of signatures does. The aggregate brings in a proof system, its hashes and, in most forms, a lattice digest, and we refer to this collection as the *machinery*.

When one proof covers all signatures, it can model its hash as a random oracle. A second layer shortens the aggregate considerably, but its circuit must then evaluate the hash of the layer below. That hash has become a fixed function whose queries are invisible to every reduction, and from here the design relies on a heuristic for which no reduction is known.

This heuristic, as usually stated for recursive hash-based proofs, says that the hash behaves like a random oracle. Here the heuristic becomes a game that a challenger can decide. Two layers and an ideal hash make the game's bound exact. The premise placed on the real hash thereby becomes an inequality, and any program that beats it refutes it. In the tree as specified, the bound for an ideal hash extends to depth 0 only. As a result, a program can refute the inequalities of all levels only jointly with the value assigned to depth 0. Note 000012 refers to the usual statement as the [random-oracle heuristic](../../000012-pq-zcash/07-recursion.md#why-the-security-proof-does-not-come-along) and describes its recursive designs as ones that *assume extraction*; the IOU it issues is our [deferred claim](../ideas/aggregate/moraine-two-layer.md). The same note [uses Lean to check](../../000012-pq-zcash/notes/recursion/recursive-build-census.md) that, in the 16 circuits of one recursive design, every wire of a BLAKE3 call is an XOR of bits committed before the first challenge, given a compiled check of the circuit files. The attack of [Khovratovich, Rothblum and Soukhanov, 2025](https://eprint.iacr.org/2025/118) exploits the absence of that property. The check is structural and puts no bound on soundness.

The parameters are sized against these inequalities. We then search for programs that beat them: cheaper ways to evaluate the hash, circuits that steer their own challenges, and strings computed ahead of time. We assume ML-DSA, the lattice problems and the hash functions secure, and model each hash either as a black box or as a fixed circuit.

Here we give the table of premises and the conclusions of four analyses, each written up in a file of its own. Two terms appear throughout. *Category 1* is NIST's key-search level on AES-128, where the small forms are set. *Advice* is a string computed from the hash functions before the keys existed.

## Assumptions of each form

Every premise is placed on a *rung* of the [ladder of assumptions](../ideas/ground/assumptions.md). Descending from the standards, the rungs used here are:

- rung 1: the standards themselves;
- rung 2: the lattice problems of ML-DSA at its own sizes, on which no premise here lies;
- rung 3: MLWE at other distributions or sizes;
- rung 4a: some other studied problem;
- rung 4b: a problem for which no reduction is known.

The premises pile up in this order.

- The core is the unforgeability of ML-DSA itself.
- One proof brings in random oracles, plus a lattice problem when it shows a digest.
- Two layers and the tree bring a game on the inner hash, placed on rung 4b.
- For quantum attackers, all forms other than the flat forms with a digest need a further premise, on the record of oracle queries. At category 1, at depths $`2^{40}`$ and $`2^{64}`$ and for at most 16,128 keys, the flat form and two layers on registered keys can trade that premise for a PRF and [a cap on the steps of classical calls](../proofs/aggregate-quantum.md#8-with-no-free-record), in the two-layer case with a fixed price on each call of the inner hash. With or without that trade, forms with hashed salts also depend on a variant of the game where the salt's hash is queried in superposition, and this variant is not known to reduce tightly to the game.

The *core* of each form is the unforgeability of one ML-DSA-65 key under the real SHAKE, on rung 1. We price it at 181.0 bits, on the scale of [Table 1](../proofs/aggregate.md#9-concrete-security) of the two-layer proof. A plain list pays it once for each of the $`U`$ honest keys. (The [half-aggregate](../proofs/aggregate-limits.md#6-the-exact-half-aggregate) and the [lattice aggregate](../ideas/aggregate/lattice-aggregate.md) rest on arguments of a different shape.) The machinery has up to four premises.

- **Random oracles** (rung 1). $`H_{\mathrm{out}}`$, $`H_{\mathrm{mat}}`$ and $`H_{\mathrm{salt}}`$ are SHA-512 with distinct labels, and none of them is evaluated inside any circuit. In each form the outer proof's error enters once. The error becomes 1 after $`2^{128.5}`$ queries in the small forms and after $`2^{192.5}`$ in the large ones. Sampling of the oracles happens once the attacker's program is fixed, so any work on them before that is counted as queries.
- **A lattice instance**, behind which the digest's trapdoor is hidden. The instance is either MLWE at rank 16 (rung 3, two game hops, 297.0 bits) or ring-LWE at degree 4,096 (rung 4a, one hop, 297.0 bits, or 382.2 at the flat forms' prime), as priced in [the table of instances](margins.md#instances). For the flat forms and two layers on registered keys, the quantum case uses the instance [in its plain form](../proofs/aggregate-quantum.md#5-the-distinguishers). In those forms, forgers and inner players use a quantum-secure PRF, each adding at most one term. With 1,024 keys and a 64-byte key, these PRF terms are priced well above the level of each form, [with a shown digest](../proofs/aggregate-quantum.md#6-forms-that-show-a-digest) and [with no free record](../proofs/aggregate-quantum.md#8-with-no-free-record).<sup>[estimated](../code/calc/aggregate/quantum-terms.py)</sup> The distinguishers of those forms record all calls and need no PRF. Against a tester that holds the record, a PRF key would have to exceed roughly 420 bits at category 3.<sup>[estimated](../proofs/aggregate.md#8-quantum-attackers)</sup> The form by Theorem G2, the tree and unregistered keys need the instance with samples queried in superposition, and their private functions are left unpriced.
- **A game on the inner hash** (rung 4b). It is one of two: the inner game, whose bound is 218 bits for an ideal hash and a player given no advice on it, or the tree game.
- **A free record** (rung 4b), only against quantum attackers. An extracting reduction needs the database of a compressed oracle in hand. For the flat forms and two layers on registered keys, the cost of it falls on the distinguishers. We assume that the database is of no use to a forger holding it in any search on SHAKE, and that the inner game loses none of its hardness when the database is present. At category 1 with up to 16,128 keys and depths $`2^{40}`$ and $`2^{64}`$, both premises can give way to a cap of $`2^{54}`$ steps on classical calls, measured on one clock. For two layers, the replacement works if an inner call costs $`2^{19}`$ gates at depth $`2^8`$, advice is priced at known attacks and programs have no memory read by address ([premise (I)](../proofs/aggregate-quantum.md#2-model-prices-and-premises)). The bounds for forms that show a digest and those with a free record also take [the premise (P)](../proofs/aggregate-quantum.md#2-model-prices-and-premises), on how an attacker pays for hash calls. At depth $`2^{40}`$ the large forms that show a digest match a list only if the forger may read classical memory in superposition, and [on plain circuits](../proofs/aggregate-quantum.md#6-forms-that-show-a-digest) the proof gives up 6 to 11 bits. The form by Theorem G2, the tree and unregistered keys assume that no problem gets easier for programs handed the record at no cost.

| Form | Forgery under one key (core, 1) | Lattice instance | Game on $`H_{\mathrm{in}}`$ (4b) | Who holds the record | Machinery: classical; quantum | Precomputation tolerated | Evidence |
|-|-|-|-|-|-|-|-|
| flat | $`U`$: 10, 28 | none | none | the forger | 1; 4b | advice | [Lean](../proofs/aggregate.md#4-one-proof) |
| flat with a digest | $`U`$: 10, 28 | ring (4a), $`U`$: 10, 28 | none | the distinguisher | 4a; 4a | advice | [Lean](../proofs/aggregate.md#4-one-proof) |
| registered flat | $`U`$: 10, 28 | ring (4a), $`U`$: 10, 28 | none | the distinguisher | 4a; 4a | advice | [Lean](../proofs/aggregate.md#10-what-lean-covers), for an identifier that the verifier derived; [proof](../proofs/aggregate-callers.md#4-the-registered-flat-form) for a trusted source |
| two layers, module digest | $`U`$: 10, 28 | module (3), $`2U`$: 11, 29 | inner, $`U`$: 10, 28 | all reductions | 4b; 4b | advice off the table; counted work | [Lean](../proofs/aggregate.md#5-two-layers) |
| the same by Theorem G2 | $`\Gamma\varrho U`$: 10.0, 28.1 | module (3), $`2\Gamma`$: 17.0, 17.1 | inner, on sets, $`\Gamma`$: 16.0, 16.1 | all reductions | 4b; 4b | as the row above | [Lean](recursion-inner-game.md#planting-at-a-random-set-of-addresses) |
| two layers, ring digest | $`U`$: 10, 28 | ring (4a), $`U`$: 10, 28 | inner, $`U`$: 10, 28 | all reductions | 4b; 4b | as the module form | [Lean](../proofs/aggregate.md#10-what-lean-covers) |
| two layers, digest shown | $`U`$: 10, 28 | ring (4a), $`U`$: 10, 28 | inner, $`U`$: 10, 28 | all but the forger | 4b; 4b | as the module form | [Lean](../proofs/aggregate.md#10-what-lean-covers) |
| tree of depth $`J`$ | $`U`$: 10, 28 | ring (4a), $`U`$: 10, 28 | tree, $`U`$: 10, 28 | all reductions | 4b; 4b | as the module form, with the tree game assumed to tolerate it | [Lean](../proofs/aggregate-tree.md#7-what-lean-covers-and-what-stays-outside), given tests on the circuits' lists, for a game that differs from the proof's in both directions |
| unregistered keys | $`WU`$: 20, 38 | ring (4a), $`W`$: 10, 10 | inner, by position, $`W`$: 10, 10 | all reductions | 4b; 4b | counted work | [Lean](../proofs/aggregate.md#7-unregistered-keys) on a drawn table, with calls of the salt hash not counted |

**Table 1.** Premises of each form. Each cell gives the factor by which the premise is paid, followed by its loss in bits at $`2^{10}`$ keys and at $`2^{28}`$ keys. A plain list has $`U`$: 10, 28 in the first column and nothing elsewhere. The Evidence column is for classical attackers and assumes the game. Lean's bounds on the built forms are for the hedged signer, and those of the flat form with no digest and of two layers on the module digest also for the deterministic one, if the caller takes strings of the pure form alone ([section 10](../proofs/aggregate.md#10-what-lean-covers) of the main proofs).

The second form of [Theorem 2](../proofs/aggregate.md#4-one-proof), in which the distinguisher's record is charged to the bits its instance has to spare, analyses the flat forms with a digest. As the instance's $`2^{64}`$ samples make up a single table, read by a circuit in every layer, the instance is used in its [plain form](../proofs/aggregate-quantum.md#5-the-distinguishers). The first form of Theorem 2 has no party holding a record and incurs the outer error $`U`$ times.

For the flat form without a digest, the analysis uses [a narrower heuristic](../proofs/aggregate-flat-forms.md#1-what-the-database-costs). Its forger is charged in gates for the record, which must not help a search on SHAKE.

The rate at which [Theorem G2](recursion-inner-game.md#planting-at-a-random-set-of-addresses) is applied is $`\varrho = 1/(16W)`$, with $`W = 4{,}032`$. In the row for unregistered keys, $`W = 1{,}008`$.

The precomputation column concerns classical attackers and comes from [Table 1 of those proofs](../proofs/aggregate-precomputation.md). Its entries are to be read as follows:

- *advice* is any string of at most roughly $`2^{93}`$ bits;
- *off the table* means that the string is computed without reading $`H_{\mathrm{mat}}`$;
- *counted work* is $`2^{182}`$ calls, or slightly more, made before the keys exist.

With the large forms included, these figures hold for at most $`2^{28}`$ keys and a category-1 target, and they apply the ideal-hash bound to every inner game. At many keys the target for unregistered keys is six bits looser. Relative to the target of a plain list, their $`2^{182}`$ would be $`2^{176}`$. The bounds against advice also multiply their terms by [a factor of about 2](../proofs/aggregate-precomputation.md#4-extraction-under-a-name), one more bit than Table 1 shows, or by 1.08 with drawn salts; counted work keeps a factor of 1.

Further premises underlie the precomputation figures:

- Every premise is assumed to apply to programs holding advice on an independent oracle.
- A new key's hash carries roughly 256 bits of entropy (rung 4b), an assumption made by the bounds against advice and by the figures for counted work.
- A forger gains from advance work only in its search for key seeds. All the figures assume this heuristic.
- With registered keys, counted work additionally assumes that a key's address is no help in that search.
- The entry for the flat forms comes from a reduction that extracts and plants no trapdoor.
- Assuming SHA-512's block cipher is ideal, the entries for the flat forms at each number of keys, for two layers and for unregistered keys hold [on its blocks](../proofs/aggregate-blocks.md#1-results), whereas the one for the tree assumes whole inputs.<sup>proof</sup> In that case, hashed salts under advice need a game that gives out the salts first, a uniform compression function, and the 256 bits of entropy in the first 56 bytes of a key's hash. Were held keys [hashed in one pass](precomputation.md#known-advice-strings), the step to blocks would break down.

The ladder leaves out two kinds of trust. One is trust in the key list:

- Forms with registration trust the list's identifier, and all forms trust that the verifier takes [the list in force](../proofs/aggregate-stores.md#3-groups-and-terms).
- A drawn salt has to be uniform and stay hidden until the list is fixed. If it is [hedged](../proofs/aggregate-stores.md#5-a-hedged-salt), the classical bound for hashed salts still holds under a bad source, in the forms that claim it.
- Unregistered keys trust that the strings behind the constant table were chosen without search.

The other is each form's trust that its circuits, tables and verifier match the specifications wherever [Lean](../proofs/aggregate.md#10-what-lean-covers) does not prove this.

### Reducing the assumptions

The changes listed here bring a form closer to the standards.

- **Dropping the second layer.** The form is then one proof, on rung 1 against classical attackers, though it needs [more bytes](../ideas/aggregate/aggregate.md#two-layer-moraine-and-comparison-of-the-forms).
- **Showing a digest.** This takes the record out of the forger's hands. In the one-proof form it eliminates the only premise on rung 4b and introduces a lattice instance. The module digest would shift that instance from rung 4a to rung 3.
- **Sending the signatures in the clear.** In a two-layer form this gets rid of the lattice instance, and the game is paid once.<sup>[sketch](recursion-inner-game.md#lower-bound-on-the-factor)</sup> If only hash calls are counted, the outer circuit built for four inner proofs still has room for 1,024 signers.<sup>[estimated](../code/calc/aggregate/ladder.py)</sup>

Whether planting is at a random set or by cuckoo hashing ([a sketch](recursion-inner-game.md#planting-at-a-random-set-of-addresses)), the rung does not change. When many keys are registered, planting at a random set reduces the factors on hops and on the game but increases the factor on forgers. Cuckoo hashing cuts the factor on forgers when keys are unregistered. No parameter choice alters the game itself, and altering it needs a different inner argument. One candidate is a [batch argument from LWE](recursion-inner-game.md#somewhere-extractable-arguments-from-lwe), whose concrete sizes are unknown.

## The inner game

The testable part of the usual heuristic is the inner game, which no known method proves. Even if the premise grants the attacker one hash call per gate, it attains category 1 for $`2^{28}`$ keys ([Table G4](recursion-inner-game.md#salt-length-and-capacity)).<sup>[estimated](../code/calc/security/recursion-salt.py)</sup> For quantum attackers this figure rests on [a formula that is in part a sketch](recursion-inner-game.md#the-premise). The form near category 3 needs [a costlier premise](recursion-inner-game.md#the-premise), and besides it either a cap on advice or the terms of known attacks.

A second proof pays a wider form of the game not once for each key but about $`eW`$ times, where $`W`$ is the number of signers in an inner proof, and its forgers lose a factor of up to $`e`$. At the lower rate of Table 1 the game is paid about $`17W`$ times and the forgers lose 0.09 bit.<sup>[computed](../code/calc/terms/quantum_moulin.py)</sup> [The inner-game file](recursion-inner-game.md) contains the analysis.

## The tree game and its depth

The premise consists of one inequality at each level, relating two testable games. When the salts are drawn and shown first, sound folding and standard knowledge soundness imply it. No theorem establishes it for a fixed hash.

Program size compounds from level to level, and this keeps the bound to a handful of levels. Take each level to multiply a program's gates by 37.3, and its quantum gates and their depth by 3. At 16,384 keys the bound then meets category 1 to the default cap of 7 levels in a cost model stricter than the inner premise's: circuits with no memory read by address, calls granted at half their cost, and advice limited to the terms of known attacks.<sup>[estimated](recursion-tree.md#the-paid-reading)</sup> At that growth, the errors of the inner premise leave the bound short of that cap. The proved terms for advice, applied by analogy to folds and middle levels, take it to depth 7, but only under three conditions. The first is [a slack of 0.7 bit](recursion-tree.md#parameter-choices-depth-cap-and-salt-length), which presupposes circuits with no memory read by address and growth paid at that slack. The second is a program text that stays fixed in size. The third is at most 16,384 honest keys, the largest number that [callers of the verifier](../code/aggregate/verify/README.md#obligations-of-the-caller) may list over the life of all lists of this form. [The tree file](recursion-tree.md) works through the analysis.

## Known counterexamples to Fiat-Shamir

We examined whether any of the known counterexamples to Fiat-Shamir applies to our proofs. The examination does not cover the flat forms. It also sets aside the attacks of [Brzuska, Hubáček and Kalsta, 2026](https://link.springer.com/chapter/10.1007/978-3-032-26731-3_17) and [Kalsta, 2026](https://aaltodoc.aalto.fi/bitstreams/4c5af52f-1769-480b-bc40-3f8765c9d27e/download), whose first step is to solve an equation involving the hash that we [assume to be hard](recursion-fiat-shamir.md#premises-on-the-hash-functions). Of the constructions it does cover, none applies to the two-layer, tree or unregistered forms, which is not the same as establishing soundness.<sup>sketch</sup> They fail to apply since circuits are constants, the one uncommitted part is a short map whose wiring is fixed, and all the rest is bound before the challenge that reads it.

Several features that the attacks use do appear, and for two of them the argument has no support beyond the premises on the hashes:

- inner and middle circuits evaluate the very permutation that draws their challenges;
- Merkle trees are all that binds the opened rows.

The analysis appears in [the Fiat-Shamir file](recursion-fiat-shamir.md).

## Precomputation

Should tree calls lack a name and opened rows go unhashed, a proof falls to stored collisions. A one-time search of $`2^{143}`$ calls yields roughly 2,000 such collisions, which forge every subsequent statement of one fast system over four inner proofs, at a mean of under $`2^{27}`$ further calls each.<sup>[sketch](precomputation.md#position-dependent-hashing-in-the-outer-trees); [model](../code/calc/security/recursion-open-late-outer.py)</sup> In a model with 18-bit digests, 12 of 12 forgeries were accepted. With the name in tree calls, the control forgery was rejected.

Including a hash of the statement and keys in each outer call, and a salt in each inner chain, eliminates these strings at negligible cost. With both in place, for two layers with registered keys and classical attackers, a proof against advice covers every step except the hop to the planted table. In the inner game, that proof relies on an ideal hash.

Held keys are hashed twice in the flat forms, because collisions stored with $`2^{267}`$ calls would break a single pass.<sup>sketch; [on values, with a model at 24 bits and a prime of 13 bits](../code/calc/security/recursion-late-keys.py)</sup> [The precomputation file](precomputation.md) gives the analysis.

## Unregistered keys

No name reaches the constant table, and every other component is reached by one. Counted precomputation is tolerated up to $`2^{182}`$ calls. Against unbounded advice, however, a forging string exists. One such string is 57 bytes, obtained from $`2^{448}`$ trials. Another is 0.3 GB, obtained from $`2^{300}`$ calls of a permutation.<sup>computed: [the table's row](../code/calc/security/recursion-table-row.py), [the routes](../code/calc/security/recursion-routes.py)</sup> The attack itself is [a sketch](precomputation.md#the-constant-table), played in [a model](../code/calc/security/recursion-table-row.py) that is given the second preimage.

[A table hashed from the key list](../ideas/aggregate/unregistered-keys.md#deriving-the-table-from-the-key-list) would be no older than the keys, but a separate table would be needed per list. It has no specification. [Theorem 6.2](../proofs/aggregate-precomputation.md#6-name-salt-and-table-from-the-key-list) bounds this form, in which the name and the salt are also hashed from the list, for classical attackers, up to $`2^{93}`$ bits of advice, on round errors for its inner game that are a sketch. It takes that game on many tables, and pays the lattice instance $`2 n_b`$ times for each key, for $`n_b`$ batches of tables with one trapdoor each. For the analysis, see [the precomputation file](precomputation.md#unregistered-keys).
