# Moraine: aggregating ML-DSA signatures with a succinct proof

This page follows on from the designs in the [tour](../../tour.md). The question it takes up is how many stock ML-DSA-65 signatures can be exchanged for one short proof that all of them verify, and what each way of achieving that assumes.

In [BLS](../ground/yardsticks.md), any party can merge a thousand signatures into one of 96 bytes. ML-DSA-65 signatures cannot be combined. The fallback is to [list them](../chain/vote-lists.md), with each signer adding 3,309 bytes. A two-thirds quorum among 1,024 validators on a chain is 683 votes, and a list of those votes fills 2,260 kB. Moraine leaves the signers as they are. Each one signs under an individual *stock* key, meaning a key used with FIPS 204 as published, with no changes. Afterwards an aggregator puts one proof in place of all the signatures, and that proof shows that each of them passes the FIPS 204 verifier.

*Flat Moraine* puts all the signatures under one proof. With it, the 683 votes occupy 93.6 kB.<sup>[measured](../../benchmarks/designs/moraine-flat.md)</sup> [Two-layer Moraine](moraine-two-layer.md) stacks one short proof on a few long ones. Its size for the same votes is 60.9 kB, and for 10,923 votes on distinct messages it is 78 kB. These sizes are for NIST category 1, defined by the cost of key search on AES-128. FIPS 204 assigns ML-DSA-65 to category 3, which matches the cost of key search on AES-192. At that level an aggregate [needs approximately twice as many bytes](#parameters-at-category-3).

Each form's assumptions come in two parts: those underlying the signatures themselves, and those the proof brings in. A part stands on one of these rungs:

- rung 1: the standards themselves;
- rung 2: the lattice problems behind ML-DSA-65;
- rung 3: MLWE with other distributions or sizes;
- rung 4a: some other problem that has been studied;
- rung 4b: an assumption for which no reduction is known.

| Flat Moraine | |
|-|-|
| Setting | one stock key per signer; an untrusted aggregator; the attacker corrupts keys at any time and adds keys of its own with no proof of possession |
| Verifier and key | stock keys and signers; a new verifier holds every key and message and checks one proof |
| Assumptions | signatures: stock unforgeability (rung 1); proof: the proof's hash, SHA-512, as a random oracle (rung 1 against classical attackers; the quantum bound adds a heuristic) |
| Rounds | one: each signer sends its stock signature to the aggregator |
| Bytes | 93.6 kB for 683 signers of 1,024 at category 1; checked in 5.9 ms, proved in 3.6 s on 8 threads |
| After a lie | the aggregator drops bad signatures |
| State | none at signers and aggregator; a verifier keeps the list in force |

Lean proves flat Moraine's bound against classical attackers with the circuit in scope and no assumption made about it ([`Flat.bound`](../../lean/Aggregate/Flat/Main.lean#L22 "Aggregate.Flat.bound")). For callers that accept messages in the pure form of FIPS 204, the bound reduces to the unforgeability of the standard's Algorithms 1 to 3, for hedged or deterministic signing ([`Flat.pureBound`](../../lean/Aggregate/Flat/Proof/Pure.lean "Aggregate.Flat.pureBound")). These theorems model honest key generation and signing with fixed bounds on their loops ([guide](../../lean/GUIDE.md#moraine-the-aggregates)). The quantum bound is also proved ([`Flat.readers`](../../lean/Aggregate/Readers/Main.lean#L96 "Aggregate.Flat.readers")). Its forgers, however, hold a database of the attacker's hash queries and their gates go uncounted. Interpreting the quantum bound as a security level requires a heuristic, or else a cap on steps together with a PRF, as described [below](#flat-moraine). This form comes with a [specification](../../specs/moraine-flat.md) and an [implementation](../../code/aggregate/). [Refinement proofs](../../lean/TIES.md) extend the classical bound down to its portable verifier, meaning the default build, which uses neither vector nor carry-less instructions, taking the crate's two table files to be the tables in Lean.

The proof in Moraine is a *hash-based succinct proof*. In such a proof, a prover in possession of a witness convinces a verifier that a statement is true. The proof is a great deal shorter than the witness, and the challenge of each round is computed with a hash. At its simplest:

- the keys and messages form the statement;
- the signatures form the witness;
- the FIPS 204 verifier, expressed as a circuit, is the relation between the two.

A proof system is *sound* when false statements are rejected. It has an *extractor* when the witness can be obtained from a successful prover.

The main difference among the forms below lies in how each shows that the proof introduces no weakness. They can be sorted by where the signature's hash is evaluated and by how a security reduction gets hold of a forged signature.

## Where the signature's hash is evaluated

A BLS verifier hashes the message and nothing more, and that is the property that lets BLS signatures add. ML-DSA is different. Its verifier recomputes the high bits $`\mathbf{w}_1`$ of the signer's commitment and hashes them with the message. The result is a hash input that changes with the signature, 768 bytes of which are these bits.

Suppose a verifier calls SHAKE as a black box and skips one such input. It then has no way to tell which message that signer's challenge came from, and the signer can be framed for a different message. Every input has to be delivered to the verifier and hashed by it. For a black-box aggregate that comes to roughly 767 bytes per signer named in it. The argument requires private nonces, classical calls, an aggregator with no secret, and messages fixed before these signatures are made, which may depend on earlier blocks and must be new to a deterministic signer.<sup>Lean: [messages fixed ahead](../../lean/LowerBounds/Aggregate/Main.lean "size65"), [after a history](../../lean/LowerBounds/Aggregate/History/Main.lean "size65_history"), [deterministic after a history](../../lean/LowerBounds/Aggregate/Lasting/Main.lean "size65_lasting")</sup> The same omitted query also puts a cost on [signing in one round](../walls/rounds.md). The full argument is given on [the page on bounds](../walls/aggregation-bounds.md).

A hash call that the final verifier recomputes is *exposed*, and one that a circuit evaluates is *internal* (Figure 1).

- An exposed call may be modelled as a random oracle, but its input must be sent to the verifier.
- An internal call contributes no bytes, but it is a fixed function that no reduction can observe or program.

The [half-aggregate](obstacles.md#half-aggregation-with-a-succinct-proof) is the one form to keep SHAKE exposed. It sends the 768 bytes of each signer's $`\mathbf{w}_1`$ and proves only the rest of the check, the ring equations. All our other forms put [SHAKE inside the circuit](proving-mldsa.md), and their reductions lead back to the unforgeability of ML-DSA with the real SHAKE, an assumption that every user of the standard already makes.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/aggregate-boundary-dark.svg">
  <img src="../../figures/aggregate-boundary.svg" width="640" alt="ML-DSA verification three times, with the part that a proof covers: nothing for a list, the ring equations for a half-aggregate, and SHAKE too for a full aggregate. The verifier gets 3,309 bytes, 768 bytes or nothing for each signer.">
</picture>

**Figure 1.** How much of the FIPS 204 check falls under the proof decides what must be sent for each signer, and all signers share one proof. In the middle panel is the half-aggregate in its exact form, which proves the FIPS 204 test itself, including the hint. A dark disc marks the hash.

## Extracting the forged signature

The attacker in the *aggregate unforgeability* game is allowed to:

- choose key lists;
- add keys of its own without proof of possession;
- corrupt keys at any time;
- run the aggregator.

A win is an accepting check on a message under an honest, uncorrupted key that never signed it.

The statement "each of these keys has a valid signature on its message" is never false. For each key and message, the verifier accepts many strings, whether or not anyone has computed one. No forgery follows from soundness by itself. The reduction is required to output a forgery, and it can do so only with the signature itself in hand. We know of four ways to get it.

- Oracle queries. The prover hashes its witness into a Merkle tree to commit to it, and the verifier recomputes some paths through the tree. That hash, if exposed, lets the reduction answer the oracle itself, log each call the prover makes and read the witness off the log.
- Rewinding. The reduction runs the prover again with other challenges and then solves for the witness. Lattice commitments lend themselves to this. In the [lattice aggregate](lattice-aggregate.md) rewinding gives up about half the bits and covers only classical attackers.
- A trapdoor digest. Part of the statement is an [extractable digest](extractable-digest.md), a lattice hash of all the signatures. Its public matrices can be replaced by matrices with a trapdoor that opens one signer's input, and the change cannot be detected. A true statement then gives a valid signature, and soundness suffices.
- Layer-by-layer extraction. Recursion has one proof verify others. The reduction extracts from the layers successively, under a heuristic, and loses more the deeper the recursion goes.

## Flat Moraine

Flat Moraine is the most conservative form, and its extraction works through oracle queries. The verifier holds the keys and messages, and a single proof takes the signatures as its witness. Because no circuit evaluates the hash that the proof itself uses, that hash is modelled as a random oracle.

Throughout, $`U`$ denotes the number of honest keys. The reduction is [straight-line](../ground/proof-recipe.md). It guesses the target among the $`U`$ honest keys, runs the attacker a single time with no rewinding, and reads the forged signature off its log. The resulting bound is the following (theorem [`flatBound`](../../lean/Aggregate/Statement/Module.lean)):<sup>[Lean](../../lean/Aggregate/Main.lean)</sup>

```math
\mathsf{Adv} \le \varepsilon_{\mathrm{ext}} + \sum_{u} \mathsf{Adv}^{\mathrm{uf}}_u .
```

In this bound, $`\mathsf{Adv}^{\mathrm{uf}}_u`$ is the probability of a forgery under stock key $`u`$, and a plain list is bounded by the same sum. The term $`\varepsilon_{\mathrm{ext}}`$ is the probability that a proof passes while the extractor fails. With $`Q_h`$ hash calls, the form as [specified](../../specs/moraine-flat.md) has $`\varepsilon_{\mathrm{ext}}`$ of roughly $`Q_h 2^{-142} + Q_h^2 2^{-257}`$. The first term accounts for a lucky pass in one of the proof's rounds, and the second for a collision in its Merkle trees. The full bound, circuit included, is a theorem.<sup>[Lean](../../lean/Aggregate/Flat/Main.lean#L22 "Aggregate.Flat.bound")</sup> [Drake et al., 2025](https://eprint.iacr.org/2025/055) prove a theorem of the same form (Theorem 2) for synchronized signatures, in which a key signs once per time slot.

Since no lattice assumption is added, against classical attackers the signatures and the proof both rely on rung 1. SHA-512 is used to build the oracle because an oracle from Keccak would [share its permutation](../../proofs/aggregate-flat-forms.md#2-the-proofs-hash-beside-shake) with SHAKE, the function evaluated in the circuit.

The quantum case is harder. A [quantum attacker](../methods/quantum.md) makes its oracle queries in superposition, and since copying a query would disturb it, the reduction is unable to keep a log. In place of the log, a *compressed oracle* ([Zhandry, 2019](https://eprint.iacr.org/2018/276)) keeps a database of the queries, held in superposition and measured once at the end. The reduction has to simulate this database, with every layer of parallel queries touching the entire database. As a result, the *forger* (the program that the reduction builds against ML-DSA) is much larger than the attacker it runs.

When the attacker's classical calls on the proof's first tree are made within at most $`2^{54}`$ steps, as under NIST's depth caps of $`2^{40}`$ and $`2^{64}`$, the forger's depth is bounded. With a PRF from SHA-512, the security level at 1,024 keys then stays 12 bits above key search on AES-128.<sup>[estimated](../../proofs/aggregate-quantum.md#8-with-no-free-record)</sup> Absent such a cap, a program with the forger's size and depth could search the full set of ML-DSA's challenges. In that case we cannot assume that every such program fails, and the quantum bound relies on a [heuristic](../../proofs/aggregate-quantum.md#7-the-free-record), namely that the compressed oracle's database gives no help to a search on SHAKE. Even granting this heuristic, at category 3 the bound is 33 bits below a plain list's bound, for attackers of depth $`2^{40}`$, the smallest of NIST's caps on the running time of a quantum attack.<sup>[estimated](../../proofs/aggregate-quantum.md#7-the-free-record)</sup> We are not aware of any attack within this gap.

A trapdoor digest allows extraction with no database. If the statement shows an extractable digest of the signatures, the forger's only work is to decode the target's signature from the digest with the trapdoor. The approach is the established one of encrypting the witness alongside the proof ([Ganesh et al., 2023](https://eprint.iacr.org/2022/1618), section 1), limited to a single signature. It depends on an LWE assumption, which hides the trapdoor.

Because a trapdoor opens only one key's input, the reduction must still guess the target. A simple argument incurs the proof's soundness error once per key (theorem [`flatDigest`](../../lean/Aggregate/Statement.lean)). A finer argument counts only the runs in which the extractor succeeds, and so pays one extraction error in total in place of these terms. Counting these runs falls to the LWE adversary, which has to run the extractor and check whether it succeeded. The forger itself only decodes ([`paidOnce`](../../lean/Aggregate/Statement/Faithful.lean) and [`unread`](../../lean/Aggregate/Statement/Shown.lean)).<sup>[Lean](../../lean/Aggregate/Main.lean), classical</sup> Hence only the LWE instance bears the cost of extraction, and that instance has bits to spare.

There are [two forms](extractable-digest.md) of the digest:

- the *ring digest* is defined over a large ring and relies on ring-LWE (rung 4a, a studied problem other than MLWE), with [one set of parameters](extractable-digest.md#number-of-key-columns-and-the-ring-variant) for the flat forms and another for two layers;
- the *module digest* is defined over a module of ML-DSA's degree and relies on MLWE (rung 3).

A second change, independent of the first, is *registration*. The matrix $`\mathbf{A}`$ of each key is expanded a single time, and a commitment is made to the complete list. In place of the keys, the verifier keeps a 64-byte *identifier* of the list, and every proof opens the commitment. [Khaburzaniya et al., 2022](https://eprint.iacr.org/2021/1048) (section 5) take the same approach for hash-based signatures, using a Merkle root of the keys. The verifier has to trust that the identifier belongs to the intended list. Our registered flat form supports only a single message, which all signers sign.

Table 1 lists the two forms of flat Moraine that carry a digest. Both use the ring digest.

| Variant | What changes | What it gives | What it costs at 683 signers |
|-|-|-|-|
| Flat Moraine with a digest | the statement shows the digest | a forger with no database | 25 kB more, 2.1 ms more of checking, and an LWE assumption |
| registered flat | the proof also opens the [registered list](moraine-two-layer.md) | the verifier holds a 64-byte identifier and no key | 93 kB more than flat Moraine with a digest, one message only, and trust in the identifier |

**Table 1.** Flat Moraine with a digest, for the quorum of 683 of 1,024 keys, at category 1. The first row uses the parameters that favour size over proving time.<sup>[measured](../../benchmarks/designs/agg-flat-digest.md)</sup> The digest accounts for 15 kB of the 25.

Using the module digest instead, flat Moraine with a digest would rely on rung 3 and would be 185 kB or larger.<sup>[computed](../../code/calc/aggregate/overview.py)</sup>

A digest can also be carried by the half-aggregate, in which case SHAKE stays an oracle. Doing this has two drawbacks. First, a signer's entry satisfies norm bounds looser than those FIPS 204 sets, so it [need not be a valid signature](../../code/experiments/attacks-moraine/tests/flat.rs), and the assumption behind the signatures moves to rung 2. Second, the half-aggregate's keys must not be used by any form that puts SHAKE in a circuit, because its security proof requires SHAKE as an oracle.

## Two-layer Moraine and comparison of the forms

A second layer reduces the size by a third. In [two-layer Moraine](moraine-two-layer.md) a short outer proof verifies up to four long inner proofs, produced independently of one another. Evaluated by the outer circuit, the hash of the inner proofs is internal, and a reduction can extract from nothing except the outer proof. Its extraction runs on oracle queries and arrives at the inner statements. Each inner statement includes a digest of its signatures, and the trapdoor decodes the target's signature from that digest. Two-layer Moraine works with registered keys and the module digest.

Four related forms are treated on other pages:

- A form for [unregistered keys](unregistered-keys.md) has no registration. The keys are again among the verifier's inputs, and the reduction must guess which entry of the list is the target's, at a loss of ten more bits.
- Stacking more layers makes the design a [tree](merging.md), whose proofs are merged level after level.
- The [lattice aggregate](lattice-aggregate.md) is one proof whose last step uses a lattice commitment in place of Merkle trees. Extraction is by rewinding, and the bounds concern classical attackers exclusively.
- [Plain recursion](merging.md) verifies proofs inside proofs, uses no digest, and extracts layer after layer.

Three columns of Table 2 capture how the forms differ:

- what the verifier holds (keys or an identifier);
- how the signature is extracted (by oracle queries, through a digest, or both);
- how many times objects produced independently can be merged into one.

| Form | Verifier holds | Extraction | Merges | Proof's assumptions | Messages | kB | Check, ms | Proving, s |
|-|-|-|-|-|-|-|-|-|
| plain list | keys | the signature is there | by growing | none | many | 2,260 | 20, or 3.4 on vector kernels | none |
| flat Moraine | keys | queries | no | 1 | many | 93.6 | 5.9 | 3.6 |
| flat, digest | keys | digest | no | 4a | many | 118 | 8.0 | 3.8 |
| registered flat | identifier | digest | no | 4a | one | 212 | 1.9 | 1.9 |
| two-layer Moraine | identifier | queries, then digest | once | 4b | many | 60.9 | 0.78 | 3.6 |
| BLS, 96 B and a bitmap | keys | algebra | any order | classical | one | 0.2 | 1.6 | none |
| BLS, 48 B | keys | algebra | any order | classical | many | 0.05 | 169 | none |

**Table 2.** The quorum of 683 signers of 1,024 keys. Messages says whether signers may sign distinct messages; the list and the flat rows were timed on one message. Checks ran on one core, ours built for AVX-512 and those of the list and BLS for AVX2. Provers ran on 8 threads.<sup>measured: [flat](../../benchmarks/designs/moraine-flat.md), [digest](../../benchmarks/designs/agg-flat-digest.md), [registered](../../benchmarks/designs/agg-flat-registered.md), [two layers](../../benchmarks/designs/moraine-two-layer.md), [list](../../benchmarks/designs/list-certificate.md), [BLS](../../benchmarks/designs/bls-aggregate.md)</sup>

Two remarks on security apply to the table.

- The rungs are those listed above and in the [map's key](../../map.md). In each ML-DSA row the signatures rest on stock unforgeability (rung 1). The column "Proof's assumptions" gives the rung of everything else, against classical attackers. Two-layer Moraine is on rung 4b because it needs an assumption on a hash inside a circuit, with no known reduction. BLS is marked classical, since a quantum attacker solves its problems.
- The proofs target category 1: a cheating prover passes any one round with probability at most $`2^{-142}`$, and collisions of the 256-bit digests take about $`2^{128}`$ hash calls.

As among the threshold signers on the [frontier](../across/frontier.md), among forms with a bound against quantum attackers the smallest rest on assumptions farthest from ML-DSA.

- A shown digest tightens the bound and adds bytes.
- A registered list removes the keys from the check and adds more bytes.
- A second layer removes these bytes and adds two heuristics: one on a hash inside a circuit, and the heuristic on the compressed oracle's database, which is needed again because the reduction extracts through oracle queries, now from the outer proof.

The sizes and times in Table 2 depend on the following settings. Figures below without a mark are measured as in that table.

- Messages are not counted. The two-layer row has one inner proof; with four inner proofs it takes 75 kB on one message.
- Checks are warm. The fixed tables that define the circuits are loaded in advance, which takes 0.14 s for two layers, and keys are expanded in advance. Starting from key bytes, the list takes 36 ms in AWS-LC.
- Our checks use vector instructions. On one message the portable two-layer verifier takes 30 ms, and 3.6 ms with the processor's carry-less multiplication. Above 1,024 keys the 30 ms become 36 with one inner proof and 63 with four, so in portable code a list is checked faster up to about 1,200 signers, or about 2,000 where four inner proofs are used.<sup>[computed](../../code/calc/aggregate/overview.py) from measured checks</sup>
- The list and BLS are timed with simpler code. The list is checked by portable code on expanded keys. With vector kernels, using AVX-512 and eight signatures at a time, [our crate for lists](../../code/aggregate/list/README.md) checks the list in 3.4 ms on expanded keys, or 12 ms from key bytes.<sup>[measured](../../benchmarks/designs/list-certificate.md)</sup> That is 5 µs a signature, the time of [note 000003](../../../000003-fast-mlkem-mldsa/README.md#implementation-and-performance)'s verifier with a precomputed key on a core of the same kind. Most of the gain over 20 ms comes from vector code and from prefetching the next key, less from hashing eight signatures at once. This is faster than the checks of flat Moraine (5.9 ms, or 4.3 with the faster settings) and of flat Moraine with a digest (8.0 ms), so at 683 signers these forms save bytes but not time. BLS is timed with the scalar code of the blst library; vector code is reported to be four times faster on the pairings of a verification ([VROOM](https://eprint.iacr.org/2026/393)).
- Faster settings trade size for time. Used in the last proof, they add 5 to 8 kB to two-layer Moraine, which then proves in 1.0 s. They halve the proving time of the two flat forms whose verifier holds the keys, which grow to 101 and 123 kB; the first then checks in 4.3 ms.
- The flat forms whose verifier holds the keys are limited to 1,024 keys. The registered form opens its commitment [differently](outer-proof.md#opening-the-commitment), with [scalar folds](../../proofs/aggregate-rounds.md#13-the-flat-forms-with-scalar-folds) and challenges from a 192-bit field, and grows to 365 kB at 10,923 signers.

## Parameters at category 3

ML-DSA-65 is at NIST category 3, the cost of key search on AES-192, while the forms in Tables 1 and 2 are at category 1. With 142 bits a round and 256-bit digests, the proof is weaker than the signatures it replaces.

The right baseline is a plain list, whose security also drops by $`\log_2 U`$ bits across $`U`$ keys. With 1,024 keys a list still has 171 of ML-DSA-65's 181 bits, counted on the classical core-SVP scale, which is the customary conservative measure of the cost of lattice reduction.<sup>[estimated](../../security/margins.md)</sup>

Rounds of 203 to 206 bits each, together with Merkle digests of 384 bits, put an aggregate level with the list against classical attackers. The same is true for two layers if strings precomputed on the inner hash are capped, or are charged what known attacks cost.<sup>[estimated](../../proofs/aggregate.md#9-concrete-security)</sup> Flat Moraine with a digest also has a Lean proof of the digest's bound at this level, with the circuit included.<sup>[Lean](../../lean/Aggregate/Flat3/Main.lean)</sup>

For quantum attackers, the forms that carry a digest are level with the list at NIST's smallest depth limit, and at depth $`2^{64}`$ they stay above key search on AES-192. Both claims depend on [two premises](../../proofs/aggregate-quantum.md#2-model-prices-and-premises), that the attacker is charged for every pass over a SHA-512 block and that this hash under a secret key is a PRF. The first claim also assumes a forger that reads classical memory in superposition. On plain circuits the proof drops 6 to 11 bits at that smallest limit and ends up below key search on AES-192 there. With two layers, both claims further rely on a random salt, on the heuristic concerning the compressed oracle's database, on calls to the inner hash being charged nearly their full cost, and on an [inner game](moraine-two-layer.md#the-inner-game), on the soundness of the inner proofs, in which the challenger answers reads of the matrices planted in the digest.<sup>proof for [shown digests](../../proofs/aggregate-quantum.md#6-forms-that-show-a-digest) and [two layers](../../proofs/aggregate-quantum.md#7-the-free-record); levels [estimated](../../proofs/aggregate-quantum.md#1-results)</sup> Table 3 lists the growth in size.

| Form | Factor | At category 3 |
|-|-|-|
| flat, digest | 2.0 | uses the opening of the registered flat form |
| registered flat | 1.7 | |
| two-layer Moraine, [near category 3](moraine-two-layer.md#variants-and-neighbours) | 2.3 | one inner proof of up to 1,008 signers, and a shown ring digest |
| the same | about 3.4 | a shown module digest in its place |

**Table 3.** Size at category 3 divided by size at category 1.<sup>[computed](../../code/calc/aggregate/overview.py)</sup>

## Aggregates as threshold signatures

Consider a committee that registers its keys with weights, all keys distinct (and, in forms with a digest by address, registered at distinct [addresses](extractable-digest.md#key-addresses-and-the-security-bound)), and a verifier that accepts an aggregate on one message whenever the signers' total weight reaches $`T`$. The result is a *silent threshold signature* in the manner of [Garg et al., 2024](https://eprint.iacr.org/2023/567) and [Das et al., 2023](https://eprint.iacr.org/2023/598). Das et al. also describe this generic construction, a succinct proof over signatures of weight $`T`$ (sections 1 and 6).

The identifier of the registered list is used as the group key. If the setup is derived by hashing the list, any party can recompute that identifier. There is no distributed key generation, the number of signatures is unbounded, and each signer sends a single message. Signing and aggregation are stateless from one signature to the next. Records are kept, however, by the party that admits keys, by the source of identifiers and by the verifiers. The claims about who occupies an index and which list is in force [depend on these stores](../../proofs/aggregate-stores.md). Because invalid signatures are filtered out, an honest aggregator in the flat forms and in two layers on registered keys finishes, except in rare events, once honest signers of a single message have reached weight $`T`$ within the form's limits. The proof treats classical attackers and relies on a hypothesis about the provers, one that testing supports.<sup>[proof](../../proofs/aggregate-callers.md#5-progress)</sup>

If the combined weight of the corrupt parties and of the honest parties who signed is below $`T`$, an accepted aggregate lists an honest key that never signed, and so it is a forgery in the threshold game [TS-UF-1](../ground/definitions.md), for one committee with unit weights.<sup>[proof](../../proofs/aggregate-callers.md#2-the-threshold-reading); [Lean](../../proofs/aggregate-flat-forms.md#4-an-aggregate-as-a-threshold-signature) in that game for a verifier that holds the keys, with either no salt or a hashed salt</sup>

A key used with several lists or thresholds must sign, first in each message, a 64-byte hash of the committee's group and term ([below](#limitations-common-to-all-forms)), the list, its weights and the threshold, under a FIPS 204 context that the key uses for nothing else from key generation on, in the pure and in the pre-hashed form; failing that, its vote is counted in each of the lists.<sup>[measured](../../code/experiments/attacks-moraine/tests/callers.rs) on two layers and two flat forms</sup>

- A signer derives the hash from the list and threshold it approves.
- The verifier writes the hash into the message itself, and takes no text from the aggregator.
- A verifier that holds the keys computes the hash from them. In the registered forms it also confirms that the hash matches the trusted record of the identifier.
- A verifier without the keys reads the identifier, hash and threshold all from that one record, plus the weights in the registered flat form.
- The record names the application that it serves, and all parties of an application encode lists, weights and thresholds in one one-to-one code, under a context that no other application shares.<sup>[measured](../../code/experiments/attacks-moraine/tests/records.rs) on two layers</sup>

Together with [a few more rules for callers](../../proofs/aggregate-callers.md#6-what-each-rule-is-for), these rules attain TS-UF-1 with weights and across many lists, up to collisions of 64-byte hashes. [TS-UF-4](../ground/definitions.md), the strongest level of that game, is attained under three further conditions. The message must also contain the signer set, in a field of fixed length after the hash, no signer may approve a set that leaves it out, and the verifier must check that the set equals the returned indices. At both levels the signed hash also names the level and the code of this field, and it holds the list in its order.<sup>[proof](../../proofs/aggregate-callers.md#2-the-threshold-reading)</sup> Lean proves the core of this claim for classical attackers and a single aggregate form in use. The proof covers weights, many lists and applications, and keys that also sign other work. The theorem states that if a verifier counts an honest index that gave no approval, the result is a forgery of the aggregate or a collision ([`Callers.unforgeable`](../../lean/Aggregate/Callers/Main.lean "Aggregate.Callers.unforgeable")). A verifier holding only a trusted record incurs the extraction error an additional time, provided the relation binds size, indices and weights to the list ([`recorded`](../../lean/Aggregate/Callers/Main.lean "Aggregate.Callers.recorded")). The claim is composed with the bounds of flat Moraine [without](../../lean/Aggregate/Callers/Main.lean "Aggregate.Callers.onFlat") and [with](../../lean/Aggregate/Callers/Main.lean "Aggregate.Callers.onDigest") a digest, and of [two layers](../../lean/Aggregate/Callers/Main.lean "Aggregate.Callers.onLayers") on the module digest, with drawn or hashed salts and also for a record alone. Three extensions are proved with pen and paper: to the levels of the threshold game, to several forms in use simultaneously, and to quantum attackers.

Viewed as a threshold signature, the aggregate does not offer an off-the-shelf verifier or a short signature, the two properties that the rest of this note aims for.

## Limitations common to all forms

- One fault in a circuit, a table or the verifier makes forgery possible under every key in one stroke. If the slot circuit lacks one line, or the flat verifier lacks one test, forgeries go through for all 1,024 keys of a list. A false table that the two-layer loader accepts has the same effect. The inputs to each attack are all public.<sup>measured: circuit [1](../../code/experiments/attacks-moraine/variants/flat-gap-1.out), [2](../../code/experiments/attacks-moraine/variants/flat-gap-3.out), [verifier](../../code/experiments/attacks-moraine/variants/flat-tables-1.out), [table](../../code/experiments/attacks-moraine/variants/term-list-verifier.out)</sup> A list trusts a far smaller program.
- The hash functions are older than the keys, so an attacker may have spent years precomputing on them and storing the results. The theorems charge precomputation as calls. When precomputation is unlimited, the stored results (*advice*) give forgeries for [unregistered keys](unregistered-keys.md) and for the [lattice aggregate](lattice-aggregate.md#assumptions-limitations-and-variants).<sup>sketch, with [a model that grants the string](../../code/calc/security/recursion-table-row.py) for unregistered keys</sup> Our forms do have bounds for ideal hashes and under two heuristics for keys. The flat forms, the registered one included, have [a classical bound](../../security/precomputation.md#countermeasures) against advice no longer than about $`2^{94}`$ bits, where SHA-512 is modelled block by block. For two layers on registered keys, the bound is against advice computed without reading the matrices of the digest.<sup>proof: [flat](../../proofs/aggregate-blocks.md#1-results), [two layers](../../proofs/aggregate-precomputation.md)</sup>
- BLS keeps a wide lead in size: 96 bytes, or 48, to two-layer Moraine's 60.9 kB. Proving takes up to several seconds on many cores. Until the count of signers passes about 18, a list is shorter than two-layer Moraine.
- Aggregates are not unique. Key and message determine a BLS signature, so it can be used as a [random seed](../seeds/seeds.md). Many proofs exist for one set of signatures, which rules an aggregate out as a seed. In eleven cases, runs turned up two accepted objects on one statement.<sup>[measured](../../code/experiments/attacks-aggregates)</sup>
- A check confirms a signature on a string, and that is all it confirms. As with a list, a string signed for another application counts anywhere its bytes fit: a key that signs any string under the context delivers a certificate without approval.<sup>[measured](../../code/experiments/attacks-moraine/tests/callers.rs)</sup>
- Signatures meet at a prover. A flat prover needs all the signatures that its proof covers, and a signature that arrives late forces a new proof.
- Lists and identifiers never expire. Standard keys lack forward security. If $`T`$ keys of a past committee are corrupted later, they can still sign under its list, as they can [for plain lists](../chain/committees-and-clients.md#long-range-attacks). For this reason each committee bears its group's name and a term. Both enter the signed hash and the record, and a signer approves a message only if its epoch lies in the term. Every verifier keeps a floor, serves no term beneath it and stops while it has none. At or above the floor it takes the highest term whose range holds the message's epoch, and refuses if there is none. Only its clock, its chain or the source raises the floor, and no restore sets it back.<sup>[proof](../../proofs/aggregate-stores.md#3-groups-and-terms)</sup> A verifier checking a past term, or starting from an old record, counts every key corrupted up to the time of its check.
- Every string of the correct length is accepted as a public key. For some strings signing requires no secret, for instance a key whose $`\mathbf{t}_1`$ is all zero bits or all one bits. An index that has such a key is treated as corrupt. No call refuses such a key. Hence a list must contain no placeholder, intake and whoever takes a list with its keys must refuse a [blank key](../../specs/definitions.md#blank-keys), one in which more than 96 coefficients of $`\mathbf{t}_1`$ are 0 or 1023, and each read of a stored key is tested against one chained digest of the store, with a failed test stopping the step. Without that check, a fault might overwrite a stored key with such bytes, and any party could then vote under an honest name.<sup>[proof](../../proofs/aggregate-stores.md#2-stores); [measured](../../code/experiments/attacks-moraine/tests/filled_line.rs) on four forms</sup>

## Related work

Falcon, another lattice signature, hashes only a short salt with the message. [Aardal et al., 2024](https://eprint.iacr.org/2024/311) exploit this to keep its hash exposed. [Zhang and Zhang, 2026](https://eprint.iacr.org/2026/2936) and [Alloul, 2026](https://eprint.iacr.org/2026/2739) put SHAKE into one proof, a choice that flat Moraine shares. Ethereum's [leanVM](https://github.com/leanEthereum/leanVM) goes another way. It turns to a hash-based signature scheme that is cheap to prove, and merges by straightforward recursion. A comparison of these approaches is on the page on [published aggregation](../published/published-aggregation.md).

Two constructions are related to flat Moraine with a digest.

- In [Hohenberger, Koppula and Waters, 2015](https://eprint.iacr.org/2014/745) (section 1), an aggregate holds a ciphertext encrypting one chosen signature, together with a token that vouches for it.
- [Kalai et al., 2023](https://eprint.iacr.org/2022/1320) (Lemma 3.9) construct one proof about a somewhere-extractable hash of all the witnesses, with a trapdoor that extracts the chosen witness from the hash value.

[Fractal](https://eprint.iacr.org/2019/1076) (section 2.2) has a step much like one in the registered flat form. There the verifier holds the Merkle root of an encoded table, and the proof opens it. Registration has a counterpart in [Nilas](../test-skipped/nilas.md), whose verifiers trust a list of the parties' keys in the same way.

Two problems are open. The first is merging at any depth without a heuristic at these sizes. The second is a simulation of the compressed oracle inexpensive enough that the flat form stays tight at category 3.

More credits appear in [the main proofs](../../proofs/aggregate.md), for the game and quantum extraction, and in [the side results](../../proofs/aggregate-flat-forms.md), for the half-aggregate and the threshold interpretation.

## Scope of the formal proofs

The bounds of flat and two-layer Moraine, as specified and including their rounds and circuits, are proved in Lean against both classical and quantum attackers. They reduce to the unforgeability of FIPS 204's internal functions on all strings $`M'`$, for the hedged signer, which mixes fresh randomness into its nonce. The half-aggregate is the exception: its bound ends at unforgeability under a relaxed check, which that of FIPS 204 does not give. Forms with a digest also rest on Module-LWE or ring-LWE for the digest, and two layers on the game on the inner hash, an assumption on a hash inside a circuit with no known reduction, described in the next paragraph. In two cases, provided the caller accepts only strings of the pure form, the classical bound additionally ends at the standard's Algorithms 1 to 3, on pairs of context and message and for hedged or deterministic signing. The two cases are flat Moraine with no digest ([model](../../lean/Aggregate/Flat/Proof/Pure.lean "Aggregate.Flat.pureBound"), [code](../../lean/ties/Refine/Flat/OnDemand.lean "Refine.Flat.pureBound")) and, under the hypotheses of the next paragraph, two layers on the module digest ([model](../../lean/Aggregate/Built/Proof/Pure.lean "Aggregate.Built.pureBound")). For the registered flat form, the bound assumes that the verifier computed the identifier itself. [One step on paper](../../proofs/aggregate-callers.md#4-the-registered-flat-form) extends the bound to an identifier obtained from a source trusted to have registered the intended list. The classical bounds of the flat forms and of two layers on the module digest apply also to their portable verifiers. This holds on condition that the code loads the same circuit tables as the models ([flat](../../lean/ties/Refine/Flat/Main.lean), [flat at category 3](../../lean/ties/Refine/Flat203/Main.lean), [registered flat](../../lean/ties/Refine/FlatRegistered/Main.lean), [two layers](../../lean/ties/Refine/Aggregate/Main.lean)). They cover the default builds alone, and so neither the builds with the processor's carry-less multiplication, nor the module that schedules the verifiers' jobs, nor the vector builds, for which there are tests ([two layers](../../code/aggregate/api/tests/systems.rs), [flat](../../code/aggregate/flat-verify/tests/vectors.rs)).

When there are two layers, the reduction to the game on the inner hash works for any circuit. Taking as premises tests of the circuits' tables, distinct proof-system keys and a registration that runs ExpandA, Lean shows for the module digest that a win of this game at the built circuit amounts to a collision, a false fold or an accepted inner proof of a false statement among calls of the inner hash ([`Built.onCalls`](../../lean/Aggregate/Built/Proof/OnCalls.lean "Aggregate.Built.onCalls")). The rarity of this event on the fixed hash is an assumption; the tests are premises of the theorem. A program runs these tests, and Lean's kernel checks them form by form through [four scripts](../../lean/BOUNDS.md#premises-that-a-program-tests).

Outside Lean are the step from real hashes to oracles, the provers' code, and any proof that honest two-layer aggregates pass ([the list](../../proofs/aggregate.md#10-what-lean-covers)).

The reductions are expensive. The extractor calls a list decoder whose [cap](../../proofs/aggregate.md#5-two-layers) ranges from $`2^{86}`$ to $`2^{106}`$ gates depending on the form, at [2<sup>15</sup> gates per field product](../../proofs/aggregate-rounds.md#6-theorem-1-and-its-proof), and the margins charge this cap in any row that accounts for it. [Planting the digest's 2<sup>64</sup> matrices](../../proofs/aggregate-costs.md#2-a-reduction-at-most-doubles-the-attacker) runs to as many as $`2^{94.2}`$ gates. Quantum forgers and distinguishers read this table either from memory in superposition or [by a circuit](../../proofs/aggregate-quantum.md#4-three-circuits). With two layers, the inner player [leaves these reads to its challenger](../../proofs/aggregate-quantum.md#2-model-prices-and-premises). Against classical attackers, Lean [counts the steps](../../lean/Aggregate/Counted/Main.lean) of the whole flat forms whose verifier holds the keys and of two layers. For two layers, the count excludes the public work of registration and two stages of the inner player. Signing, the check and the decoder enter these counts with costs worked out by hand. Lean gives no step count for quantum attackers. Its bounds for them hold at [named quantum reductions](../../lean/Aggregate/Readers/Main.lean), which take LWE with samples read in superposition as a standalone assumption. At $`2^{64}`$ queries in as many layers, a named forger holding the database or exact keyed functions is more expensive than a search on ML-DSA-65's challenges ([coverage](../../security/coverage.md#table-1-main-designs), note (g)).

[Theorems and proofs](../../proofs/aggregate.md), [side results on one proof](../../proofs/aggregate-flat-forms.md), the [Lean statement](../../lean/Aggregate/Statement.lean), specifications for the [flat](../../specs/moraine-flat.md), [registered flat](../../specs/moraine-flat-registered.md) and [two-layer](../../specs/moraine-two-layer.md) forms, and the [code](../../code/aggregate/).
