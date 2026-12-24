# Two-layer Moraine

Two-layer Moraine recursively aggregates ML-DSA signatures in their unaltered FIPS 204 form. An aggregate of 10,923 signatures occupies 78 kB, and a verifier checks it in a millisecond or so. Its starting points are [aggregation](aggregate.md) and [the extractable digest](extractable-digest.md).

[Flat Moraine](aggregate.md) proves in one proof that all the signatures verify, and this comes with three costs. One prover must hold all of them, the verifier reads all the keys, and the large circuit makes for a long proof. With two layers, several provers each write an *inner proof* over part of the signatures. An inner proof is quick to generate but long. An aggregator follows with one *outer proof* that the inner proofs verify, and this short proof is the sole thing to reach the verifier (Figure 1).

The difficulty shows up in the security proof. A reduction can extract the inner proofs from the outer one but not the signatures underlying them, and without a signature it cannot break ML-DSA. To fill that gap, each inner statement is extended with a *digest* of its signatures. The security proof plants a trapdoor at one honest key, and that trapdoor decodes the digest to the key's signature. The reduction performs one extraction, from the outer proof, and one decoding, from a digest.

| | |
|-|-|
| Setting | any $`T`$ of up to 16,128 registered keys sign, each its own message, with stock (unmodified FIPS 204) ML-DSA; the attacker adds keys and corrupts any key at any time |
| Verifier and key | new code; holds the messages and a 64-byte identifier $`\mathsf{id}`$ of the registered list |
| Assumption for the signatures | unforgeability of stock ML-DSA (the standards) |
| Assumptions for the aggregation | random oracles; MLWE at rank 16 (ML-DSA's lattice problems at other sizes); two assumptions with [no known reduction](../ground/assumptions.md) (other premises), set out below; NIST category 1, below ML-DSA-65's category 3 |
| Rounds, state | signers do not interact and keep no state; the registrar and the verifiers keep records |
| Bytes | 60.9 kB at 683 of 1,024 keys, checked in 0.73 ms on one message with vector code; 77.9 kB at 10,923 of 16,128 |
| Invalid signatures | a prover checks each signature and drops a bad one |

[Lean](../../lean/Aggregate/Built/Main.lean) proves the reduction to a game on the inner proofs and, with tests on the circuits' tables taken as given, [what a win of that game shows](../../lean/Aggregate/Built/Proof/OnCalls.lean "Aggregate.Built.onCalls"). A [refinement proof](../../lean/ties/Refine/Aggregate/Main.lean) shows that the classical bound holds for the code of the verifier's portable build ([what Lean covers](../../proofs/aggregate.md#10-what-lean-covers)). The design comes with a [specification](../../specs/moraine-two-layer.md) and [code](../../code/aggregate/), and it has been [measured](../../benchmarks/designs/moraine-two-layer.md).

The [proof system](../../specs/aggregate-proof-system.md) and the [variants](../../specs/two-layer-variants.md) each have a dedicated specification. For the proofs, see [the section on two layers](../../proofs/aggregate.md#5-two-layers) and [the round errors](../../proofs/aggregate-rounds.md), and for the Lean statement, [Statement.lean](../../lean/Aggregate/Built/Statement.lean).

## Proof size

In a hash-based proof, the prover fills a large table with a circuit's execution trace, encodes it with a redundant code and commits to it with a Merkle tree. The verifier reads a handful of its rows. Merkle paths and opened rows make up the bulk of the proof, and their size grows with the logarithm of what the prover commits to and with the row width. Shrinking the circuit shortens the proof.

Counting SHAKE, the verification of one signature fills a slot of about 8,000 words of 64 bits ([proving ML-DSA](proving-mldsa.md)). A table of 1,024 slots, sized for up to 960 signatures and their digest, is $`2^{23}`$ words.<sup>[computed](../../code/calc/aggregate/overview.py)</sup> The circuit that verifies that table's inner proof is one eighth the size, at $`2^{20}`$ words. Its work is dominated by 10,000 calls to a Keccak permutation cut down to 12 rounds, the same permutation that the inner proofs hash with.

For 683 signers under the [fast parameters](#performance), an outer-proof parameter set that favours shorter proving time over smaller proofs, the two-layer aggregate is 68 kB, compared with 101 kB for a flat proof of the same signers.<sup>measured: [flat](../../benchmarks/designs/moraine-flat.md), [two layers](../../benchmarks/designs/moraine-two-layer.md)</sup> On top of that, the smaller circuit frees prover time for two costly ways to save bytes. Codes with more redundancy get by with fewer opened rows, and a proof of work in each round makes good the soundness that short challenges, drawn from a 128-bit field, lack. Using [these parameters](outer-proof.md), the aggregate for 683 signers shrinks to 60.9 kB and a flat proof for the same signers to 94 kB. For 10,923 signers out of 16,128 keys, spread over four inner proofs, the aggregate is 77.9 kB.<sup>[measured](../../benchmarks/designs/moraine-two-layer.md)</sup>

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/aggregate-two-layers-dark.svg">
  <img src="../../figures/aggregate-two-layers.svg" width="640" alt="Signatures go into four long inner proofs, each of which states a digest. One short outer proof verifies them. The reduction extracts the digests from the outer proof and decodes one signature.">
</picture>

**Figure 1.** The provers build the inner proofs first and the outer proof after them. The reduction retraces these steps backwards, extracting before it decodes. Sizes refer to the largest case, 10,923 signers of 16,128 keys.

## Two hashes

An extractor obtains a prover's witness from the queries that the prover makes to a random oracle. The outer circuit, however, can verify an inner proof only by recomputing the Merkle paths and challenges of that proof, and the code of the hash that produced them ends up inside it. There is no code for a random oracle. No succinct argument covers all computations that query it ([Barbara, Chiesa and Guan, 2024](https://eprint.iacr.org/2024/728)). As a consequence, a hash evaluated inside a circuit is not an oracle. The prover computes it in private, and the queries made to it are hidden from view. [Valiant, 2008](https://doi.org/10.1007/978-3-540-78524-8_1) (section 1.3) came up against this at the first level of recursion.

We use two hashes to get around this. The outer proof is built with the *outer hash* $`H_{\mathrm{out}}`$. No circuit ever computes this hash, and our model treats it as a random oracle. Constructed from SHA-512, it [has nothing in common](../../proofs/aggregate-flat-forms.md#2-the-proofs-hash-beside-shake) with the Keccak in the circuits. The calls to it for trees and rounds are each keyed by a hash of the statement and of $`\mathsf{id}`$, the identifier of the list, so that precomputation done for one statement is useless for any other.

The inner proofs are built with the *inner hash* $`H_{\mathrm{in}}`$. This hash is a sponge over the 12-round Keccak permutation with 448-bit outputs, and it is treated throughout as a concrete function, one that the outer circuit evaluates. [Belling, Soleimanian and Bégassat, 2023](https://eprint.iacr.org/2022/1072) (section 5.5) split the roles identically and describe the proof for their instantiation as heuristic.

Extraction from the outer proof therefore recovers each inner statement along with its accepted proof, and no signature. All we can ask of the inner proof is soundness, and because the statement that valid signatures exist is [always true](aggregate.md#extracting-the-forged-signature), a merely sound proof supplies the reduction with nothing to forge with. To fill this gap, each inner statement specifies a digest $`\mathsf{D}_i`$ of its signatures, and the inner proof establishes that the digest is correct.

The digest is a sum of the signatures' digits under matrices that the oracle $`H_{\mathrm{mat}}`$ derives from the [address](extractable-digest.md#key-addresses-and-the-security-bound) of each key. In the security proof, a trapdoor is built into the matrices at one key's address. When the statement is true, decoding $`\mathsf{D}_i`$ with the trapdoor produces a valid signature of that key. In the *module digest*, which is the form measured here, the matrices are over modules and the trapdoor is hidden by MLWE at rank 16. A ring form is one of the variants described later.

## The protocol

### Registration

Registration of a list of keys is a one-off step, open to all and needing no secret. It expands each key, maps the key's address to the digest's matrices by hashing with $`H_{\mathrm{mat}}`$, and commits to everything under $`H_{\mathrm{in}}`$. $`\mathsf{id}`$, the hash of this commitment, is all the verifier holds, and the keys are never in its possession. Like the indexer of Fractal ([Chiesa, Ojha and Spooner, 2020](https://eprint.iacr.org/2019/1076), section 2.2), the step asks for no proof of possession. Another effect of the step is that $`H_{\mathrm{mat}}`$, which the reduction programs, appears in no circuit.

### Salt

A 443-bit salt is fed to $`H_{\mathrm{in}}`$ once the keys are fixed. For an ideal hash and classical calls, precomputation on this hash (say, a false proof found by years of work) is useful only at the salts it was prepared for, and through stored inner states of the sponge that a later call may happen to reach ([advice](unregistered-keys.md)). [A run](../../code/experiments/attacks-moraine/variants/inner-salt.out) with 64-bit digests pits precomputation against an unsalted variant. The salt is *drawn* at random by a trusted registrar, or else it is *hashed* from the list. A hashed salt lets each holder of the list recompute $`\mathsf{id}`$. A registrar can hedge a drawn salt by hashing fresh bytes in with the list. The bytes are erased after use. Bytes that are uniform and never seen keep the claims for drawn salts in force, and with bytes that are seen, repeated or chosen, the classical bound for hashed salts is what survives. The crates do not form this hash. The caller does, and a registrar that picks the salt itself voids the proof all the same.<sup>[proof](../../proofs/aggregate-stores.md#5-a-hedged-salt)</sup>

### Inner proof

A long list is split into up to four blocks of 4,032 keys. Each block has a commitment, and the block commitments all sit under one root. A prover works on up to 4,032 signatures, all from the same block. Its statement specifies the block's commitment, a bitmap marking which keys signed, a hash of their messages and the digest. The inner proof proves that, under the committed key, each signature passes FIPS 204's verifier, and that the digits of the signatures sum to the digest.

### Outer proof

An aggregator's input is between one and four inner proofs. Two or more may cover the same block, and the sets of signers in them may overlap. The outer circuit walks a Merkle path to the commitment of each block and runs the verifier of each inner proof.

The last step of the inner verifier evaluates large public tables, [read as polynomials](proving-mldsa.md#proof-system-background), at random points: five values on the six tables that describe the fixed circuits, and one on the table of messages. Computed inside a circuit, these evaluations cost too much. Instead, the circuit accepts each value as a *deferred claim* and folds all the claims into one with a sumcheck, a short protocol that reduces a sum over a table to one evaluation. The sumcheck's messages come from the aggregator and its challenges from $`H_{\mathrm{in}}`$. The folded claim is left for the final verifier to test, as in accumulation ([Bünz, Chiesa, Mishra and Spooner, 2020](https://eprint.iacr.org/2020/499)), and the circuit reads no message.

### Verification

The verifier's inputs are the list's header (commitment, salt, size and any weights), the messages, the bitmaps, the folded claim and the outer proof. It works through the following steps.

1. Test the header against $`\mathsf{id}`$ and the bitmaps against the size of the list.
2. Hash each inner proof's messages. These hashes went into the transcripts of the inner proofs and the fold before any of their challenges.
3. Verify the outer proof under $`H_{\mathrm{out}}`$.
4. Test the folded claim using the raw messages and a closed form for the six fixed tables.
5. Return the (index, message) pairs.

## Security

### The inner game

For the inner proofs, plain soundness makes a poor assumption, because no challenger can test it: under honest matrices we expect [almost every digest to have a witness](extractable-digest.md#worst-case-noise-bound). The *inner game* asks instead for soundness in a setting in which a trapdoor can decide it.

1. A player designates a key's address. The challenger plants a trapdoor in the matrices at that address and reveals it.
2. The player chooses key lists and gets a fresh salt at each request, also for a list that it has named before, drawn as a registrar would draw it. The player then submits a witness for the outer circuit: inner proofs with statements and digests, and the fold of their claims.
3. The player wins if the witness is accepted, the folded claim is true, and the digest that covers the address does not decode to a valid signature.

The game has no hidden key. The trapdoor is there only to decide whether the player has won, so it may be revealed. One decoding and one ML-DSA verification settle the game.

A win cannot happen unless one of three events occurs: a collision in $`H_{\mathrm{in}}`$, a fold that accepts a false claim, or the acceptance of an inner proof of a false statement. At the built circuit the event falls among calls chained from the salt of a registered list, for classical and for quantum players.<sup>[Lean](../../lean/Aggregate/Built/Proof/OnCalls.lean "Aggregate.Built.onCalls"), given distinct *system keys* (the hashes that name each proof system's tables and parameters), the tests on the tables and a registration that runs ExpandA</sup> With an ideal hash, distinct proof-system keys and $`Q`$ calls (the challenger's among them), the probability is at most $`Q 2^{-218} + 161 Q^2 2^{-449}`$.<sup>[proof](../../proofs/aggregate.md#6-what-the-inner-game-asks); [Lean](../../lean/Aggregate/Built/Main.lean#L21 "Aggregate.Built.idealHash") for the same event among classical calls of a uniform function, given distinct system keys and a test on the tables; no theorem passes from the fixed hash to a uniform function</sup> Calls to a sponge can also collide when they start at an arbitrary state, so this bound is evidence only for calls chained from a salted start. The same form of bound covers the win of a classical player without advice under a uniform permutation independent of SHAKE.<sup>[proof](../../security/recursion-inner-game.md#bounds-for-an-ideal-hash)</sup> For the actual sponge we [assume](../../proofs/aggregate.md#6-what-the-inner-game-asks) much the same bound on a win, and add a term for advice (precomputation on the fixed hash). This heuristic underlies recursive hash-based proofs. Here its use is limited to one level of recursion and to soundness.

### The reduction

The event to bound is a check that accepts a message which one of $`U`$ honest keys never signed. The argument runs through a chain of games (Figure 2).

- The reduction extracts the outer witness (the inner proofs and their digests). If extraction fails, the extraction error is charged once, independently of which key is the victim.
- Next it guesses the victim $`u`$ and switches to a world where the matrices at $`u`$'s address come with a trapdoor from the outset. Under MLWE the switch cannot be detected.
- In that world it decodes the digest covering $`u`$. If the result is a valid signature, that is a forgery against ML-DSA under $`u`$'s key. Any other result wins the inner game.

The bound is the sum of four terms, one each for extraction, MLWE, forgery and the inner game:<sup>Lean: [for any circuit](../../lean/Aggregate/Built/Main.lean "Aggregate.Built.saltsOnRequest"); [for the built one](../../lean/Aggregate/Built/Proof/OnCalls.lean "Aggregate.Built.onCalls"), with the event above as the last term</sup>

```math
\mathsf{Adv} \le \varepsilon_{\mathrm{ext}} + \sum_{u} \left( 2\mathsf{Adv}^{\mathrm{mlwe}} + \mathsf{Adv}^{\mathrm{uf}}_u + \mathsf{Adv}^{\mathrm{in}} \right) .
```

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/aggregate-games-dark.svg">
  <img src="../../figures/aggregate-games.svg" width="640" alt="The proof as a chain of games: extract once, plant the trapdoor at one key, decode, and end in a forgery or in a win of the inner game.">
</picture>

**Figure 2.** In each reduction the attacker is run once. Only the last box appeals to a property of the inner hash or the inner proof.

### Concrete security

The level is governed by the first term. For an attacker making $`Q_h`$ calls to the outer hash it equals $`Q_h 2^{-142} + Q_h^2 2^{-257}`$, which combines the soundness error of one [round](../../proofs/aggregate-rounds.md) of the outer proof with collisions among 256-bit Merkle digests.<sup>[proof](../../proofs/aggregate.md#appendix-a-extraction-from-a-compiled-proof)</sup> The bit levels given here presume that an attacker's advantage increases with its work. By that premise, about $`2^{128}`$ calls break the first term. A [plain list](../chain/vote-lists.md) of 1,024 keys, a certificate made of the standard signatures themselves, is by contrast at 171 bits. The signature term matches that of the list, and the MLWE instance reaches 297 bits. Both are measured on the classical core-SVP scale.<sup>[estimated](../../security/margins.md)</sup>

The inner proof targets a higher level, 218 bits per round, because its term is paid once for each key, by a reduction that also replays all the work of the honest parties. The cost of heavy machinery is [counted twice](../across/margins.md): once in the reduction's running time and once in the margin. Over all terms, this replay leaves a fixed error of about $`2^{-50}`$ for up to $`2^{17}`$ keys, and under $`2^{-82}`$ more for each honest key, against classical attackers at $`2^{64}`$ signatures and checks with an aggregate for each check.<sup>[computed](../../proofs/aggregate-costs.md#4-the-part-that-honest-work-sets) at estimated unit prices</sup>

### Quantum attackers

The proof never rewinds, and the trapdoor is in place before the attacker starts. For a salt drawn by the registrar, these two facts keep the same steps valid against [quantum queries](../methods/quantum.md) to the oracles.<sup>[proof](../../proofs/aggregate.md#8-quantum-attackers)</sup> A salt hashed from the list calls instead for a variant of the inner game in which the player may query the salt's hash in superposition, and we are not aware of any tight reduction of that variant to the inner game above.

For quantum queries, a [compressed oracle](aggregate.md), which keeps a database of the queries held in superposition and measured once at the end, stands in for the log of queries that the classical extractor reads. The MLWE distinguishers, the forger and the inner player all run with its database. The distinguishers account for its cost and need only plain MLWE. For the forger and the inner player, the concrete bound [takes as given](../../proofs/aggregate-quantum.md#7-the-free-record) a *free record*, by which we mean that the database is of no help to any search on SHAKE, and that programs getting it at no cost find the inner game no easier. The bound also takes for granted that each pass the attacker makes over a block of SHA-512 is charged to it, and that the game's challenger answers reads of the planted matrices. The free record is the second assumption here for which no reduction is known. With a drawn salt, and with the terms for the reductions' private random functions left out, the level comes to 13 to 15 bits above key search on AES-128.<sup>[estimated](../../security/margins.md)</sup> If the free record is dropped and classical calls run in at most $`2^{54}`$ steps, the bound at depths $`2^{40}`$ and $`2^{64}`$ is still 5 bits above that level at 1,024 keys and within 2 bits of it at 16,128. That result holds only under a stronger premise on the inner game, where a call counts as $`2^{19}`$ gates and depth $`2^8`$ and the game answers reads of the matrices. Counting a call as one gate, or lifting the cap on steps, brings the bound below that level.<sup>[estimated](../../proofs/aggregate-quantum.md#8-with-no-free-record)</sup>

### Lean coverage

Lean proves the bound for the specified scheme, with the hedged internal signer of FIPS 204 running on arbitrary strings $`M'`$. For classical attackers, the module digest and a caller restricted to strings of the pure form, the bound at the built circuit also reaches, under the premises below, Algorithms 1, 2 and 3 of the standard, with hedged or deterministic signing ([`pureBound`](../../lean/Aggregate/Built/Proof/Pure.lean "Aggregate.Built.pureBound")). The reduction to the inner game ignores the circuit. It holds even for toy tables that test no inner proof, on which an attacker holding no signature forges ([`broken`](../../lean/Aggregate/Built/Witness/Broken.lean "Aggregate.Built.broken")). The circuit comes in at the next step, which concludes with the three events above ([`onCalls`](../../lean/Aggregate/Built/Proof/OnCalls.lean "Aggregate.Built.onCalls")). Lean also proves the round errors of both proofs and the faithfulness of the outer circuit in checking inner proofs, on the assumption of distinct system keys, a registration that runs ExpandA, and three tests on the fixed tables of the circuits, which a script submits to Lean's kernel for checking. These tests are a premise of the theorems, and the scripts in lean/run execute them ([premises on tested tables](../../lean/BOUNDS.md#premises-that-a-program-tests)). In these theorems the loops of FIPS 204 halt at bounds of arbitrary size, and a sampler that overruns its bound has no output ([bounds](../../lean/BOUNDS.md#s4)). Like the specification, registration turns away a key whose stream for the digest's matrix runs short, and a uniform stream runs short with chance at most $`2^{-240}`$ ([`rarelyShort`](../../lean/Digest/Main.lean#L20 "Digest.Main.rarelyShort")). A [refinement proof](../../lean/ties/Refine/Aggregate/Proof/OnCalls.lean "Refine.Aggregate.onCalls") lifts the classical bound for the hedged signer to the verifier of the module digest as coded in its portable build (safe Rust, free of vector code), if the tables in the code agree with those of the model.

Lean also [counts the steps](../../lean/Aggregate/Counted/Main.lean) of the classical reductions. Signing, the check and the decoder are costed by hand, and the count omits the public work of registration and the first and last stages of the inner player. The extractor of the outer proof runs a Reed-Solomon list decoder whose field products come to under $`2^{95}`$ gates, or $`2^{98}`$ near category 3, at $`2^{15}`$ gates apiece. Sums, memory and tests of the relation fall outside this count.<sup>Lean: [routine](../../lean/Aggregate/Decoder/Main.lean#L9 "Aggregate.Decoder.written"), [95](../../lean/Aggregate/Decoder/Main.lean#L11 "Aggregate.Decoder.atForms"), [98](../../lean/Aggregate/High/Main.lean#L8 "Aggregate.High.decoded")</sup> The quantum bound is informative at [named quantum reductions](../../lean/Aggregate/Readers/Main.lean#L36 "Aggregate.Built.readers"). These presuppose MLWE with samples read in superposition, an assumption in its own right. Lean is silent on their running times, on the inner game for the real sponge and on the completeness of the provers.

## Performance

Less than a third is added to the size as the signers go from 67 to 10,923. Loading its tables costs the verifier 0.13 to 0.16 s, and after that a check in vector code lasts 0.7 to 1.4 ms. The largest case has four inner proofs of 1.5 s apiece, which four machines can run, and registration is a one-off cost for the list as a whole. A second, faster parameter set for the outer proof spends bytes to save proving time (Table 1).

| | 67 of 100 | 683 of 1,024 | 10,923 of 16,128 |
|-|-|-|-|
| aggregate, kB | 59.5 | 60.9 | 77.9 |
| inner proof, s | 0.17 | 0.43 | 1.5, four times |
| outer proof, s | 2.8 | 3.1 | 4.2 |
| fast parameters: aggregate, kB | 66.9 | 67.9 | 84.3 |
| fast parameters: outer proof, s | 0.50 | 0.55 | 1.5 |
| check, distinct messages, ms | 0.70 | 0.78 | 1.4 |
| check, one message, ms | 0.70 | 0.73 | 0.98 |
| the same, portable build, ms | 28 | 30 | 63 |
| portable build with the carry-less product, ms | 3.5 | 3.6 | 5.6 |
| registration, s | 1.3 | 2.2 | 21 |
| plain list, kB | 222 | 2,260 | 36,146 |
| plain list, check, ms | 1.9 | 20 | 350 |
| plain list on AVX-512 kernels, check, ms | 0.33 | 3.4 | 61 |
| BLS (48 B), check, distinct messages, ms | 17 | 169 | 2,690 |
| BLS (96 B and a bitmap), check, one message, ms | 1.1 | 1.6 | 9.0 |

**Table 1.** The module digest, on a server with AVX-512: provers on 8 threads, and checks on one.<sup>[measured](../../benchmarks/designs/moraine-two-layer.md)</sup> Sizes leave out the messages. Proving times leave out set-up, which runs once: 1.3 to 21 s for the provers' tables of a list, and 4.8 to 6.7 s for an aggregator's circuits.

Except for the two portable rows, our checks run AVX-512 vector code, which lies outside every theorem. The verifier's default build is the portable one, and that is the build the [refinement proof](../../lean/ties/Refine/Aggregate/Main.lean) reaches. A small piece of code, not part of the refinement proof, can swap in the processor's carry-less multiplication instruction, and that is where the row *portable build with the carry-less product* comes from.

The baselines are built for AVX2: portable code checks the [list](../../benchmarks/designs/list-certificate.md) on keys expanded in advance, and the scalar blst library checks [BLS](../../benchmarks/designs/bls-aggregate.md). For BLS, [VROOM](https://eprint.iacr.org/2026/393) reports a fourfold speed-up from vector code. Hashing eight signatures in parallel, a list checker with AVX-512 kernels spends 0.33, 3.4 and 61 ms on 67, 683 and 10,923 signers, using expanded keys and one thread.<sup>[measured](../../benchmarks/designs/list-certificate.md)</sup> It beats the aggregate at 67 signers, and at about 5 µs a signature against a check of about 0.70 ms (Table 1), the two layers overtake it from about 140 signers on, for a list of up to 256 keys.

## Limits

- The identifier is taken on trust, and under a false $`\mathsf{id}`$, keys the attacker selects are accepted.<sup>measured: [callers](../../code/experiments/attacks-moraine/tests/callers.rs), [lists](../../code/experiments/attacks-moraine/tests/callers_lists.rs)</sup> A drawn salt admits no check. It must be uniform, serve one list and come from randomness that stays hidden, also from corruptions, until the list is fixed. An identifier does not expire, so a verifier needs [a rule for the list in force](../../proofs/aggregate-stores.md#3-groups-and-terms) that no restored backup sets back.
- The limits of [all forms](aggregate.md#limitations-common-to-all-forms) apply here. With one fault in a circuit, forgery succeeds under every key.<sup>[measured](../../code/experiments/attacks-moraine/variants/term-list-verifier.out)</sup> These sizes place the scheme at category 1. Compared with the 48 bytes of BLS on distinct messages, the aggregate is 1,240 to 1,620 times as large,<sup>[computed](../../code/calc/aggregate/overview.py)</sup> and it is not unique.
- For two assumptions no reduction is known. One is the inner game for a real sponge, whose rounds also run inside the circuits. No theorem proves it, and [idealized models with advice](../../security/recursion.md) give it partial support. The second is the [free record](../../proofs/aggregate-quantum.md#7-the-free-record). A cap on chains of classical calls can be used in its stead, with a fixed cost attached to each call of the inner hash and a PRF built from SHA-512 ([results](../../proofs/aggregate-quantum.md#1-results)).
- The salt, like the keying of each call of $`H_{\mathrm{out}}`$, is aimed at precomputation on the hashes. The matrices derive from addresses known in advance. For them, the proof reaches [counted work](../../proofs/aggregate-precomputation.md) and stops short of unbounded advice. Against classical attackers, with an ideal inner hash, a maximum of $`2^{28}`$ honest keys and a SHAKE that is almost injective on 256-bit seeds, the bound holds up under [2<sup>184</sup> calls made in advance](../../proofs/aggregate-precomputation.md#counted-work). This figure assumes, as a heuristic, that such work is of use to a forger only in the search for the seeds of keys, including when the forger knows a key's address. If such work is instead counted in full against the lattice problems, the figure is $`2^{116}`$.<sup>[estimated](../../code/calc/security/recursion-advice.py)</sup> No advice string that exploits the gap is known to us.
- No further merging of outer proofs is possible. A circuit that checked an outer proof would evaluate $`H_{\mathrm{out}}`$, and for that reason outer proofs are final ([merging](merging.md)). For a late signature, a new inner proof and a new outer proof are both necessary.
- The 205-byte maximum for a message includes its context string, and aggregators cannot perform the fold without the messages. Under one key, an aggregate holds four messages at most, one in each inner proof.
- If an aggregate represents [a quorum](aggregate.md#aggregates-as-threshold-signatures), a vote counts toward each list containing its key and toward each threshold,<sup>[measured](../../code/experiments/attacks-moraine/tests/callers.rs)</sup> unless the message includes a 64-byte hash of list, weights and threshold, with the list's [group and term](../../proofs/aggregate-stores.md#3-groups-and-terms), under a context put to no other use from the key's generation on. Each signer must form this hash itself, from the list, weights and threshold that it approves, and the verifier must write it into the message itself.
- One process that registers and proves the largest case once reaches a memory peak of 8.9 GB.<sup>[measured](../../benchmarks/designs/moraine-two-layer.md)</sup>

## Variants and neighbours

### Ring digest

The module digest is 82 kB long. With one ring of degree 4,096 the digest is 23 kB, and it assumes ring-LWE, one more studied problem on top of ML-DSA's lattice problems. The digest is part of the outer witness, which the verifier never reads, and the ring digest accordingly trims the aggregate by about 1% or less.<sup>[measured](../../benchmarks/designs/moraine-two-layer.md)</sup> The upshot is that the module digest, whose assumption is closer to ML-DSA's, is almost costless. For the ring digest, Lean proves [the bound on the inner game](../../lean/Aggregate/RingForm/Main.lean "Aggregate.RingForm.onDemand") for the hedged signer, with one ring-LWE term for each key, and, subject to the tests on its tables, [the step to the event](../../lean/Aggregate/RingForm/Proof/OnCalls.lean "Aggregate.RingForm.onCalls"), which adds $`2^{-2800}`$ for each key, and a [second script](../../lean/run/aggregate-kernel-ring.sh) submits those tests to the kernel.

### Shown and hidden digests

Kept in the outer witness, the digests impose nothing on the verifier, and signer sets may overlap. The alternative is a *shown* digest, placed in the outer statement. A ring digest for up to 1,008 signers then adds [2,064 words](../../specs/two-layer-variants.md), or 16.5 kB, on the verifier's side, but the forger decodes it without extraction and does without a compressed-oracle database. The shown form follows [Hohenberger, Koppula and Waters, 2015](https://eprint.iacr.org/2014/745) (section 1). For the choice between showing and hiding, the folklore version, traced to De Santis et al. and Kosba et al., appears in [Ganesh et al., 2023](https://eprint.iacr.org/2022/1618) (sections 1 and 1.2). In their treatment a ciphertext of the witness sent with the proof is decrypted using nothing beyond soundness, whereas a hidden commitment is read off the oracle queries.

### A form near category 3

This form has an error of $`2^{-206}`$ in each round, Merkle digests of 384 bits and a ring digest that is shown. With 683 signers on one message, one outer proof over one inner proof comes to 139 kB, and its check runs in 1.4 ms.<sup>[measured](../../benchmarks/designs/moraine-two-layer.md)</sup> The bound holds for lists of up to 1,024 keys with a drawn salt, on the inner game, and the two MLWE terms give way to one ring-LWE term.<sup>Lean: [bound](../../lean/Aggregate/High/Main.lean), [the inner game on calls](../../lean/Aggregate/High/Proof/OnCalls.lean "Aggregate.High.onCalls")</sup> For quantum attackers Lean gives the bound at [named reductions](../../lean/Aggregate/Readers/Main.lean#L61 "Aggregate.High.readers"), under ring-LWE with samples read in superposition. The record is in the hands of their distinguishers and players, and the forger has an exact keyed function, which at $`2^{96}`$ queries costs more than an attack on ML-DSA-65, or else [any family of functions](../../lean/Aggregate/Readers/Counts/Main.lean#L10 "Aggregate.High.families") at further terms. The quantum figures below are worked out on paper, and they grant the inner player the record for nothing. As before, a script has Lean's kernel check the tests on the tables, and the extractor's list decoder spends under $`2^{98}`$ gates on field products.<sup>Lean: [decoder](../../lean/Aggregate/Decoder/Main.lean#L9 "Aggregate.Decoder.written"), [bound](../../lean/Aggregate/High/Main.lean#L8 "Aggregate.High.decoded")</sup>

In a sixteenth of a plain list's bytes, the form near category 3 [matches the list's level](aggregate.md#parameters-at-category-3) against classical attackers and at quantum depth $`2^{40}`$. At depth $`2^{64}`$ it is 9 to 14 bits below the list's. The quantum figures ([forms that show a digest](../../proofs/aggregate-quantum.md#6-forms-that-show-a-digest)) assume a PRF from SHA-512 in the forger, each pass of SHA-512 paid by the attacker, a forger that reads classical memory in superposition, and an inner game whose challenger serves reads of the planted matrices. On plain circuits the level is 170.6 bits at depth $`2^{40}`$ and 164.9 at $`2^{64}`$, which at depth $`2^{40}`$ is below key search on AES-192. If the inner player pays for the record ([no free record](../../proofs/aggregate-quantum.md#8-with-no-free-record)), it is 145.1 and 98.5, with classical calls on the first tree in at most $`2^{30}`$ and $`2^{54}`$ steps. These levels price advice, that is, precomputed strings, at the known attacks, and a call of the inner hash, with its 12 rounds, at $`2^{19}`$ gates and depth $`2^8`$.<sup>[estimated](../../security/margins-games.md#premises-that-move-a-level)</sup> A cap of $`2^{96}`$ bits of advice costs up to one bit more at depth $`2^{64}`$. The figures beside the list also price advice at the known attacks. Against a price of half a call of SHA-3 for a call of the inner hash ($`2^{20}`$ gates and depth $`2^9`$), a leaner count takes 5 or 6 bits more at depth $`2^{64}`$. [Counting one call as one gate](../../security/recursion-inner-game.md#the-premise), the quantum level is [14 bits](../../proofs/aggregate-quantum.md#7-the-free-record) below key search on AES-192, or 20 or 21 for the larger player of [the reference count](../../security/recursion-inner-game.md#security-target-in-gates).<sup>[estimated](../../proofs/aggregate.md#9-concrete-security)</sup>

### Related work

[Drake et al., 2025](https://eprint.iacr.org/2025/055) run into the problem of a hash inside a circuit at the level of the signature, and handle it with hash-based signatures proved from standard properties. For extraction from the outer proof we follow their Theorem 2, which builds a multi-signature from a signature and an argument of knowledge. Proofs of such signatures are merged recursively in [leanVM](https://github.com/leanEthereum/leanVM). Lemma 3.9 of [Kalai et al., 2023](https://eprint.iacr.org/2022/1320) states that soundness suffices under an extractable hash.

The construction of [Zhang and Zhang, 2026](https://eprint.iacr.org/2026/2936) has one layer and no recursion. Going by their figures, their prover is faster than ours, with 49 bytes per signature for 32,768 ML-DSA-44 signatures. At 10,923 signers two-layer Moraine needs 7 bytes per signature, under registered keys and the inner game. Registration is optional, though dropping it has a cost ([unregistered keys](unregistered-keys.md)), and adding levels brings in another premise ([the tree](merging.md)).

Two-layer Moraine has a theoretical relative in [Brakerski et al., 2026](https://eprint.iacr.org/2026/678), whose proofs merge in any topology and give multi-hop aggregate signatures from LWE. [Hall-Andersen and Nielsen, 2023](https://eprint.iacr.org/2022/542) study the limits of recursion from random oracles, a topic connected to the fact that a hash computed in a circuit is not an oracle. Section 5 of [Khaburzaniya et al., 2022](https://eprint.iacr.org/2021/1048) uses a related form of registration, in which the group's public key is a Merkle root of the signers' keys. [Our proof](../../proofs/aggregate.md) names the sources of the steps against quantum attackers.
