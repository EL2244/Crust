# Fiat-Shamir counterexamples and the recursive proofs

We examine here whether any published counterexample to the Fiat-Shamir transform can reach the transcripts of our inner, middle, fold and outer proofs. For every attack we list its requirements and whether our proofs provide them. The page follows on from [the overview](recursion.md) and from [how the circuit proves ML-DSA](../ideas/aggregate/proving-mldsa.md).

The inner game and the tree game both assume that Fiat-Shamir keeps its soundness when instantiated with a real hash function, notably one that a circuit also evaluates. There are protocols for which no hash function makes this true.

The attacks examined here turn on one mechanism: a value the verifier relies on is fixed after the challenge that is supposed to test it. It can come about in three ways. A circuit may compute the challenge in a part of the computation that the prover never commits, a program in the statement may compute it, or a message may be missing from the hash. Our proofs answer this with three rules:

- circuits are constants;
- the only uncommitted part is a short map with fixed wiring;
- the rest is absorbed, or bound by a Merkle root that is absorbed, before the challenge that reads it.

We work through the published counterexamples, set out the requirements of each attack, and search our four kinds of transcript for every requirement: the inner proof, the fold of claims, the middle proofs of the tree and the outer proof. The flat forms, which have no inner hash, are not treated here. Not one of the constructions we examined applies to the two-layer, tree or unregistered forms.<sup>sketch</sup> Two more works report attacks whose starting point is solving an equation on the hash, a problem we [assume to be hard](#premises-on-the-hash-functions). The analysis is not a proof of soundness, and [Khovratovich, Rothblum and Soukhanov, 2025](https://eprint.iacr.org/2025/118) say as much of their countermeasures (section 5).

Our proofs share several features with the attacks, and for two of these the only guard is the hash itself. Inner and middle circuits evaluate the permutation that draws their own challenges (feature 5 of Table A1), and the opened rows have no binding besides Merkle trees (feature 12). Both come within the [premises on the hash functions](#premises-on-the-hash-functions).

## Requirements of the published attacks

| | Feature | Needed by |
|-|-|-|
| 1 | *Chosen circuit.* The prover picks the circuit after it knows the hash and the commitment scheme. | KRS, Theorems 1 and 2; AY, section 2.1 |
| 2 | *Room for the key.* The witness is as long as the circuit's digest, so the circuit can read its own name. | KRS, Construction 1 and Theorem 2 |
| 3 | *Deep stretch.* One uncommitted stretch computes the commitment to the witness and a challenge: depth $`d_{\mathrm{comm}} + d_h + O(1)`$, or $`d + d_{\mathrm{comm}} + O(d_h \log \ell)`$ behind a circuit of depth $`d`$ with $`\ell`$ outputs. | KRS, Theorems 1, 2, 9 and 10, section 5 |
| 4 | *Universal circuit.* The circuit is fixed but runs a program from the witness. Theorem 10 also needs a commitment that splits: homomorphic or, by the remark after it, a union of Merkle roots. | KRS, Theorems 9 and 10 |
| 5 | *Own hash.* The circuit or the verifier can call the Fiat-Shamir hash on inputs of the transcript's form. | AY, sections 1.2, 2.1 and 2.3 |
| 6 | *Escape branch.* The verifier also accepts when a challenge equals a function that the prover names. | AY, section 2.1; BBHMR, Theorem 4.1 |
| 7 | *Self-referential generator.* The verifier generates the statement from a source that can hold a program. | Fenzi, Definition 3.2, Theorems 3.7 and 3.10 |
| 8 | *Late statement.* A prover can send its first messages and pick the false statement afterwards. | Fenzi, Definitions 3.3 and 5.2 |
| 9 | *Only the source is hashed.* Hashing the generated statement gives back the soundness that the plain protocol has after Fiat-Shamir with the same hash. | Fenzi, Construction 5.4, Proposition 5.5 |
| 10 | *Commitment tied to the hash.* The tree hash has a planted structure, or an equation between commitment and hash can be solved. | BBHMR, Theorem 3.5; BHK |
| 11 | *Statement left out* of the hash, in part. | DMWG, Theorems 4, 6, 7 and 8 |
| 12 | *Message left out.* A prover message is not hashed, a subprotocol starts a new transcript, or a batching weight is drawn before the openings that it weighs. | DMWG, section VIII, cases 1 and 2; CPV, section 4.1 |
| 13 | *Parameters left out,* which matters if the prover can choose them. | DMWG, section VIII, case 3 |

**Table A1.** KRS is the paper above, in its version of January 30, 2025. AY is [Arnon and Yogev, 2025](https://eprint.iacr.org/2025/329), Fenzi is [Fenzi, 2026](https://eprint.iacr.org/2026/1838), BBHMR is [Bartusek et al., 2019](https://eprint.iacr.org/2019/997), DMWG is [Dao, Miller, Wright and Grubbs, 2023](https://eprint.iacr.org/2023/691), and CPV is the last challenge attack of [Ciobotaru, Peter and Velichkov, 2024](https://eprint.iacr.org/2024/398). Feature 11 is the weak transform of [Bernhard, Pereira and Warinschi, 2012](https://eprint.iacr.org/2016/771), who show it unsound for provers that choose their statements adaptively; DMWG carry it to modern proof systems. BHK is [Brzuska, Hubáček and Kalsta, 2026](https://link.springer.com/chapter/10.1007/978-3-032-26731-3_17), who report equations between a polynomial commitment and the hash whose solutions break GKR-style protocols and PlonK, also for secure commitments.

The early counterexamples are schemes built to fail ([Canetti, Goldreich and Halevi, 1998](https://eprint.iacr.org/1998/011); [Barak, 2001](https://www.boazbarak.org/Papers/nonbb.pdf); [Goldwasser and Kalai, 2003](https://eprint.iacr.org/2003/034)). As AY themselves say, their toy protocol captures this mechanism; it exhibits features 1, 2, 5 and 6. Two papers name exceptions that fit parts of our proofs. According to KRS (Remark 3), their attack does not appear to extend to GKR on fixed grand products, and Fenzi (Remark 2) exempts systems that prove the generation of the statement instead of computing it.

## Features present in our proofs

Three terms recur in what follows. A *hash unit* is a single call of the 12-round permutation within a middle or outer circuit. It commits to its input, to its state after six rounds and to whichever output lanes are read ([constraint system](../specs/aggregate-proof-system.md#5-the-constraint-system)). A *cap* lists every digest at a given height of a Merkle tree and is sent instead of the root. The tables and parameters of an inner proof are identified by a hash, the *inner key*. Those of a middle or outer proof are identified by a hash called the *system's key*.

| | Inner | Fold | Middle | Outer | What blocks the attack |
|-|-|-|-|-|-|
| 1 chosen circuit | no: the size class fixes the tables; with unregistered keys the prover picks one of three classes | no | one bit: wrap or join | one of 2 to 10 system bytes | constants, which the check evaluates itself |
| 2 room for the key | **yes**: a message can hold key and salt | absorbs the key | **yes**: key words are free in a wrap | **yes** | harmless without 1, 3 or 4 |
| 3 deep stretch | one round, a bilinear form, or a monomial | none | six rounds, or a sum of products | the same | fixed wiring (Table A4) |
| 4 universal; split | no program; **split**: the attacker's keys fill the key table, whose cap stands beside the prover's | none | a join takes any value of its child's matrices until the folded claim is tested; one cap | the same; one root | no circuit is universal or deep; the fold commits nothing |
| 5 own hash | **yes**: Keccak-<i>f</i> ends in the 12 rounds of $`H_{\mathrm{in}}`$ | no circuit of its own | **yes** | no: SHA-512 | the commitment, under the [premise on fixed points](#premises-on-the-hash-functions)<sup>estimated</sup> |
| 6 escape branch | none | none | none | none | each verifier has one fixed list of reads and tests |
| 7 generator | fixed maps of keys and messages | pads and copies messages | expands a fixed list | the same | no program in any source |
| 8 late statement | **yes** | **yes** | **yes** | **yes** | absorption (Table A7) |
| 9 only the source | no, but for a one-to-one code of the messages, and for the fixed slot circuit, which the inner key hashes by its terms | no, but for that code | no | no, but for that code | Table A5 |
| 10 tied commitment | trees on $`H_{\mathrm{in}}`$ | none | trees on $`H_{\mathrm{in}}`$ | trees on SHA-512 | no such structure is known; the [premise on trees](#premises-on-the-hash-functions)<sup>estimated</sup> |
| 11 statement left out | no | no | no | no | traces and twins (Table A7) |
| 12 message left out | **yes**: openings | **new transcript**, on all claims | **yes**: openings | **yes**: openings | binding of the trees; the fold absorbs each claim and the names of its tables |
| 13 parameters left out | no, but for constants: the inner key leaves out the width of quotients and the bits of some nonces, which the key of the system above pins | no: the tables' key | no | no | constants, and hashed |

**Table A2.** Read from the specifications and the code.

Since feature 8 occurs in all four kinds of proof, absorption is an essential guard. Once the statement's words from word 32 onward had been deleted from the name and from the first message, both the [reference verifier](../code/aggregate/reference) and the crates' verifier accepted an honest aggregate of 150 signers for another set of 150, 61 of whom had never signed.<sup>[measured](../code/experiments/attacks-moraine/variants/outer-statement.toml)</sup> Turning to feature 4, a cap is a union of roots too. The difference is that it splits the rows of [a code](../specs/aggregate-proof-system.md#4-the-code) rather than the witness, and all but at most four of its digests depend on every entry of each column. Inner and middle proofs have features 2 and 5 together; the sections that follow explain what distinguishes them from the KRS attack.

## Prover choices

Table A3 lists what a prover may choose in each kind of proof and what binds each choice before a challenge reads it.

| Proof | Choices | What binds them |
|-|-|-|
| Inner | the key list, and through it a hashed salt; the size class, for unregistered keys; signers and their count; messages, whose last word switches one Keccak call between two uses; the digest words; four free words; nonces | absorbed in the first message, the nonces in their rounds; a rank check ties the count to the bitmap (for unregistered keys the verifier writes it) |
| Inner | the content of spare slots and of slots above the count | committed with all slots; they get zero rows or none from the key table, and [Theorem 3 on round errors](../proofs/aggregate-rounds.md#9-the-inner-proof) (module digest) asks nothing of them but the digest in the spare slots |
| Middle | wrap or join; the level, which may skip; the order of tuples; the block and its path; one free word; two nonces | type and level are the first two words absorbed; rows put each child's level under its parent's; order, block and path are committed words |
| Middle | key, $`\mathsf{com}`$, salt and message at a node; the children's claims and matrix values | absorbed; joins copy the first four upward, and the outer circuit ties them to words that the verifier writes; claims go into the fold |
| Outer | system byte and depth; blocks, bitmaps and the split into inner proofs; $`\mathsf{acc}`$; each list's point (unregistered keys); the shown digest (near category 3); a counter; nonces | absorbed in the first message or fixed by its digests, the nonces in their rounds; the check tests $`\mathsf{acc}`$ on the fixed tables, and rows tie each point to its inner proof's draw |

**Table A3.** Keys and messages enter as rows of a committed table, as public words or as constants of a slot. None of them changes a wire.

## Uncommitted maps

In the KRS construction the circuit recomputes the commitment to its own witness and then the challenge, in a part of the computation that the prover never commits. Table A4 lists each map that our verifiers check without a commitment to its intermediate values. Depth counts layers of AND gates, with one layer for a Keccak round or for a product in $`\mathrm{GF}(2^{256})`$. The last column follows the plain circuit from the committed words to the first challenge after them; the challenge that tests the map comes no earlier. Weights that a verifier computes itself, from challenges and the statement, are omitted.

| Proof | Uncommitted map | Reads a challenge? | Depth | Plain circuit to a challenge |
|-|-|-|-|-|
| Outer | six Keccak rounds on 25 words; or a sum of at most 16 products of linear forms | no | 6 | 26 or more compressions of SHA-512 |
| Middle | the same | no | 6 | 972 or 984 |
| Inner, slots | one Keccak round; or one AND | no | 1 | 960 to 1,068 |
| Inner, ring check | a bilinear form modulo a prime: rows of keys and matrices times bits of the slots | no | before reduction, 32 for $`\mathbf{A}\mathbf{z}`$ (54 for unregistered keys, whose slots also hold $`\mathbf{A}`$) and 41 to 53 for the digest | 960 to 1,068 |
| Inner, arithmetic table and link | a product tree: a monomial in nine challenges $`\eta_i`$, whose exponents are forms of degree 2 or less in committed bits | **yes** | 25 to 30 | 936 to 972 |
| Fold | none | | | |

**Table A4.**<sup>[computed](../code/calc/security/recursion-audit.py)</sup> One compression of SHA-512 has depth 659 in a circuit with prefix adders.

Depth provides no security margin here. In each chain under $`H_{\mathrm{in}}`$, 768 rounds only absorb a cap of 128 digests in sequence, which is a matter of format. Given enough gates, any function of $`N`$ bits has AND depth at most $`\lceil \log_2 N \rceil`$, which is 33 for our largest table. Moreover, the product trees are close to a challenge. The $`\eta_i`$ that they read and the point at which their roots are tested come from a single call input, up to a counter, so the point is 12 rounds from that input, fewer than the depth of a tree.

The guard is the fixed wiring.<sup>sketch</sup> In middle and outer proofs an uncommitted value is either six rounds on the 25 words of one unit or a sum of at most 16 products of fixed linear forms, and it reads no challenge of its own proof. A product tree multiplies powers of the $`\eta_i`$ and nothing else: its exponents are committed before the $`\eta_i`$ are drawn, and the 512 capacity bits behind the draw are not inputs of the tree.

Hence the committed words $`W`$ determine the defect of a false table as a polynomial in the challenge $`r`$ that tests it, and $`r`$ is a hash of the commitment to $`W`$. No uncommitted computation derives $`r`$ from $`W`$. A cheating prover must therefore choose $`W`$ with $`r`$ already known, which is a fixed point. (A later commitment may contain earlier challenges, as the arithmetic table does.) Under a uniform hash each trial succeeds with probability at most the round's error. With the real hash, this is what the [first premise](#premises-on-the-hash-functions) assumes.

Tags shape the relation, as the [ideal bound for one level](recursion-tree.md#idealized-arguments-for-the-premise) requires; they do not constrain a cheating prover. A tag is a committed word that rows tie to its value, in wraps and joins alike. A table that violates a row may therefore hold a call under its own tag in any hash unit. Only the commitment prevents it from holding the call that draws its own challenge.

Most circuits have spare hash units that no row reads. These may hold any call, even in a table that satisfies all rows. For uniform challenges they do not help: a violated row or unit remains a nonzero entry of the tested table, whatever the spare units hold. If hash units are modelled as gates of an ideal $`H_{\mathrm{in}}`$, one further step is needed, for all units alike: no unit holds the input of a call that draws a later challenge of its proof.

That input contains a chaining value of 507 bits, drawn after the rows of the commitment are fixed. So $`n`$ units and lists of $`L`$ tables add about $`Q n L 2^{-507}`$.<sup>sketch</sup> The call that takes the last two digests of a cap is an exception, since its chaining value precedes the rows beneath them. There $`L`$ counts tables slightly beyond the Johnson radius, for which we have no bound. For $`n \lt 2^{18}`$ the term remains below the rounds' error up to $`L = 2^{271}`$.

## Generated and absorbed objects

| Object | Made by | Enters the transcript as |
|-|-|-|
| Rows of $`\mathbf{A}`$, $`\mathbf{t}_1`$, $`tr`$ and the digest's matrices, for registered keys | a registration that the verifier trusts, by ExpandA and $`H_{\mathrm{mat}}`$ | the cap of a tree over these rows, in the inner first message; its root $`\mathsf{com}`$ in each statement above |
| The digest's matrices, for unregistered keys | a constant set-up, by SHA-512 from a fixed string | the same, with a constant root that the verifier trusts |
| $`\mathbf{A}`$, for unregistered keys | nobody: a circuit in the slot proves ExpandA | committed with the slots (Fenzi, Remark 2) |
| Keys and $`\mu`$, for unregistered keys | the verifier | a digest of these words, under the inner proof's own salt; the verifier tests each list at its own point, outside the fold |
| Message table | the verifier pads and copies | $`\mathsf{mh}`$, the hash of a one-to-one code, in the inner first message, the fold and the outer statement; in the tree and near category 3, the one message's 27 words themselves, in the inner first message and each statement above, and not in the fold |
| A circuit's matrices | the verifier expands a fixed list | the system's key, a hash of the expanded entries, in the statement |
| The inner proof's six tables, row constants and form | fixed | the inner key |
| $`\mathsf{acc}`$ | the prover sends it | all its words, in the statement |
| Salt | drawn, or hashed from form and keys | the initial state of each chain that a circuit runs, and each middle and outer statement; the table for unregistered keys keeps a constant salt, which the inner key names |
| Weights of signers | the header | $`\mathsf{id}`$; no proof reads them |

**Table A5.** The pointers are in the specifications: [inner start](../specs/aggregate-inner-proof.md#4-oracles-and-the-start), [fold](../specs/aggregate-proof-system.md#8-the-fold-of-claims), [middle](../specs/moraine-tree.md#3-middle-proofs), [outer](../specs/aggregate-proof-system.md#7-the-verifier). There $`\mathsf{com}`$ is `top`, $`\mathsf{mh}`$ is `md` and the inner key is `vk`.

Since no source contains a program, Fenzi's fixed point has nothing to execute. Fenzi's countermeasure is to hash an encoding of the generated statement. Every row of Table A5 either does this or proves the generation. The one exception is the inner key, which hashes the fixed slot circuit by its terms; the key of the system above binds the entries of its tables. For messages, the encoding is given by the [code](../specs/moraine-two-layer.md#7-how-messages-are-named) and the hash is taken over its digest, which makes this row depend on the collision term of the inner game as well.

## Opened rows

Tracing the verifiers picks out the proof words that no call absorbs. These consist solely of the opened rows and their paths. In an inner proof at 1,024 slots (module digest, with its 10,272 digest words) they are [69,978 of 102,247 words](../code/experiments/attacks-moraine/variants/trace-audit-module.out); in a middle proof, 17,572 of 23,635; in a fold in the tree, none of the 364.<sup>[measured](../code/aggregate/prove/src/forms/pinned/audit.rs)</sup> A [trace of the outer verifier](../code/experiments/attacks-moraine/plays/trace.rs) finds the same over 26 stored aggregates under 19 systems of all five forms; at system 24, for instance, the count is 4,924 of 7,425 words.<sup>[measured](../code/experiments/attacks-moraine/variants/trace-outer.out)</sup> Within the outer circuit the inner transcript additionally leaves out helper values determined by the rows (bits, inverses, roots), along with the value of the message table. Unless a drawn weight is zero, an equation fixes that value in terms of absorbed values; the fold absorbs it, and the check evaluates the table.

Each level's queries are batched by weights drawn in the same round as the positions, before the rows are read. The setting matches that of CPV's last challenge attack, which solves a linear system for two opening proofs once their weight is known. The attack requires free values; here, by contrast, a row is pinned down by its path to a cap absorbed earlier. Consequently, protection comes from the binding of the trees, whose digests have 448 bits inside and 256 bits outside (384 near category 3). Experiments with short digests show that stored collisions would free some rows, at 64 bits on [the inner trees of the crates](../code/experiments/attacks-moraine/variants/inner-tree-salt.out) and at 18 bits on [the outer trees of a model](../code/calc/security/recursion-open-late-outer.py).<sup>measured</sup> This is why each tree and transcript under $`H_{\mathrm{in}}`$ begins from a salt, and each call of the outer proof from a name of its statement ([precomputation](precomputation.md)). The tree over the table for unregistered keys uses nothing but a constant salt. There, a single string, found once in about $`2^{300}`$ calls, would allow a forgery.<sup>[sketch](precomputation.md#unregistered-keys), with a [model that grants the string](../code/calc/security/recursion-table-row.py)</sup>

## Domain separation

| Kept apart | By | Enforced |
|-|-|-|
| $`H_{\mathrm{out}}`$, $`H_{\mathrm{mat}}`$, $`H_{\mathrm{salt}}`$ from all circuits | SHA-512, which no circuit is wired to compute | fixed wiring |
| Their uses from each other | a label in the first block; length and place in the head | natively |
| One outer proof from another | a name in the first block of each tree and round call: a hash of system byte, $`\mathsf{id}`$ and statement (`st` in [the specification](../specs/aggregate-proof-system.md#3-the-outer-hash)) | natively |
| Systems | 70 different system bytes under the outer labels, 14 of them for the flat forms that take the outer transcript; the system's key in the statement | natively |
| Uses of $`H_{\mathrm{in}}`$ | domain and length in lane 23, with a domain for transcripts; no circuit computes a digest of messages, of unregistered keys or of a system | rows |
| Levels | tags: 0 for the tree over blocks, 1 for inner proofs, odd 65 to 127 for middle proofs, the even tag below for each one's fold, 65,534 for the last fold | rows |
| Lists, and forms | 443 bits of salt in the initial state; the form in the inner key and in a hashed salt | rows; constants |
| The prover's trees in one inner or middle proof | not kept apart: two domains and no place | charged in the [ideal bound](../proofs/aggregate.md#6-what-the-inner-game-asks) |
| $`H_{\mathrm{in}}`$ from SHAKE | a call has lane 16 zero, and an initial state or an earlier output as capacity; in SHAKE these rounds start from the output of 12 others | format; rows, if the shared 12 rounds give a prover nothing ([item 4](#premises-on-the-hash-functions))<sup>estimated</sup> |
| The two primes | each half has its own field of about $`2^{207}`$ elements, its own messages and rows, and no sum is taken modulo $`P`$ | rows |

**Table A6.** A separation by rows holds for a table that meets all rows, and for no other.

An audit reads the matrices as their generator builds them and confirms the rows on salts, tags and domains ([the audit](../code/aggregate/prove/src/forms/pinned/audit.rs)). In all 34 circuits (28 outer, 3 wraps, 3 joins), each hash unit that a row reads is part of a chain beginning at the correct salt under a listed tag and domain, no chain of capacities forms a cycle, and no row reads a spare unit. The outer circuits have between 0 and 62 spare units, the wraps between 28 and 33, and the joins between 2,401 and 3,621. Without the tree, 19 outer circuits remain, and their spare units again number between 0 and 62.<sup>measured: [module digest](../code/experiments/attacks-moraine/variants/trace-audit-module.out), [ring digest](../code/experiments/attacks-moraine/variants/trace-audit-ring.out), [ranges](../code/calc/security/recursion-audit.py)</sup> The audit fails, as it is meant to, when a salt lane is cut, a chain starts at the circuit's own level, a chain is closed into a cycle or a row is put on a spare unit.

## Experiments with cheating provers

By a *twin* we mean the verifier with one guard removed. If a cheating proof is accepted by the twin that lacks a guard and rejected by the verifier, that guard has been exercised against a cheating prover. A *control* shows only that a test can fail.

| Guard | Cheat or test | Kind |
|-|-|-|
| Inner proof absorbs the hash of messages or records | [messages chosen after the table's point](../code/experiments/attacks-moraine/variants/inner-md.out), in all three forms; with unregistered keys it takes about 240 records, each with a choice of two messages | twin |
| Inner proof absorbs the digest words | [other digest words, solved after the link's point](../code/experiments/attacks-moraine/variants/inner-digest-words.out) | twin |
| Fold absorbs each claim before its draw | [values set after the draw](../code/experiments/attacks-moraine/variants/inner-fold-claims.out), with all claims left out; with the values alone left out only the fold as a part is cheated ([control](../code/experiments/attacks-moraine/variants/inner-fold-values.out)) | twin; control |
| Fold absorbs $`\mathsf{mh}`$ (two layers, with a message table) | each word moves the draw ([control](../code/experiments/attacks-moraine/variants/inner-fold-md.out)); a message solved at the fold's point passes only if the inner proof leaves it out too ([twin](../code/experiments/attacks-moraine/variants/inner-fold-md-last.out)) | control; twin |
| Outer proof absorbs its statement | [another set of signers](../code/experiments/attacks-moraine/variants/outer-statement.toml) (two layers, also with four inner proofs, near category 3 and with unregistered keys), solved after the statement's weights; the [name alone](../code/experiments/attacks-moraine/variants/outer-statement-name.toml) or the [first message alone](../code/experiments/attacks-moraine/variants/outer-statement-message.toml) refuses it | twin |
| Outer proof absorbs system byte and $`\mathsf{id}`$ | known answers; without $`\mathsf{id}`$ a proof also passes under the same keys with other weights, which forges no pair ([id](../code/experiments/attacks-moraine/variants/outer-names-id.toml), [byte](../code/experiments/attacks-moraine/variants/outer-names-byte.toml)) | control |
| Outer proof absorbs the values at its samples | [values chosen last](../code/experiments/attacks-moraine/variants/outer-samples.toml): a forgery with no witness | twin |
| Salt and tag at each chain | [stored collisions under unsalted trees](../code/experiments/attacks-moraine/variants/inner-tree-salt.out), and [proofs made before the salt under unsalted chains](../code/experiments/attacks-moraine/variants/inner-salt.out), with digests of rows cut to 64 bits; the audit above | twin; control |
| Each prime apart | [a digest that is true modulo one prime](../code/experiments/attacks-moraine/variants/inner-second-prime.out); [slots under another key](../code/experiments/attacks-moraine/variants/inner-first-prime.out) | twin |
| Paths, nonces, $`\mathsf{acc}`$, last test of the outer proof | stored cases with twins; forgeries without [paths](../code/experiments/attacks-moraine/variants/outer-check-paths.toml), $`\mathsf{acc}`$ ([outer](../code/experiments/attacks-moraine/variants/outer-check-accumulator.toml), [digest](../code/experiments/attacks-moraine/variants/outer-digest-accumulator.toml)) or [the last test](../code/experiments/attacks-moraine/variants/outer-check-last.toml), and saved work alone without [nonces](../code/experiments/attacks-moraine/variants/outer-check-nonces.toml) | twin |
| Helper values are determined | [a search for free words](../code/aggregate/circuits/src/forms/free_words.rs); [a square root left free](../code/experiments/attacks-moraine/variants/inner-root-rows.out) | control; twin |

**Table A7.**<sup>[measured](../code/experiments/attacks-moraine/README.md)</sup> Each twin is a cheating prover run against the verifier with one guard removed, and each row links its variants. All eleven rows were run on the crates both as built and with the rule dropped. A twin drops its rule in every program that runs it, on the forms that are exercised. For the module digest, the [reference verifier](../code/aggregate/reference) gives the same verdicts on the rows on [digest words](../code/experiments/attacks-moraine/variants/inner-digest-words.out) and on [the outer statement](../code/experiments/attacks-moraine/variants/outer-statement.out). For registered keys, the twins of the inner proof and the fold run on one inner proof of 24 keys in 256 slots under the fast parameters, on systems rebuilt without the rule; for unregistered keys those of the inner proof run on 24 keys in 64 or 1,024 slots and on 240 in 256. The twins on salts cut the digests of rows to 64 bits in both runs. The traces of outer verifiers run on [26 stored aggregates](../code/experiments/attacks-moraine/variants/trace-outer.out), and those of inner and middle verifiers and of folds on filler words, which follow the same schedule, as [tests of the prover](../code/aggregate/prove/src/forms/pinned/audit.rs). The script behind Table A4 recomputes the counts of unabsorbed words from the specifications. The audit of calls (salt, tag and domain at each chain, unread calls, and unabsorbed words of inner proofs, middle proofs and the tree's folds) runs as [tests of the prover](../code/aggregate/prove/src/forms/pinned/audit.rs), which tie a child's transcript to its level word, and its trees to this word, in runs of the verifiers on filler words and on the matrices. On the matrices the tests also follow the paths of key tables and descriptors up to `top`, through steps that name words of calls only. They do not read a step's selectors, read of its weights only whether a word's sum is zero, and do not distinguish inner proofs that share a tag and salt. In these runs each call off a transcript's chain must hash a row or node of a tree under the salt, and only the entries and the result of a path's row may read a digest or a capacity. Values read out as numbers, and sums that cancel, are not followed further. Some forged objects are included among [the vectors](../code/aggregate/vectors). The cheating provers behind these vectors are under [the feature `cheat` of the provers](../code/aggregate/prove/src/api/forge.rs), and those of the twins in [the experiment](../code/experiments/attacks-moraine/README.md).

Besides the runs above, the twins on the statement, the samples, the paths and the last test are run on the system over [four inner proofs under the pinned parameters](../code/experiments/attacks-moraine/variants/outer-statement.out), and the twins on paths, nonces, $`\mathsf{acc}`$ and the last test on [stored cases](../code/experiments/attacks-moraine/variants/outer-check-accumulator.out). The search for free words examines one outer circuit from each form and [the slot circuits of the inner proof](../code/aggregate/circuits/src/boolean/meaning.rs), but not the inner proof's arithmetic table. The twins of the fold and of square roots are run with registered keys. Tags, and single chains other than the trees of the opening, are checked only by the audit. That a middle proof absorbs its statement before its first challenge is checked by the trace of its verifier, and no twin drops this guard. No twin drops one of the tree's own rules either: the order and mask of levels, the bound on depth, disjoint bitmaps, the ties of key, `top`, salt and message, or the middle system's key in the last fold. [Tests of the prover](../code/aggregate/prove/src/forms/lies.rs) show that the tree's circuits refuse a signer twice in one tuple, a child deeper than the statement says and a child with a changed word of its statement. The twins on the outer statement do not run on the tree.

## Premises on the hash functions

1. *Fixed points.* Inner and middle proofs have a relation that evaluates the permutation used to draw the challenges. We assume that finding a table whose defect vanishes at its own challenge is no cheaper than with a uniform hash.
2. *Round messages.* In every sumcheck round, a cheating prover needs a message whose hash is a root of a polynomial determined by that message. [Kalsta, 2026](https://aaltodoc.aalto.fi/bitstreams/4c5af52f-1769-480b-bc40-3f8765c9d27e/download) describes how to convert a solver for a structured constrained-input, constrained-output problem of Poseidon into such a message. Our premise is that the corresponding problem for 12 rounds of Keccak is as hard as it is generically.
3. *Trees.* The trees and the rounds of inner and middle proofs are hashed by a single permutation. We assume that the trees are binding, and that no equation of BHK's kind relating the two uses is easier to solve than for a uniform hash.
4. *SHAKE.* The ideal bounds model SHAKE as a fixed function distinct from $`H_{\mathrm{in}}`$, even though its permutation ends in the same 12 rounds. We take this overlap to give a prover no advantage.
5. *The outer hash.* SHA-512 under three groups of labels is modelled as three independent random oracles on whole inputs. In the classical-query setting, the step from an ideal block cipher to these oracles has been proved for the flat forms and for two layers, with keys registered or not, without advice and for counted work. With advice, the proof covers the flat forms, and two layers with registered keys provided the advice does not read the matrices. In that case hashed salts need a uniform compression function, a wider inner game and keys whose entropy lies in the first 56 bytes of $`tr`$.<sup>[proof](../proofs/aggregate-blocks.md#1-results)</sup> For the tree, and in the quantum-query setting, the step is a premise instead.

Items 1–4 are special cases of the premises on the inner game and the tree game and introduce nothing beyond them, while item 5 is the model underlying the outer proof. This analysis does not consider weaknesses of Keccak or of SHA-512.

## Design alternatives and their costs

**SHA-512 for the outer, matrix and salt hashes** (adopted). If these three oracles were built from cSHAKE256, they would share a permutation with SHAKE. They would also share 12 of its rounds with the wired hash units of an outer circuit (10,004 at 1,024 keys). To model them as independent of both, one would need [a heuristic on domain separation](../proofs/aggregate-flat-forms.md#2-the-proofs-hash-beside-shake). SHA-512 eliminates that one heuristic and no other. The outer proof keeps its random oracle, and neither game goes away. A caller may also pre-hash with SHA-512. That hash is computed outside every circuit, and the model counts it as an additional oracle call.

Circuits and lengths are unchanged. With 1,024 keys and the small parameters, one check's rounds need 818 compressions (counted one block at a time) rather than 366 permutations. The name needs 18, and the trees need at most 132 calls on eight states (131 on a stored aggregate) rather than at most 127.<sup>[computed](../code/calc/security/recursion-audit.py); [measured](../code/experiments/attacks-moraine/variants/trace-calls.out)</sup> Running times of the code appear in [the design's page](../ideas/aggregate/moraine-two-layer.md#performance).

**Absorbing the opened rows** (not adopted). Here the verifier would absorb what it opens, and only then draw the batching weights.

| Where | All rows | One folded value per query |
|-|-|-|
| Inner, 1,024 slots | 1,959 units (20%), 1,344 bytes | 75 units (0.7%), 168 bytes |
| Inner, 4,096 slots | 2,597 units (22%); the outer witness doubles | 72 units (0.6%), 176 bytes |
| Inner, unregistered keys, 1,024 slots | 2,292 units (21%) | 71 units (0.6%) |
| Middle, per child | 516 units; the tree's outer witness doubles at 16,384 keys | 26 units |
| Outer | 57 to 160 compressions | 4 to 10 compressions |

**Table A8.**<sup>[computed](../code/calc/security/recursion-audit.py)</sup> Module digest, except in the third and fourth rows. Units are additional hash units in the verifying circuit, and bytes are those of the small aggregate over one inner proof. All rows include the key table's units (625, 1,119 and 438). Folded values exclude that table, since the verifier does not fold its rows. In the first four rows the new draw reads the unit that absorbs the last words, so it adds no unit, and the one unit per level that it can free is not counted. Rows that tie the new words are not counted.

A separate round for drawing the weights needs a nonce in two places. One is 14 bits per level outside, as for a merge of samples, which raises grinding by under 0.2%. The other is up to 17 bits for the key table.<sup>sketch</sup> This takes the opened rows out of feature 12 (with folded values, all of them but the key table's). No premise is removed, because a path must still bind each row. The change would defeat a forger that picks among stored collisions after learning the weights. Salts and names stop that forger with no added units, and they also admit a proof against advice, which [we lack for absorbing](precomputation.md#changes-that-do-not-help). That proof holds for classical attackers and an ideal inner hash, and advice on the digest's matrices is excluded from it, for registered and unregistered keys alike.

**The extended transform of Arnon and Yogev** (not adopted). Before the challenge, it inserts a strong proof of work, harder than the circuit can solve, and a pad that keeps the challenge's input away from the verifier (Construction 1.1, Theorem 5.6). Our grinding does not qualify as a strong proof of work (section 2.5). According to [Bünz, Chen and Guan, 2026](https://eprint.iacr.org/2026/2326), one puzzle with a cheap check cannot fulfil both roles, which makes the two costs additive. AY's Theorem 6.5 requires 397 puzzles for 218 bits. For a single message, hashing the circuit to its key is counted as no call and each call of Keccak-<i>f</i> as two gates. On that count the prover needs $`2^{23.9}`$ calls in a middle proof, $`2^{25}`$ in an inner proof over 1,024 slots and $`2^{29}`$ with unregistered keys. That proof grows by 3,176 bytes, and the circuit verifying it grows by 423 units.<sup>[computed](../code/calc/security/recursion-audit.py)</sup>

The transform leaves every premise in place. The theorem is stated for three messages. The verifier of an inner proof, by contrast, draws after between 765 and 910 messages, spread over 766 to 911 rounds, and the last of these rounds absorbs only words that the verifier knows.<sup>measured: [module digest](../code/experiments/attacks-moraine/variants/trace-audit-module.out), [ring digest](../code/experiments/attacks-moraine/variants/trace-audit-ring.out)</sup> Used at every round of a proof over 1,024 slots, which has 833 messages, the transform would require $`2^{34.7}`$ calls overall, counted the same way, and 35 times the hash units of the outer circuit.<sup>[computed](../code/calc/security/recursion-audit.py)</sup> Moreover, the theorem's starting point is an argument sound for circuits with oracle gates. No such argument can be succinct for every such circuit ([Barbara, Chiesa and Guan, 2024](https://eprint.iacr.org/2024/728)), which AY point out (section 1.2). AY write that their proof does not apply to GKR directly, although they argue that the transform stops the KRS attack there. They also write that their model does not cover the BBHMR attack, which they consider contrived (section 2.4). Since the outer circuit has no SHA-512 gate, the transform finds nothing to act on there. BHK report a counterexample to the transform and call it contrived.
