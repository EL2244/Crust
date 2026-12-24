# Soundness

Lean proves, from its three standard axioms, that forging a signature of the threshold protocol reduces to key-only forgery against the single-party scheme. The theorem holds for every selection signature, for classical forgers with fewer than $t$ static corruptions, single use of each presignature and random oracles for the last hashes. Its bound has explicit terms for the PRF, the digests, the MACs, the key check, the simulator and the guessing of the hidden value. For MQOM and SDitH at level 1, Lean also bounds the last two, in numbers for SDitH and the fast sets of MQOM, with AES as an ideal cipher, partial-guessing one-wayness (A4) as a term for correlated trees, and the conditions in the table of claims.

These theorems concern models in Lean, which replace the MPC with an ideal functionality and count calls rather than time. The step from the MPC to that functionality is quoted from note 000006 and argued for MQOM's program. Key-only forgery is argued to be hard for MQOM and assumed to be hard for SDitH.

In the Rust code, the single signer, the two rounds, the coordinator's interpolation and some of the maps that the MPC applies to shares are proved equal to their models, in Aeneas's translation. The remaining Rust code and the Python code are tested.

The following sections record, for every claim in the [paper](paper.pdf), how it is established and what it assumes and trusts. The [index](lean/README.md#index-of-statements) lists every statement in Lean.

## Claims

### Terms

| Word | Meaning |
| --- | --- |
| proved | A named theorem that Lean's kernel accepts from its three standard axioms. |
| tested | Run on some inputs. |
| argued | On paper, as a proof or a sketch, with no theorem in Lean. |
| assumed | A hypothesis about mathematics or the world. |
| trusted | A tool, model or piece of code whose fault would void a claim. |
| computed, measured | A number that a program produces. |
| quoted | Taken from the literature or from [note 000006](../000006-faest/README.md), this repository's note on FAEST. |

A1, A2, … number the [assumptions](#assumptions) and T1, T2, … the [trusted items](#trusted-base).

The notation is fixed by Definition 1 and Figure 1 of the paper and explained in the [README](README.md). Potluck is the threshold protocol of note 000006.

* A *selection signature* has a key from $\mathsf{Gen}$ and is made in two parts. $\mathsf{Pre}$ computes a presignature without the message: a public part, a *hidden value* $a$ and a *table* of tree nodes. $\mathsf{Fin}$ derives a string $\iota$ from the first two through hashes $g_j$, hashes it with the message by the last hash $H$, and opens a linear function of the table. The values of $H$ at $\iota$ and the message form the *row*, from which $\mathsf{sel}$ picks the challenge, searching for an *admissible* counter, one that passes the scheme's tests on grinding bits and on the number of opened nodes. The *plain* table lists nodes, and the *compact* one holds sums of nodes.
* In MQOM, some sets use *one tree* across all repetitions and others use *correlated trees*, a separate one in each repetition, whose leaves sum to a part of the key. The *ten sets* of level 1 are the fast, short and shorter sets of MQOM in each variant, and the fast and short sets of SDitH, each with grinding by hashing or by the cipher.
* The *holders* share the key. The signers of a presignature are the holders it is made for. Their messages travel through an untrusted *coordinator*. Each signer has an application, its *caller*, that approves requests. The parties running the MPC make up the *committee*, and *helpers* join the MPC and have no other role. Any party that knows the complete key is an *owner*. A *session* is one presignature's lifetime.
* *Single use* says that no presignature is completed for more than one message; A7 gives three rules for it. The *key check* keeps a corrupt holder from presigning with a shifted key share. It tests a *tag* shared with the key, the value at a secret point of a polynomial that has the key's elements as coefficients.
* A PRF yields the protocol's one-time pads, MAC keys and pairwise masks. Two digests of each message are used. One is $\mu$, the string the scheme signs, and the other serves MACs, masks and records.
* In the *game pre*, a forger interacts with a single signer and is given the public part of every presignature before choosing the message.
* The *box* is the arithmetic black box, that is, an ideal MPC. Potluck's MPC protocols execute a program as a *listing* of instructions, which may branch on opened values, and draw their coins from *streams* that AES expands from shared seeds.
* $q_{\mathsf p}$ is the number of presignatures, $q$ the number of random-oracle calls and $q'$ the number of cipher calls. A *budget* means a bound of this kind on the calls an adversary makes. $\kappa$ denotes the min-entropy of the hidden value under the simulator, and $\varepsilon_{\mathsf{zk}}$ the simulator's error.

### Table of claims

*All functions* indicates a claim that holds for any choice of the hash functions and of the cipher. ROM refers to the classical random oracle model for $H$ and the $g_j$. Bounds in the ideal-cipher model (ICM) count classical calls and are averaged over the cipher; they guarantee nothing for a specific fixed cipher. The constants throughout assume security level 1 and $q_{\mathsf p}\le2^{64}$.

| Claim | Word | Rests on | Theorem or program |
| --- | --- | --- | --- |
| Theorem 2(a): from the protocol to the game pre | proved | all functions; A5, A8, single use in the game | `Unforgeable`, `ReductionCalls` |
| Theorem 2(b): from pre to key-only forgery, also if the owner has another algorithm | proved | ROM | `PreFromKeyOnly`, `PreFromKeyOnlyKinds`, `GuessTermLevel` |
| The protocol gives the single signer's signatures | proved | all functions | `SameDistribution` |
| Corollary 3: three rules give single use | proved for a log, a fixed quorum and large quorums; argued for other agreements on one digest and for rules fixed later | A7, A8; for `DeployedUnforgeable` also the ideal box and A5 | `RulesGiveSingleUse`, `DeployedUnforgeable` |
| Proposition 4: the key check | proved as a game, with its variants (a), (b), (c) and (e) (early salt, batches, a masked opening of $a$, a key from an owner); argued in the UC form, for further openings of $\mathsf{Gen}$, for openings in stages and for variant (d) (shares fixed to zero) | ideal box; A8 | `KeyCheckSound` |
| Corollary 5: the end-to-end bound | argued | three parties with $t=2$, valid listings as in Step 1 of the [chain](#chain); A5, A6, A8, single use in the game; Theorems 5, 6 and 9 of the [Potluck paper](../000006-faest/potluck/paper.pdf), quoted | paper |
| The program and listings for MQOM are valid | argued, tested | | paper, `rust` |
| MQOM and SDitH are selection signatures whose signatures verify | proved, tested | all functions; if $\mathsf{sel}$ succeeds | `Mqom.scheme`, `MqomOne.scheme`, `Sdith.scheme`, `Correct`; known answers |
| $\mathsf{sel}$ succeeds and the signature verifies, except with probability $2^{-1000}$ | proved for the ten sets | ICM; random indices (A3) for SDitH and for MQOM with one tree; any row, $H$ and $g_j$, and any message chosen after the public part | `Signs` in `Mqom`, `MqomOne` and `Sdith` |
| The compact tables release a function of the open nodes that determines the opening | proved | all functions | `ReleasedIgnoresHidden`, `ReleasedBijective`, `CompactDetermines`, `ReleasedDetermines`, `SameSignatures` |
| Two openings of a presignature that hide different leaves give the key | proved for the first 128 bits with correlated trees; tested on ten sets | | `TwoOpenings`; `code/test_schemes.py` |
| Lemma 6 and Proposition 7: a presignature's public part and $a$ are recomputed from the opening ($\mathsf{Rec}$), the strings that the hidden leaves expand are in bijection with the masked values, free coefficients and unused bits, $\kappa=256$ and $384$ | proved for MQOM and SDitH | all functions | `RecOfSigner`, `StreamsBijective`, `MinEntropy` |
| Theorem 8: bounds from pseudorandomness under many keys and under one key | proved for SDitH, and for any scheme with one tree that meets `OneTree.Fits` and `OneTree.Shape` | the alternative in A3, or the same under one key | `ZkFromPrf`, `ZkFromOneKey`, `PrfBound` |
| Values of the bound under one key, for SDitH: with the plain table and an ideal cipher, below 1 at $q_{\mathsf p}=2^{50}$ and $q'=2^{64}$; above 1 from $q_{\mathsf p}=2^{53}$ on ($2^{52}$ for the short sets), with the advantage of key search by as many calls as the reductions make | the first proved; the second argued from key search and computed | for the first, ICM and random indices for grinding by the cipher | `OneKeyOfIdeal`, `OneKeyLevel`; `code/proofs/constants.py` |
| Lemma 9 and Theorem 10: calls of the cipher on unopened nodes (hidden calls), seeds as keys | proved | ICM, and a random oracle for hashed commitments; the suppositions of Lemma 9, proved for MQOM; those of Theorem 10(a) on the tree and its labels, proved for SDitH | `HiddenCalls`, `ZkIdeal`, `ZkHashed` |
| SDitH: $\varepsilon_{\mathsf{zk}}\le9q'2^{-128}+q_{\mathsf p}2^{-109}$ for the fast sets, with $2^{-106}$ for the short ones | proved | ICM; random indices (A3) for grinding by the cipher | `Sdith.IdealBound`, `SelCallsRandom` |
| Theorem 12 and the values for the fast sets of MQOM | proved, with counts of guesses and calls in place of time | ICM; A4 for correlated trees | `Mqom.IdealBound`, `MqomOne.IdealBound`, `IdealBoundKinds`, `IdealBoundFast`, `CompactIdealBoundFast` |
| Lemmas 11 and 13: uniform instances, digests of messages | proved; argued for a forger on strings $\mu$ that calls the hash $H_0$ from messages to strings | ICM, with $\mathsf{XOF}_0$ (A4) as a random oracle for the term $2^{-119}$; ROM, with $H_0$ as a further random oracle that the scheme does not call on strings $\mu$, and a verifier that reads $\mu$ only in its calls of $H$ | `UniformInstances`, `UniformLevels`, `StringsFromMessages` |
| Steps 2 to 4 of the [chain](#chain) together | proved | ROM and ICM, ideal box; A1, A4, A5 as terms; A7, A8; random indices for grinding by the cipher in SDitH | `DeployedIdeal` in `Mqom`, `MqomOne` and `Sdith` |
| Equation (1): the whole bound for MQOM | argued, computed | A1 to A4; Theorem 5.1 of the MQOM specification, quoted, with one term enlarged and one added | paper, `code/proofs/constants.py` |
| Mirath and RYDE are selection signatures, with their $\kappa$ and bounds | argued; the general theorems on trees, and the arithmetic at the stated parameters of the fast sets, are proved | A3 | paper; `HashedFastLevel` |
| A readable $\iota$ allows a birthday search | argued, computed; proved for a small scheme | | paper; `ToyPublic` |
| The conditions C1–C8 for an implementation (Section 7) | argued; a clause of each of C1–C7 tested by a bounded search | symbolic models | `code/model` |
| From given coins, the crate mqom computes keys, presignatures, signatures and verdicts as the model does, keys and signatures on bytes | proved, of the source as translated | AES-128 and SHAKE as functions; T5 | `lean/ties` |
| For a record and key share that match the session, a signer's replies in both rounds are those of the game; a record is read only from its own encoding; sharing, interpolation and the listed maps on shares compute what the model states | the same | the same; a store as any four functions | `lean/ties` |
| The code signs, and the reference verifiers accept | tested | | `code`, `rust` |
| The Rust code sends the messages of the protocol in Lean and refuses the same requests | tested | honest runs for two sets and up to 4 of 7; refusals and corrupt parties for the fast set, 2 of 3 and 3 of 5; T4 | `lean/Test/Replay`, `results/replay-signing.txt` |
| The tests reject 3,677 small changes of the Rust code, and the 146 that pass are explained | tested | | `results`, `mutants-survivors.txt` |
| No branch or address in the machine code depends on a secret, apart from the outcomes of checks and the last challenge; running times differ among secrets only as listed | tested | builds for five targets (three for whole runs of the MPC), timing on nine processors, without files and channels; detection limits by operation | `bench/ct`, `rust/results`, `rust/tools` |
| Operation counts; rounds, traffic and times | computed; measured | one machine, emulated networks | `code/costs.py`; `rust/results` |

## Chain

1. **From the MPC to an ideal box.** For listings that are valid as defined in Appendix H.1 of the Potluck paper, and whose checks do not exceed the sizes given in its Appendix H.6, Potluck's protocols realise the box. This is quoted from note 000006, which proves it in Lean for uniform streams, ideal channels, a statically corrupted minority among 3 to 63 parties and listings with finite branches, up to a collision term for the larger committees, and argues universal composability. The validity of the MQOM listings is argued, as is the composition with the next step.
2. **From the box to a single signer.** Under single use, and up to terms for guessed MACs and for the key check, a forger that controls the coordinator and fewer than $t$ holders becomes a forger against a single signer with public presignatures, a collision finder or a distinguisher against the PRF. This is proved for every selection signature and all functions, with the key check and the rules for single use.
3. **From the single signer to key-only forgery.** If the last hash and the hashes $g_j$ are modelled as random oracles, the reduction loses a simulator's error plus a term for guessing the hidden value. This is proved for every selection signature.
4. **The simulators.** For MQOM and SDitH, the min-entropy and the error are both proved. The error bound assumes an ideal cipher, with partial-guessing one-wayness (A4) supplying the term for correlated trees, or, in the case of SDitH, pseudorandomness.
5. **Key-only forgery.** It is argued to be hard for MQOM, from Theorem 5.1 of the specification, and assumed to be hard for SDitH.

Lean composes Steps 2–4 for MQOM's fast sets using the compact tables and for all four SDitH sets. In that composition the box queries the ideal cipher, and an MPC evaluating AES as a circuit can do this only heuristically.

Theorems join the models to the Rust source of the single signer, the two rounds, the coordinator and some maps on shares ([ties](lean/ties/README.md)). Between the models and the rest of the code, and between the source and a binary, the only links are tests.

* **Schemes.** The schemes in Lean and in Python (ten sets) and the single signer in Rust (two sets) each reproduce known answers of the reference code. The single signer in Rust also matches that code over 4,096 random and extreme keys, in its signatures and in its verdicts on altered ones ([differential.md](rust/results/differential.md)). The compact tables for one tree in Lean are compared with digests from the Python code.
* **Protocol.** The box, the callers, the signers and the honest coordinator in Lean are [run on transcripts](lean/README.md#comparison-with-the-rust-code) of the Rust code and send the same bytes, up to listed differences. Note 000006 compares the messages inside both MPC protocols on small programs of its own. The protocol in Python is not compared with Lean.
* **Hostile input.** The single signer's verifier and parsers, and the protocols in Rust, are [fuzzed](rust/fuzz/README.md).

## Assumptions

None of the assumptions is an axiom. Each but A6, which concerns the quoted first step, enters a theorem as the advantage of an explicit program, as an oracle of a game or as a stated hypothesis. A1, A4, A5 and the alternative in A3 concern adversaries of limited time.

* **A1.** Key-only forgery is hard. MQOM's case is argued from the MQ problem, with every hash function modelled as a random oracle and the cipher as ideal.
* **A2.** The last hash $H$ and the preceding hashes $g_j$ are independent random oracles, queried classically.
* **A3.** AES is an ideal cipher, and queries to it are classical. For SDitH, Mirath and RYDE, AES may alternatively be assumed multi-key pseudorandom on salted blocks. Bounds on the search of $\mathsf{sel}$ for SDitH and for MQOM with one tree model the hash from which the indices of the hidden leaves are derived as a random oracle (*random indices*), and hashed commitments model the hash they rely on in the same way.
* **A4.** Partial-guessing one-wayness (PGOW) for correlated trees, on the keys of $\mathsf{Gen}$ and with access to the cipher and to $\mathsf{XOF}_0$, which gives the AES keys for the equations, against $8(q'+26{,}078\,q_{\mathsf p})$ guesses for the fast set and in the time $t'$ of Theorem 12. The limit on time is needed: if these keys rarely agree, an exhaustive search for solutions wins with two guesses about half the time or more (`SearchWins`). Lemma 11 relates this game, and the MQ problem in A1 with any solution, to the uniform instances of the specification.
* **A5.** The PRF is multi-key secure, both message digests are collision-resistant, and none of the three calls $H$ or a $g_j$. The keys of the PRF, a seed for each honest signer and session and a pair key for each pair of honest holders, are uniform, independent and secret.
* **A6.** Everything Potluck's MPC assumes: an honest majority, private authenticated channels, and AES-CTR to produce the streams. The committee is fixed with the key and has at least $2t-1$ members, and the streams are new in each run.
* **A7.** Single use: every session is bound to one of three rules (a trusted log, a fixed quorum, or quorums large enough that any two intersect in an honest signer). The rule is fixed before the first answer and the callers of all honest signers follow it; before a signer answers, their records of the first approved message, or the log, are tested and written atomically, and are never lost or rolled back.
* **A8.** Fewer than $t$ parties are corrupt, and the corrupt set is fixed at the outset. A single key exists. It is generated in a single attempt, serves one parameter set, is shared once, and is used only within the protocol and by an honest owner, who makes each signature in one step with fresh coins. No party runs two sessions under one session name, and what a signer stores for a session stays unaltered.

## Trusted base

The proved claims rely on T1–T3, those on code also on T5; T4 bears only on the tests.

* **T1, the kernel.** Lean 4.34.1 with its three standard axioms and its core library. The proofs contain neither `sorry` nor `native_decide` and add no axiom. The kernel evaluates numerical values, including the fraction of admissible choices of hidden leaves. No statement depends on a partial or opaque definition of ours. One opaque constant of Lean's library lies beneath the statements, inside the error message of an indexing function that no definition uses (`lean/basis.txt`), and those about Rust code add the width of a machine word. Beyond a replay in Lean's kernel, two further kernels, con-leche and nanoda, as shipped with [Lean 4.35.0](https://github.com/leanprover/lean4/releases/tag/v4.35.0), recheck every declaration in `lean/Selection` and every theorem about Rust code with all their dependencies. Both accept them and reject planted faults. They read the proofs through Lean's exporter, from the same release, with [a few lines changed](../../tools/lean/README.md#other-kernels).
* **T2, the statements.** The folder `lean/Selection/Spec` must capture what the specifications and the paper mean. It is about 6,300 lines long and builds on around 130 lines of note 000006 about oracle programs and their probabilities, binary fields, polynomials, and lazy sampling. `lean/claims.lock` holds a hash of each statement with all definitions under it. The [checks](lean/README.md#checking-the-proofs) of axioms, recursion and hashes and the three kernels cover the files imported from note 000006 in the same way as the rest.
* **T3, the efficiency of reductions and simulators.** The model counts calls and places no limit on computation, which leaves efficiency to be confirmed by [inspection](#efficiency-of-the-reductions).
* **T4, Lean's compiler**, together with the AES, SHAKE and CTR_DRBG of [note 000014](../000014-standards/README.md), used for the known-answer tests and the comparison with the Rust code.
* **T5, the translation of Rust.** Charon, Aeneas, the models of Rust's library in Aeneas's Lean library, our models of the calls into note 000006's crates and of five functions of Rust's library, and the statements. Our models include the wiping of memory and treat the [guard](rust/README.md#timing-and-leftover-secrets) that clears registers, the stack and padding as a plain call. The statements add the encodings and the PRF, and take AES and SHAKE from the transcriptions of FIPS 197 and FIPS 202 in note 000014. Loops are least fixed points, with the width of an index left open between 32 and 64 bits. The translation and the models are run against the Rust code; small wrong changes to the code make the proofs fail ([ties](lean/ties/README.md#what-is-trusted)). These proofs import Mathlib.

### Efficiency of the reductions

A reduction could hide an unbounded search. The stage [`audit/spec`](lean/README.md#checking-the-proofs) rejects classical choice and the decision procedures for quantifiers that it knows, apart from the uses listed in `lean/basis.txt`, but a search written as a loop shows up only on inspection. Programs are read as sequential code, with one step per `bind`, and the lists that grow with a run (sampled values, sessions, requests, the callers' records, logged calls) as dictionaries and arrays. Under this reading the tables need a number of lookups per call fixed by the parameters, and memory proportional to the calls. The times in the paper, $t'$ among them, assume the same reading. Taken literally, as trees and lists, the programs need time at least quadratic in the number of calls, roughly $2^{159}$ steps for $q=2^{80}$. Five routines call for comment, and the last two are expensive as written.

* The collision finder makes two lookups per message.
* The reduction to PGOW finds sessions by the part of the salt that their keys share.
* The game's test of single use, run by the PRF distinguisher, compares all pairs of requests. `SingleUseInOnePass` proves it equal to a single pass that, for every request, makes a lookup per member of its quorum and one more.
* Each run of $\mathsf{sel}$ (for a session, an accepted request of round 2 or a signature of the owner) may try up to $2^{32}$ counters. The call counts for MQOM exclude the calls it makes, and the counts for both schemes exclude the calls of the other hash functions. For an ideal cipher, with random indices for SDitH and for MQOM with one tree, `SelWork` bounds the probability that it tries more than a given number of counters on a given row.
* The lazy cipher of Lemma 11 enumerates all free blocks, whereas an implementation samples by rejection.

### Models

Probability is modelled following note 000006. This development defines the games, the cipher and the schemes on top of core Lean. Trust in these definitions comes from inspection, from statements pinning down how the games, budgets and oracles behave, and from tests ([evidence](#evidence-that-the-statements-have-content)). Theorems in [note 000222](../000222-security-games-against-vcvio/Games/N000008/README.md) relate them to VCVio, a Lean library for cryptographic games, and to Mathlib:

* key-only forgery, the random oracles and the uniform MQ problem are equal to those of VCVio, and the ideal cipher to Mathlib's uniform law on families of permutations;
* the game pre and the threshold game contain VCVio's existential forgery, and with the other functions fixed, Theorem 2 is restated there for forgers against an owner who signs alone;
* the PRF assumption has many keys and implies VCVio's for the masks; its term in the bounds is a sum of VCVio's advantages under one key;
* the bounds over an ideal cipher for the full protocol, and those for a single MQOM signer, are restated for standard forgers against the owner that call the cipher.

### Loop bounds

Since programs are finite, every loop is bounded. The bound is relevant whenever hitting it could leave a claim empty. `lean/basis.txt` classes the recursions on a number under the statements; a check fails if it finds an unlisted one.

| Loop | Bound | Behaviour at the bound |
| --- | --- | --- |
| The search for a counter | $2^{32}$, the schemes' counter | There is no signature, and the bounds cover this case. In the ICM, with random indices for SDitH and for MQOM with one tree, it has probability at most $2^{-1000}$ for each of the ten sets, even on a row chosen with knowledge of the cipher and the hash functions (`Signs`) |
| Rejection sampling in SDitH's key generation | $2^{26}$ blocks | Enough, for every permutation (`EnoughWords`) |
| The shape of MQOM's one tree | a stated depth for each set | Enough for all leaves (`TableReleases`) |
| Filling a path in MQOM's one tree | the spare places | All are used, so a path has its full length (`PathLength`) |
| Recovery from MQOM's one-tree table | depth plus one rounds | Enough (`CompactRecovers`) |
| Sessions with one salt in the PGOW reduction | the first $\nu$, a parameter of Theorem 12 | The bound includes the loss |
| Sessions for the distinguisher of Theorem 2(b) | $q_{\mathsf p}$ | Not reached within the budget |
| Multiplication and reduction of polynomials | the bit length of an operand | Not reached, as note 000006 proves |

## Limitations

* **The MPC step.** Corollary 5, the MQOM program, its listings and the streams have no formal statement. In the Lean model, a dealer and $\mathsf{Pre}$ run inside the box, each session is a single call, pair keys are provided, and there are no helpers. For SDitH, $\mathsf{Gen}$ is that of the reference code and, as in the specification, expands the positions from a seed; the paper instead lets the MPC draw them from uniform bits.
* **Key-only forgery.** No theorem in this development bounds it. Theorem 5.1 of the MQOM specification is applied on paper, together with its call count and the rule by which the key-only forger gives up if $\mathsf{sel}$ takes too many calls.
* **Time and budgets.** The games capture refusals but not timing, and the time $t'$ of Theorem 12 is not formalised. Budgets hold on every path. Hence, for SDitH with grinding by the cipher, the coordinator's budget for one signature includes three runs of $\mathsf{sel}$ at $2^{33}$ calls each, a term of approximately $2^{-90}$ in the bound.
* **The PRF and the digests.** The composed bounds treat the PRF as a fixed function independent of the cipher, and the digests make no counted calls to it.
* **Encodings.** The protocol's signatures, keys and messages are represented as structured values. The last hash takes $\iota$ and $\mu$ as separate arguments, and each hash function of a scheme is an oracle of its own. That the hashed strings determine these arguments, and that the domains of $H$ and the $g_j$ are apart from the others, is argued in Section 3.1 of the paper. Parsing appears in the tests and, for the crate mqom, records and presignatures, in `lean/ties`; conditions C1–C8 are not stated formally.
* **Mirath and RYDE** are neither defined in Lean nor implemented in code.
* **The code.** The Rust code runs on x86-64 only. Taint tracking and timing tests hold for the builds, processors and inputs [listed](bench/ct/README.md) and do not cover files or channels. Clearing secrets from registers, the stack and the padding of values returned by value is a best effort, tested on release builds; freed memory needs the wiping allocator ([details](rust/README.md#tests)). The Python code claims nothing about timing or wiping.

The games do not cover quantum forgers, strong unforgeability, adaptive corruptions, multiple keys, resharing, the higher security levels, side channels, or faults.

## Evidence that the statements have content

| Model | Evidence | Not shown in Lean or by tests |
| --- | --- | --- |
| Random oracles, ideal cipher | Among three calls, equal points get equal values and others independent ones (`RandomOracles`); the cipher is uniform on families of permutations (`CipherUniform`) | |
| The game pre, key-only forgery | A small scheme, Schnorr's protocol with an oracle for the group, has perfect simulation (`ToyHypotheses`) and a bound below 1 for one presignature and forgers that do not call that oracle (`ToyHidden`); without a hidden value a birthday search wins (`ToyPublic`) | An instance whose last hash has a counter |
| Figure 1, callers, key check: wins and losses | Honest runs sign. $t$ corrupt holders, a PRF that returns zeros and colliding digests win. A guessed MAC wins with probability $2^{-\lambda}$ for $t=1$ and an empty hidden value. Tags of degree 3 or 4 on two elements have a shift that passes for every secret point of the tag | |
| The same: instances | The hypotheses hold for any $n<2^{128}$ and $t$ (`Instance`). For the small scheme with random functions as PRF, one presignature, messages of 256 bits and a forger that does not call the group oracle, the bound is below 1 with no advantage in it (`ToyThreshold`) | |
| The same: code | The definitions send the bytes of the Rust code on 14 transcripts and differ from it after each of 35 planted changes | A comparison with the Python code or the symbolic models; stores on disk and the parsing of requests |
| Games on trees | Constant and keyless functions fail; small signers meet the suppositions, and others show that the last three of the five suppositions of `HiddenCalls` are needed; guesses come within a constant factor of the main term | That the smaller terms are needed; a guessing distinguisher for SDitH itself |
| PGOW, MQ | $Q$ guesses without the instance win with probability at most $Q2^{-128}$. Guesses that win PGOW distinguish, also if they are computed with the cipher (`KeyGuessing`). With random keys for the equations, an exhaustive search for solutions distinguishes one session with advantage at least $1/2-2^{-100}$, while the other terms of Theorem 12(a) for $\nu=4$ are at most $2^{-100}$ (`PgowNeeded`). A solver wins MQ | |
| MQOM, SDitH | Keys and signatures equal those of the reference code on 20 known answers, from both tables for one tree and from the compact table, the only one defined, for correlated trees. Altered signatures are refused, and so are inadmissible counters (`Refusals`); `AcceptedMeans` gives what the verifier of SDitH has tested | Soundness of the verifier; altered fields on the larger sets; the rejection loop of key generation and a failure of $\mathsf{sel}$ on test inputs |
| Numbers | For SDitH the numeric terms of the whole bound are below 1 up to $2^{123}$ calls (`DeployedLevel`). The honest coordinator meets the budgets, for SDitH and correlated trees (`CoordinatorMeets`) | |

Because key-only forgery appears as a term, no bound relies on the verifier being sound, and every proof could go through even for a scheme that hashed fewer values or enforced weaker constraints. Only the known-answer tests link these parts to the schemes, through their reference code. Where the specification of SDitH and its reference code differ, the definitions follow the code; [code/schemes/README.md](code/schemes/README.md) lists the places.

Of 1,622 changes to the definitions and statements, all but 36 break a definition, a known answer or a proof; [lean/README.md](lean/README.md#checking-the-proofs) explains the rest. A failed proof shows that the line is used, and not always that the altered statement is false.

## Reading guide

Selection signatures and their theorems take up around 1,200 lines under `lean/Selection/Spec`, divided among `Scheme`, `PreGame`, `Single`, `Owner`, `Protocol`, `Threshold`, `ThresholdReduction`, `KeyCheck`, `Callers`, `ThresholdStatement` and `Composition`. `HiddenKinds` begins with the game in which the owner presigns by another algorithm. [lean/README.md](lean/README.md#what-to-read) gives a reading order.

## Running the checks

[REQUIREMENTS.md](REQUIREMENTS.md) lists the tools and all commands; [lean/README.md](lean/README.md#checking-the-proofs) gives the time and memory of each part of the proofs.

    ./check.sh quick      # counts, constants, tables, known answers, tests in Python and stored records
    ./check.sh one        # Theorem 2(a), from source: 2 minutes
    ./check.sh full       # programs, paper, Rust tests, sanitizers, taint tracking and all proofs: about 16 core-hours, 16 GB
    ./check.sh mutants    # changes of the code and of the definitions: about 90 core-hours
    ./check.sh timing     # timing tests on the processor at hand

[results/](results/) holds the records of `full` and `mutants`, and [bench/ct](bench/ct/README.md) those of the timing tests.
