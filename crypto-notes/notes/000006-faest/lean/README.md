# FAEST and threshold FAEST in Lean 4

This folder proves 519 statements in around 180,000 lines of Lean 4, 7,700 of which are generated tables. Results make up 263 of the statements, and the remaining 256 check the games, models and hypotheses. The results deal with the unforgeability of FAEST v3.0 and of our variant FAEST′, which hashes the message last, against classical and quantum forgers, and with the security of Potluck, our threshold protocol for FAEST′, and of its MPC protocols for three parties and for larger committees, each reduced to stated assumptions. No proof uses `sorry`, an added axiom or `native_decide`.

AES and SHAKE128 are imported from [note 000014](../../000014-standards/README.md), which transcribes FIPS 197 and FIPS 202; beyond core Lean, these proofs import nothing else. Defined here are finite fields, probability, quantum programs with rational amplitudes, random oracles, ideal ciphers, Rijndael with blocks of 192 and 256 bits, and a network scheduled by the adversary. We transcribed the scheme from the FAEST specification. The proofs build on [the proof paper](../faest-v3-security/README.md) for v3.0 and [the Potluck paper](../potluck/README.md), each crediting the published lemmas and protocols it adapts, and the Lean theorems have their own constants.

The theorems concern these models. Comparing the signatures of the v3.0 model with those of the reference code tests whether the model is FAEST. The case that the games are the intended ones comes from reading, statements that pin down what each game does, tests, and [proofs that tie many definitions to outside references](../SOUNDNESS.md#models). These folders model no processor or programming language. A separate project, [ties](ties/README.md), proves that the single signer in Rust, given its coins, and the verifier compute those of the model, with AES, SHAKE and field arithmetic taken as models. No other theorem concerns the Rust or Python code, and only [tests](TESTS.md) link the rest of it to the models.

Running time is not formalised. The MPC theorems fix every hash the MPC computes; they are not composed with the random-oracle bounds for a single signer. Results without a Lean counterpart include resharing, universal composability of Potluck, the proof paper's repairs to four steps in the specification's proofs and [the third paper](../schnorr-tricks/README.md), on analogues of Schnorr constructions. [SOUNDNESS.md](../SOUNDNESS.md) defines [the terms](../SOUNDNESS.md#terms) and [the assumptions A0 to A9](../SOUNDNESS.md#assumptions) used below, and sets out the trusted components and the evidence for each model.

Some definitions and statements do not mention the scheme and can serve other proofs: the programs with oracles in `Faest/Spec/Prob` and `QProb`, the lemmas `AvgO2H` (one-way to hiding on average) and `Resample` (resampling of an ideal cipher) on ciphers under quantum calls, and the MPC theorems `Three.Secure` and `SecureShamir`. The random oracle's queries carry FAEST's domain labels, and the files of the lemmas and MPC theorems import the scheme, so reuse means requiring the whole package. [Note 000008](../../000008-threshold-mpc-in-the-head/lean/README.md) does this for the classical programs, the fields and their lemmas.

## Coverage

Each folder places its definitions and statements in a `Spec` directory, apart from the proofs; its `Laws` subfolder contains proofs that are passed to definitions as arguments. A presignature is the data that a FAEST′ signer computes before the message is known.

| Folder | Result | Paper | Lines; in `Spec` outside `Laws` |
| --- | --- | --- | --- |
| `Faest` | Unforgeability of FAEST v3.0 for all twelve sets, security levels, ideal-cipher bounds, an oracle separation | [A Security Proof for FAEST v3](../faest-v3-security) | 83,700; 13,300, of which 7,700 are generated tables |
| `Potluck` | Unforgeability of FAEST′, and of Potluck when an ideal functionality prepares the presignatures and none is used for two messages | [Potluck: Threshold Signatures from FAEST](../potluck) | 39,700; 5,200 |
| `Rep3` | A three-party MPC replaces that functionality, for a fixed hash and at most one corrupt party, at the 128-bit level | The same | 27,800; 5,100 |
| `Shamir` | The same for $t$ of $n\ge 2t-1$ parties, fewer than $t$ corrupt | The same | 29,200; 3,500 |

The definitions are executable. With SHAKE as the hash, the signer for v3.0 gives the same bytes as the FAEST team's reference implementation on 36 vectors over all twelve sets.

## Form of the statements

The scheme is a program on bit strings, down to the rounds of AES and the layout of a signature. A forger has unbounded computation but a bounded number of oracle queries. `Faest/Spec/Wire.lean` defines the game for existential unforgeability:

    probROM do
      let (k, pk) ← C.keyGen
      let ((msg, σ), signed) ← (A pk).simulate (C.wireOracles det k pk) []
      let ok ← C.verifyBits pk msg σ
      pure (ok && !(signed.map (·.1)).contains msg)

No assumption is an axiom. From any forger, `EufCma` builds an inverter for the public key, an adversary against the seed tree and, for the Even–Mansour variant FAEST-EM, an adversary against the injectivity of the leaf commitments. It bounds the forger's success probability by their advantages plus statistical terms, up to a factor $1+\eta$ for a small $\eta$, the slack in the assumption on the tree. The other unforgeability theorems also name their reductions, and "from an assumption" below has this sense. The quantum bounds for v3.0 take square roots of the advantages. A few bounds enter as hypotheses, namely one on all the tree distinguishers in `TightStatement` and two on guessing, A5 and `StemBound`. The `Resources` statements bound oracle calls of the reductions, whose efficiency is otherwise read from their code.

A security level needs values for the advantages: hypotheses about AES, or bounds proved on average over an ideal cipher. The latter say nothing about a fixed cipher. Even the levels with an ideal cipher take the value for the public key (A0 or A1 below) as a hypothesis.

## Checking the proofs

The checks run on x86-64 or arm64 Linux and need Lean 4.34.1 (installed by `elan` from `lean-toolchain`), bash, Python 3.11 and the folder of note 000014 beside this note, whose modules they cover as far as they are imported.

    Test/run.sh build
    python3 ../../../tools/lean/check.py audit spec built basis lock
    python3 ../../../tools/lean/check.py replay
    LEAN435=/tmp/lean-4.35.0-linux python3 ../../../tools/lean/check.py kernels --all

`../check.sh full` runs these commands and the [tests](TESTS.md). `JOBS` sets the number of parallel jobs. The build takes about 100 minutes of processor time.

[Challenge.lean](Challenge.lean) groups the 263 results into 46 claims and imports only `Spec` files. [Solution.lean](Solution.lean) proves the claims under the same names. [claims.txt](claims.txt) names the 256 checks of games, models and hypotheses and the theorems of the tests as witnesses. The programs in [tools/lean](../../../tools/lean/README.md) are common to all notes.

| Check | What it shows here |
| --- | --- |
| `audit` | All 48,000 theorems use only `propext`, `Classical.choice` and `Quot.sound`. No claim rests on a definition in `Laws`. The one opaque constant under a statement builds the text of a panic in Lean's core library. |
| `spec` | The claims rest only on definitions in `Spec` and in the files `Basic`, `Fips197` and `Fips202` of note 000014. These files import only each other and core Lean, and every closed proposition in them is proved. [basis.txt](basis.txt) lists their notations, their instances besides `Decidable`, `Repr` and `SizeOf`, their classical searches and the one predicate that no claim or witness reaches. |
| `built` | A constructor, definition or existence theorem builds each inductive type in a statement, as far as a search by head symbol shows. |
| `basis` | basis.txt classes each recursion on a number that the check finds under a statement, and names the theorem behind each bound on steps. [SOUNDNESS.md](../SOUNDNESS.md#loop-bounds) discusses the bounds. |
| `lock` | Each claim and witness, with the definitions under it, has the hash in [claims.lock](claims.lock). |
| `replay` | Lean's kernel accepts every compiled module again. |
| `kernels --all` | con-leche and nanoda, two kernels other than Lean's, accept every declaration with all that it rests on, and refuse planted faults. The run takes about 50 minutes. |

The two kernels come with the release of [Lean 4.35.0](https://github.com/leanprover/lean4/releases/tag/v4.35.0), together with the source of the exporter, which is built with Lean 4.34.1; the Lean of that release is not run. With curl and zstd:

    r=lean-4.35.0-linux   # lean-4.35.0-linux_aarch64 on arm64
    curl -L https://github.com/leanprover/lean4/releases/download/v4.35.0/$r.tar.zst | tar --zstd -x -C /tmp

## Index of statements

Comments cite the papers by LaTeX label, such as `thm:rep3`, and the code in [../potluck/rust](../potluck/rust) by crate (`tf-*`) or file. The file headers state the scope of the statements and their differences from the papers.

### FAEST v3.0

The main files of `Faest/Spec` are `Scheme`, `Wire`, `Games` and `Statement`, plus `QProb`, `QGames` and `QStatement` for quantum forgers. The theorems cover one key, randomised and deterministic signing with randomness $\rho$ of $\lambda$ bits, the security parameter, and any constant tables with the properties that the proofs use (`TablesOK`). A0 to A5 are named as in the proof paper. For FAEST-EM-192 and FAEST-EM-256, AES includes Rijndael with larger blocks.

| Statement | Content |
| --- | --- |
| `EufCma`, `SufCma` | Unforgeability in the random oracle model, from one-wayness of the public key (A0) and hiding of the seed tree (A2\*). FAEST-EM also needs almost injective leaf commitments (A3), which is not efficiently falsifiable. Strong unforgeability adds second preimages in the tree (A4), for a verifier that rejects every string of the wrong length. `ChosenRho` lets the forger choose $\rho$. |
| `EufCmaMU`, `SufCmaMU`, `EufCmaPRP`, `EufCmaAES` | A2\* can be replaced by multi-user security of AES under hashed IVs (the PRF form of A2) or, for existential unforgeability, by single-key PRP security, which for the six non-EM sets also replaces A0. The single-key loss is linear in the number of signatures; at the 128-bit level we estimate that it leaves no bound beyond $2^{51}$ to $2^{53}$ signatures. |
| `QEufCma`, `QSufCma` and variants | Both notions in the quantum random oracle model, with classical signing queries, from a pseudorandom public key (A1) in place of A0, and a bound on guessing the first correction vector (A5). Here $\rho$ is uniform, a public constant or a fixed secret, and never chosen by the forger. `QCmaG` and its variants state A5 as a game. `EufCmaAES` has no quantum counterpart. |
| `Concrete` | If each reduction's advantage against AES is at most the bound proved for an ideal cipher, a classical forger, existential or strong, with $2^{64}$ signatures succeeds with probability at most $1/2$ up to $2^{121.6}$, $2^{185.7}$ and $2^{249.7}$ calls to each hash and to the cipher from A2\*, and at most $0.99$ up to $2^{122.6}$, $2^{186.6}$ and $2^{250.6}$. From A2 the figures are about one bit lower. |
| `IdealOW`, `IdealPRG`, `IdealMU`, `IdealTree`, `IdealInj`, `IdealSPR`, `IdealPRP`, `IdealUnguessable` | Bounds on A0 to A5, A2\* and PRP security for an ideal cipher. `QIdealTree` and the rest of `QIdealCipher` treat calls in superposition, for all but A0 and A5. |
| `ForgeryIdeal`, `LevelsIdeal` | With an ideal cipher in the pseudorandom generator and its calls counted, only the inverter's advantage remains, and the levels from A2\* hold if it obeys the value for A0. The one-way function stays AES, independent of that cipher, although FAEST and FAEST-EM-128 use one AES for both. |
| `SeparationOracle`, `Separation`, `SeparationAny`, `SeparationTree` | A limit on classical proofs from single-key security that hold relative to every oracle, described below the table. |
| `ConstraintsExact`, `ConstraintsDegree`, `RegenTablesOK`, `KeyLoop` | The AES constraints hold exactly for the extension of a valid key and have degree 7, the regenerated tables satisfy `TablesOK`, and key sampling equals the specification's rejection loop. |
| `RijndaelIsAES` | With four columns, the key schedule and the cipher of Rijndael, whose rounds give the witness, are those of FIPS 197. |
| `Correctness`, `SomeSignFailsUnbounded`, `QSomeSignFails` | Honest signatures verify. Against any classical or quantum forger, the probability that some signing query finds no counter is at most $2^{-3000}$. |

Relative to the explicit oracle of the separation, the cipher of the generator is a single-key PRP with advantage at most $1.5\,T/2^\lambda$ for $T$ calls, while with enough signatures A2\* fails and an explicit forger wins (`BrkAttack`). A classical bound valid relative to every oracle therefore loses about $2^\lambda/T$ on its PRP term, unless its other terms exceed $0.03$, where $T$ counts the calls of its distinguishers when they run this forger. If these are the calls of the forger and of a signer of $2^{64}$ signatures, at the 128-bit level, a bound for A2\* with an additive term of at most $0.02$ loses at least $2^{44.8}$ (`SeparationNumbers`). The proof of `EufCmaPRP` belongs to this class (`HybridRelativises`).

Further statements rule out vacuous readings: finding a key wins the games (`Winnable`, `QKeySearch`), the budgets count queries (`QueriesCounted`), and the hypotheses can be met (`Hypotheses`, `ConcreteHypotheses`, `QRowsWitness`). The quantum games agree with the classical ones on classical forgers (`QExtends`, `QCoherent`), one superposition query solves Deutsch's problem (`QDeutsch`), and unitary programs lose no weight (`QTotal`). The `Sanity` files and the end of `Separation` contain such statements for the assumption games and the cipher models.

### The quantum figures

Under the hypotheses named below the table, a quantum forger with $2^{64}$ signatures succeeds with probability at most $1/2$ if it makes no more queries to each hash than the table lists, besides the two per signature that give its IV (`qBudget`). Grover's key search costs $2^{64}$, $2^{96}$ and $2^{128}$ queries. The gap is a loss in the proofs, and no known attack matches it.

| Signing | 128 | 192 | 256 |
| --- | --- | --- | --- |
| Randomised, on distinct messages | $2^{50}$ | $2^{81}$ | $2^{113}$ |
| Randomised, with any number of repeats | $2^{40}$ | $2^{72}$ | $2^{104}$ |
| Deterministic, as specified | $2^{29}$ | $2^{54}$ | $2^{76}$ |

`QConcrete` and `QSufConcrete` prove the table under hypotheses that give each advantage a heuristic value for AES. `QLevelsIdeal` proves it for both notions with an ideal cipher in the generator, the setting of `ForgeryIdeal`. There A2 to A5 take proved values, and only the value for A1, the main term, is a hypothesis. The proof paper's own bounds, with other values, give $2^{53}$, $2^{42}$ and $2^{32}$ for FAEST-128s. These conditions apply; for details, see the header of `QStatement`.

* For AES itself the value for A5 is too small to test. With the trivial value 1 the bounds give nothing from about $2^{42}$ signatures (evaluated in `Test/Figures.lean`).
* The figures use A2 or A2\*. With this many signatures, single-key security gives no bound at the 128-bit level.
* The entries count classical hash queries like those in superposition. With a separate budget for each hash in place of one entry for all, and the same values of the advantages, which is plausible since the reductions answer classical queries classically, the bounds also stay at most $1/2$ for a forger that verifies $2^{51}$ signatures, and for one that verifies all of them at the two higher levels. From $2^{56}$ verifications on, they exceed 1 at the 128-bit level (evaluated in `Test/Figures.lean`).
* Each entry also bounds the forger's quantum work on AES. The reductions' simulation of the signer counts as classical work, with a budget of its own; at the 128-bit level it costs more than Grover's search from about $2^{46}$ to $2^{49}$ signatures on.
* The reductions are allowed $2^{72}$ to $2^{79}$ entries of quantum-accessible memory and a free quantum oracle, whose removal from A1 takes a quantum PRF or a $2q$-wise independent function. An estimated charge for the prover that they run lowers each exponent by 2 to 9.

The quantum figures for FAEST′ below count work in the same way unless noted, with no further hash queries for the IVs.

### FAEST′ and Potluck

The main files of `Potluck/Spec` are `Scheme`, `PreGame`, `Protocol`, `StaticGame`, `StaticStatement` and `SingleClosed`, for all twelve sets. [SOUNDNESS.md](../SOUNDNESS.md#terms) defines batches, the compact form, helpers, owners and pair keys. The single-signer bounds need `TablesOK`. The quantum ones, `Unpredictable` and the compositions that use them also need `WtreeInjective`, and those of `TightStatement` and `TightIdeal` need `ModuliIrreducible` as well. These are two more properties of the tables, and the regenerated tables meet both (`RegenTablesInjectiveIrreducible`).

Key generation is ideal, and presignatures come from an ideal functionality, the arithmetic black box (ABB), which the Lean files call the box. Any $t$ of $n$ parties can sign; fewer than $t$ are corrupt. In the games no session identifier serves two presignatures, and honest parties never lose or roll back their state. A signer consents to a message by answering the first round. The games count a forgery only under *single use*: the *callers* (the signers' own applications) never complete requests for two messages on one presignature, where a request is complete once every member of its quorum that is never corrupted has answered the first round. A request that looks failed may therefore be complete, since the members that did not answer may be corrupt or be corrupted later.

| File in `Potluck/Spec` | Content |
| --- | --- |
| `StaticStatement`, `QuantumStatic` | For every fixed hash and pseudorandom function (PRF), forging against the protocol reduces to forging against a single signer with presignatures, finding a collision in the message hash, or distinguishing the PRF (`Static.Unforgeable`, `Static.QToPre`). Corruptions are static, and the encoding in which the tree is shared must release nothing that depends on its hidden nodes (`Code.Safe`). Sharing every node satisfies this, as does sharing the short list of linear combinations of the compact form (`CodesAreSafe`). |
| `ThresholdStatement`, `QuantumThreshold` | The same under adaptive corruption without erasures, if the PRF is a random oracle with classical queries only, and without batches or the compact form. |
| `SingleUse`, `Deployment` | Under the conditions below, each of three rules gives single use, and callers can enforce two of them. |
| `SingleStatement`, `SingleClosed`, `Levels`, `NoCounter` | FAEST′ with presignatures is existentially and strongly unforgeable in the random oracle model, from the assumptions of v3. It has the same levels under the values assumed in `Concrete` (`PreConcrete`). A counter is missing with probability at most $2^{-2600}$ (`PreSomeSignFails`). |
| `QuantumStatement` | Both notions in the quantum random oracle model, for a key used only through presignatures. It uses A1, A3 and A4 as for v3, and single-key security of AES with a loss linear in the number of presignatures, but not A5. |
| `QuantumSign` | The same with ordinary signatures beside presignatures, and a term for equal leaf commitments. |
| `TightStatement`, `TightIdeal` | For forgers with unitary gates, A2\* over many trees replaces single-key security and the loss is polylogarithmic. |
| `Statement`, `QuantumStatic`, `QuantumThreshold`, `TightStatement` | The compositions down to these assumptions and, for static corruptions, the PRF. The quantum ones are for a key used only through presignatures. In all of them the ABB calls the random oracle, something no MPC protocol can do. |
| `BlackBox`, `BlackBoxPred`, `BlackBoxThreshold` | A loose composition for classical forgers. Four hashes are random oracles that the ABB does not call, and the rest are fixed. It assumes that AES is a PRP and that ordinary FAEST′ is unforgeable in that model, which no theorem here proves. The PRF is a term (static corruption) or a further random oracle (adaptive), as in the first two rows. |
| `BlackBoxV3`, `WideCounters` | Classical attacks that use only ordinary signatures of one FAEST′ key transfer to randomised v3. |
| `Binding` | Against classical adversaries, a signature is bound to one message, even for a malicious key. Two hashes are random oracles; the others may be fixed. |
| `UnmodifiedClosed`, `UnmodifiedDirect`, `UnmodifiedROM` | v3 has the closed-form classical bound of FAEST′, and direct signing, in which the entire v3 signer runs inside the ABB, reduces to the unforgeability of v3. |
| `Counters` | When the signer's search for a counter fails, under a fixed hash and under a random oracle. |

*Single use.* The three rules say that in a session honest signers answer only for (a) one message, (b) one quorum, or (c) quorums of at least $(s+t)/2$ of the $s$ signers. Rules (b) and (c) need signers that keep records, so that each answers for one digest in a session. `RulesSuffice` bounds all forgeries up to the probability that a session follows no rule, an event a forger can bring about. When records are kept and all callers enforce (b) or (c), with the rule, and the quorum under (b), fixed by the session identifier, every forgery by a classical forger counts (`CallersSuffice`, `Static.CallersSuffice`).

*Quantum figures.* At the 128-bit level and under heuristic values, the bounds stay at most $1/2$ up to these numbers of queries.

* From single-key security: $2^{44}$ for $2^{20}$ presignatures and $2^{38}$ for $2^{32}$ (`QPreNumbers`).
* From A2\*, for $2^{64}$ ordinary signatures alone: $2^{50}$ for randomised signing of distinct messages and $2^{26}$ if the forger chooses $\rho$ (`QSignNumbers`).
* From `TightStatement`, for a key used only through presignatures: $2^{50}$ for up to $2^{64}$ presignatures (`Tight.Numbers`), or for $2^{50}$ sessions and requests under static corruptions, with a PRF advantage of at most $1/32$ (`Tight.ThresholdNumbers`).
* From `TightStatement`, with at most $2^{28}$ ordinary signatures beside the presignatures, whose cipher calls count as quantum here: still $2^{50}$ (randomised, distinct messages), or $2^{25}$ if the forger chooses $\rho$ (`Tight.SignNumbers`).

The games of `TightStatement` show the forger the signer's counter in Round 2, so a signature costs it no search. It costs one digest and, in the compact form, one IV and the expansion of the revealed nodes, which counts as classical work. Taking $\eta=0$ in A2\*, as this file does, adds $2^{-28.5}$ to the heuristic bound at every level. Its figures also hold, with $2^{27}$ for $2^{28}$, if AES is assumed to meet the value proved for the tree with an ideal cipher; the added term is then $2^{-6.5}$ at 128 bits and $2^{-21.5}$ above. The figures of `QSignNumbers` hold at the proved value too (`QSignNumbersIdeal`).

*Transfer to v3.* Five hashes are random and six fixed. Key recovery transfers as it is, and strong forgery loses a factor of up to about $q/2^{31}$ for $q>2^{31}$ queries to the hash of the third challenge. Both require an entropy hypothesis (`StemBound`), which the Potluck paper bounds assuming two additional hashes are random. The transfer does not compose with `SufCma`. Its target is v3 with a counter of 32 or more bits, whose signer tries $2^{32}$ counters and misses with probability at most $2^{-3000}$ (`WideSignFails`).

*Direct signing.* For classical forgers, static corruptions and a fixed hash, the reduction is to the unforgeability of v3 under that hash, plus terms for collisions, a missing counter and, in every run, a PRF with a $\lambda$-bit key (`DirectUnforgeable`). An owner who keeps the key signs beside the runs only with a uniform $\rho$. If the ABB calls the random oracle, the bound is closed and has no PRF term (`DirectClosed`).

*Counters.* A hash function *has counters* if an admissible counter follows every string that the signer can put before it; there is one such property for v3 and one for FAEST′. A search fails exactly when no counter is admissible (`SearchIsExact`), so under such a function no call fails in v3, direct signing, FAEST′ or Round 2. An event that needs a function without counters has probability at most $2^{-3000}$ (v3) or $2^{-2600}$ (FAEST′) under a random oracle. For classical events this holds also if only some hashes are random, $H_2^3$, the hash of the third challenge, among them (`FewHashesLackCounters`, `FewMixedHashesLackCounters`). The same bounds on a failed call follow for classical and quantum forgers (`DirectFails`, `QPreSomeSignFails`, `Round2Fails`, `Static.Round2Fails`).

The `Sanity` files show that the protocol signs, that $t$ corruptions win, that the textbook games are special cases, and that the rules are needed, as are three terms of the quantum bounds for existential forgery in the non-EM sets.

### The three-party MPC

`Listing`, `Network`, `Worlds`, `Check`, `Party` and `Statement` in `Rep3/Spec` define the protocol and its security. `Programs`, `RealGame`, `Composition` and `EndToEnd` define the use of the protocol for signing. A *listing* is a program expressed as instructions for the MPC; the parameters for checking its products make up a *plan*; and the shared randomness that parties draw comes from *streams*, which the real protocol instantiates as AES in counter mode. A check works on *blocks* of 512 terms, and is *early* if it runs because many products are unchecked. Channels are ideal, and at most one party is corrupt. Key generation gives up after 64 candidates for the key; the theorems hold for any other number.

| Statement | Content |
| --- | --- |
| `Three.Secure` | With uniform streams and a static corruption, one instance realises the ABB, with abort and with error $170/2^{128}$, for every valid finite listing, valid plan of its checks and injective form in which published values are hashed. The code's form qualifies (`ImplementedFormKeeps`), and so does its plan if it records all products in at most $2^{20}$ blocks (`ImplementedPlanValid`). |
| `Three.Finishes`, `Three.RarelyStops`, `Three.PresignRarelyStops`, `Three.KeyGenRarelyStops` | If they join with one identifier and their messages are delivered, three honest parties all output or all stop, and with a uniform stream they stop with probability at most about $2^{-64}$ for each check. Presigning has one or two checks besides the early checks of its schedule, and key generation has one for each candidate and two more. |
| `E2E.Unforgeable` and three variants | Without an ideal ABB, forging against a 2-of-3 group, or a 2-of-2 group with a helper, reduces to forging against a single signer with presignatures, finding a hash collision, or distinguishing the PRF or AES in counter mode. Adaptive corruption loses a factor of 4. |
| `E2E.CallersSuffice` and four variants, `E2E.UnforgeableBehindCallers` | Behind callers that never lose their records and all enforce rule (b) or (c), with the rule, and the quorum under (b), fixed by the session identifier, single use is not required. A caller approves one digest for a session, and writes its record in the step in which the signer answers. It records every request that it approves, as in the paper, or only those that the signer answers, as in the code. |
| `E2E.FromOrdinary` | The composition with `BlackBox`, for classical forgers and a static corruption: with four random oracles outside the MPC, the bound rests on the two assumptions of `BlackBox`, the PRF and counter mode. The PRP term loses $112N$ for $N\le2^{32}$ signatures and presignatures and $2^{80}$ queries to each oracle (`FromOrdinaryNumbers`). |
| `E2E.NoCallFails`, `E2E.OracleCallFails` | Neither Round 2 nor an owner misses a counter under a hash that has counters. In the game of `E2E.FromOrdinary`, some call does with probability at most $2^{-2600}$. |
| `PresignListingValid`, `KeyGenListingValid`, `E2E.OurListingsQualify`, `E2E.TuningsExist` | Explicit listings for the four 128-bit sets, with SHAKE128 inside the MPC, meet the hypotheses for some length of the streams. |
| `E2E.KeyGenLaw` | With $n$ candidates no key is generated with probability $4^{-n}$, and otherwise the key and its shares have the law of the ideal ones. |
| `E2E.StreamsAreShort`, `E2E.StreamBudget`, `E2E.SlackSuffices`, `E2E.OurStreamsArePriced` | These listings read short streams, and at such lengths the term for counter mode is at most an advantage against random permutations. |
| `E2E.IdealStreams` | A bound on that advantage for an ideal cipher. |
| `E2E.Example` | The static bound in numbers, for EM-128. |

*The setting.* `E2E.Unforgeable` and its variants take the four 128-bit sets, a fixed hash, valid listings and plans, fresh seeds for the streams of each instance, ideal distribution of the pair keys and of an owner's shares, and single use, with classical or quantum forgers. The MPC needs a fixed hash, so none of these theorems is composed with the single-signer bounds in the random oracle models. `RealSanity` and `AdaptiveSanity` show that an honest run outputs the single signer's signature unless the MPC stops, key generation gives up or no counter works, and that a leaking protocol loses as often as the key's owner can sign. `RequestPins` pins down how the game passes on messages and counts requests.

*Lengths of the streams.* The MPC can [save rounds](../potluck/rust/docs/protocols/fewer-rounds.md) by publishing wires under random *masks*, and near the root by evaluating layers of S-boxes in *pairs*; the *round price* sets how much traffic it spends on this. With the arithmetic of the implemented check, one product in each gate and no masks, the listings read at most $2^{27}$, $2^{28}$, $2^{30}$ and $2^{31}$ bits of a stream for each presignature of EM-128f, 128f, EM-128s and 128s. They read twice as many with masks on any layers and on $H_5$, the hash that the MPC computes, if pairs of layers occur only in the top seven levels of the trees. A round is one layer, cut after every $2^{25}$ products. An early check follows any rule that waits for $2^{27}$ bits of unchecked products and acts beyond $2^{31}$, and no check has more than the $2^{20}$ blocks that the code admits. The lengths add up over the sessions. The choices of the code at the round prices `low` (the default of the command-line tool `tfaest`) and `high` are of this kind: `E2E.SettingsFit` checks those that a Rust test reads for one presignature, and other batches and IVs only widen the layers.

*The term for counter mode.* Counter mode enters with a factor $1+\eta$, as the tree does. The factor pays for the blocks of a stream being distinct, which costs $1/(1-W/2^{128})$ if the squares of the lengths in blocks add up to $W$ (`DistinctBlocks`). At the lengths above, for $2^{32}$ presignatures in batches of any size and $\eta=2^{-11}$, the term is at most the advantage in telling AES from random permutations in counter mode. The value of that advantage is assumed for AES and proved for an ideal cipher, where it is at most $(p\,(1+(B^2+4B)/2^{128})+2B^2/2^{128})/2^{128}$ for $p$ classical calls to the cipher, $B\le2^{64}$ blocks in any number of streams and an injective counter (`E2E.IdealStreams`). A search over $g$ keys with $3g$ calls has advantage about $g/2^{128}$ (`StreamKeySearch`).

*The example.* With classical work $2^{80}$ and $2^{32}$ signatures and presignatures, the static bound on EM-128 is $2^{-43.09}$ under assumed values for its four advantages, including the single signer's, for listings that read at most $2^{54}$ blocks in all. It is $2^{-42.78}$ at the Potluck paper's argued value for an adversary that divides its calls between hashes and cipher as it runs. Key search reaches $2^{-46.8}$ by the Potluck paper's count. The listings of `E2E.StreamsAreShort` keep to $2^{54}$ blocks for EM-128f, and for EM-128s below $2^{31}$ presignatures without masks and $2^{30}$ with masks. For work $T$, the example assumes the value $(2.01\,T+1)/2^{128}$ for AES against uniform streams at $\eta=2^{-11}$; for an ideal cipher it holds up to $2T$ calls and $2^{58}$ blocks.

### Larger committees

`Shamir/Spec` follows `Rep3/Spec`. `Scheme` and `Polynomials` define the sharing. A *certification* checks a batch of fresh sharings for consistency by opening a single random combination of them.

| Statement | Content |
| --- | --- |
| `Secure`, `SecureShamir` | Against a static corrupt minority and with uniform streams, one instance realises the ABB with error $200/2^{128}$ plus the success of an explicit collision finder for the hash by which members compare what they were sent. This holds for every sharing with `Scheme.Laws`, and for Shamir's with 3 to 63 members, given a valid listing, valid plans of its checks and valid settings (`Choice.Valid`). |
| `E2E.Unforgeable`, `E2E.QuantumUnforgeable` and adaptive variants | The end-to-end bound, with an extra term for that finder, for $t$ of $n\ge 2t-1$ members who all run every instance, in the `Rep3` setting and under single use. Members stop if a batch exceeds a fixed limit, since its inputs must fit one certification. |
| `Finishes`, `RarelyStops`, `E2E.DeploymentExists`, `E2E.ClosedDeployments` | If nobody is corrupt, the members finish as above. Explicit listings, without masks and with a check after every round or $2^{28}$ products, meet the hypotheses for up to 63 members and batches of up to 1024, such as 3-of-5 and 11-of-21 with EM-128f. No check has more blocks than the code admits. |
| `E2E.KeyGenLaw`, `PackedSettingsValid`, `E2E.StreamBudget`, `E2E.SlackSuffices`, `E2E.OurStreamsArePriced` | As for three parties, with the lengths below. |
| `E2E.Pins.RulesGiveSingleUse` | Each of the three rules gives single use in these games, where (b) and (c) take as a premise that each honest signer answers for one digest in a session. |
| `E2E.NoCallFails` | As for three parties. |

*Settings.* Settings are valid if their random elements are independent sums of random bits, their layouts lose no bit, and they give each certification distinct non-constant monomials in at most 32 variables.

*Lengths of the streams.* The listings pack their randomness without gaps and read at most $2^{29}$ bits (f sets) or $2^{32}$ bits (s sets) of a stream for each presignature and for each batch. For $2^{32}$ presignatures $\eta=2^{-11}$ suffices, with double sharings that are dealt, or expanded from seeds among at most 21 members. The value of the advantage that remains is assumed. At these lengths the Potluck paper's value for quantum calls, from single-key security, stays below 1/2 up to $2^{38}$ calls for 15 members with seeds or 63 without. In batches of one with nobody corrupt, it exceeds 1/2 for the s sets from 20 members with seeds on.

*Adaptive corruption.* The bound loses the number of sets of fewer than $t$ members: 16 for 3-of-5, $2^{20}$ for 11-of-21 (`GuessCount`). At the Potluck paper's generic values for $2^{32}$ presignatures of EM-128f, the sum exceeds 1 at 23-of-45 or 14-of-63 for classical work $2^{80}$. For quantum forgers, dealt double sharings and $2^{21}$ blocks of a stream for each presignature, it is about 1/4 at 11-of-21 before any quantum call and exceeds 1 at 12-of-23 or 7-of-32. It grows with $t$, with $n$ and with the streams, and the listings above may read two to four times as many blocks. At their lengths, in batches of one, it exceeds 1/2 at 11-of-21 (f sets) or 10-of-19 (s sets), and with seeds at 9-of-17 or 7-of-15.

No statement here concerns helpers, callers or the composition with `BlackBox`. `HonestRun`, `Witnesses` and the `Pins` and `Sanity` files fix the games, give the honest run as for three parties, and show that broken protocols lose against simulators that output no hash collision.
