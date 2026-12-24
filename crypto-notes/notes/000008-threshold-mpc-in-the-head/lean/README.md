# Selection signatures in Lean 4

This development proves the 229 statements listed in the [index](#index-of-statements), in roughly 35,500 lines of Lean 4. They cover the security theorem of the [paper](../paper.pdf) for selection signatures (schemes that hash the message last and then open a linear function of precomputed values), the check on key shares, the rules restricting a presignature to one message and, at level 1 for MQOM and SDitH, the simulators of presignatures with their error bounds. It reasons about schemes, protocols and games without modelling processors or programming languages; the theorems on the Rust code make up a separate project, in [ties](ties/README.md). Terms and symbols are those of [SOUNDNESS.md](../SOUNDNESS.md#terms).

The development defines the class of selection signatures with its games and reductions, the two signing rounds, the callers (the signers' applications that enforce single use), the key check, the random oracles, the ideal cipher, games and theorems on seed trees, and the ten parameter sets as executable schemes with their simulators. The protocol is Potluck, the threshold protocol of [note 000006](../../000006-faest/README.md) on FAEST, defined here for selection signatures; parts of `Proof/Threshold` adapt the proofs of that note, whose ideal cipher is restated here and not imported. Note 000006 also supplies oracle programs and their probabilities, binary fields, polynomials and a helper for lazy sampling. Beyond note 000006, the proofs need nothing but Lean's core library. The tests use AES, SHAKE and CTR_DRBG from [note 000014](../../000014-standards/README.md).

The proofs use no `sorry`, no `native_decide` and no axioms other than Lean's three standard ones. Keys and presignatures are supplied by the arithmetic black box, an ideal MPC known in the files as the box, instead of by an MPC protocol. The bounds on forgery for the schemes carry key-only forgery as a term. Mirath and RYDE are not defined. Beyond the kernel, one must trust that the schemes in Lean are MQOM and SDitH, that the games are the intended ones and that the reductions are efficient. [SOUNDNESS.md](../SOUNDNESS.md) sets out the assumptions, the trusted parts and the evidence, and Section 6 of the paper describes where the statements differ from the printed ones.

## What to read

The definitions and statements are in `Selection/Spec` (6,300 lines or so), and the proofs are in `Selection/Proof` (29,000 lines or so). A statement is a closed proposition, for instance `Unforgeable`, and its proof is a theorem whose type is that proposition, here `unforgeable`. [Challenge.lean](Selection/Challenge.lean) gathers the results into 33 claims and imports no proof, and [Solution.lean](Selection/Solution.lean) proves them under the same names. Both lie in `Selection` because note 000006 has modules of these names. [claims.txt](claims.txt) lists the 85 statements that test the games, the *witnesses*. Readers may skip `Spec/Laws`, a folder of proofs that definitions take as arguments.

1. Programs, oracles and probabilities are those of note 000006, in [Prob.lean](../../000006-faest/lean/Faest/Spec/Prob.lean). The statements also use its binary fields and polynomials ([GF.lean](../../000006-faest/lean/Faest/Spec/GF.lean), [Alg.lean](../../000006-faest/lean/Faest/Spec/Alg.lean)) and five short definitions from [Protocol.lean](../../000006-faest/lean/Potluck/Spec/Protocol.lean), some 130 lines in all. The proofs import its lemmas on these definitions and on interpolation.
2. `Scheme`, `PreGame`, `Single` and `Owner` define the class, the game in which presignatures are public, and the reductions from that game to key-only forgery (Theorem 2(b)). `HiddenKinds` opens with the game where an owner of the full key presigns with an algorithm other than the group's (two kinds of session), and `Digest` contains the step from signing message digests to signing the messages themselves (Lemma 13).
3. `Protocol`, `Threshold`, `KeyCheck`, and `Callers` define the protocol (Figure 1) and its game, and the reductions to a single signer (Theorem 2(a)) are defined in `ThresholdReduction`. The statements are in `ThresholdStatement` and `Composition`.
4. The ideal cipher and the theorems about trees are in `Cipher`, `Hidden`, `HiddenKinds`, `Lazy`, `Counting` and the `Seeds` folder, with small signers as tests in `HiddenToy`.
5. The schemes, with their simulators and tables, are defined in the folders `Mqom` (a correlated tree for each repetition), `MqomOne` (one tree for all repetitions) and `Sdith`. Inside each folder, a file like `Mqom/Deployed.lean` contains the bound for the complete protocol, for MQOM at the fast set. `Search` defines what it means that the search for a counter rarely fails.

## Form of the statements

An adversary is a program with unbounded computational power but only a bounded number of oracle calls. This budget applies along every execution path, regardless of how the oracles answer. Hence, for SDitH with grinding by the cipher, a program that carries out the search for a counter, $\mathsf{sel}$, in full is charged $2^{33}$ calls. The assumptions are not axioms. A bound explicitly names its reductions, which are themselves programs; their advantages appear in it as terms. Theorem 2(a) is stated as:

    def advantages (G : Protocol) (F : G.S.Functions) (f : Prf G) (A : G.Forger) : Rat :=
      G.S.probWith F (G.S.preGame (G.reduction A)) + G.S.probWith F (G.crGame (G.collisionFinder A)) +
        G.advPrf F f (G.experiment A)

    def Unforgeable : Prop := ForAll fun G => ∀ F f (A : G.Forger) (q₂ : Nat), (∀ pk, (A pk).AtMost Call.isRound2 q₂) →
      G.S.probWith F (G.game f A) ≤ G.advantages F f A + (q₂ : Rat) / 2 ^ G.S.lam

`ForAll` ranges over schemes defined over a field, distinct nonzero points, digests that use no coins, and fewer than $t$ corrupt holders. An optimal adversary with unbounded computation breaks each such assumption, so a bound owes its meaning to its reductions being explicit and cheap. Further statements count the calls that the reductions make. No statement measures running time, which is judged from the programs; SOUNDNESS.md gives [the reading and the calls not counted](../SOUNDNESS.md#efficiency-of-the-reductions). For an ideal cipher, the bounds hold in expectation over all families of permutations. Unless a statement samples them, the hash functions are fixed and arbitrary, with the exception of the last hash $H$ and the hashes $g_j$ through which the hidden part of a presignature enters it.

The schemes can be run. Instantiated with AES and SHAKE128 as the oracles, they match the keys and signatures of the reference implementation on 20 [known answers](../vectors), two from each parameter set. Where that code differs from the SDitH specification, they follow the code.

## Checking the proofs

The checks need x86-64 or arm64 Linux with bash, Python per [REQUIREMENTS.md](../REQUIREMENTS.md), Lean 4.34.1 (which `elan` installs according to `lean-toolchain`), and notes 000006 and 000014 next to this note. `../check.sh full` runs the stages below but the last, and `ONLY` chooses among them, as in `ONLY='^(build|audit|lock)$' ../check.sh full`. `JOBS` is the number of cores. The build needs 14 GB with ten cores, and [the record of a full run](../results/check-full.txt) gives the time and memory of each stage.

| Stage | What it does |
| --- | --- |
| `build` | compiles all proofs; thirteen files count choices of hidden leaves in the kernel, with up to 3 GB each |
| `audit`, `basis`, `lock` | axioms and opaque constants, recursion on numbers against [basis.txt](basis.txt), hashes of the statements against [claims.lock](claims.lock) |
| `audit/spec`, `audit/names` | imports, syntax, instances and classical choice in `Spec`, and declarations that nothing builds or uses, against basis.txt; the names that this file, SOUNDNESS.md and the paper cite |
| `controls` | planted faults, which these checks have to refuse |
| `vectors/lean` | known answers of the ten sets, altered signatures for the four fast sets, and a run of the reduction to partial-guessing one-wayness (PGOW) |
| `vectors/rust` | the [comparison with the Rust code](#comparison-with-the-rust-code) |
| `replay` | Lean's own kernel checks every module of the two notes again |
| `kernels` | two other kernels, con-leche and nanoda, check every declaration with all that it rests on |
| `mutants/lean` | alters the definitions and statements, one change at a time (`../check.sh mutants`) |

[tools/lean](../../../tools/lean/README.md) says what its checks refuse and what they do not show. All but `mutants/lean` and the search for unused declarations also cover the imported files of note 000006. They refuse a closed proposition of `Spec` that is neither part of a claim nor a witness, and an import of more than Lean's `Init`. `basis.txt` gives a reason for every recursion or loop on a number that the scan or a reading found under the statements, and [SOUNDNESS.md](../SOUNDNESS.md#loop-bounds) explains those that bound a loop.

[mutants.txt](mutants.txt) describes 422 changes to games, budgets, bounds and schemes, to which the check adds 1,200 of about 10,000 generated changes to the claims and the definitions under them. A change must break a definition, a known answer, a statement that tests the games or another proof; [the record](../results/mutants-lean.txt) names which. Of the 1,622 changes in all, 1,586 break one of these, and [survivors.txt](survivors.txt) explains the 36 others: one leaves the values unchanged, 24 alter the text of a statement into another true one, which the lock refuses, and for eleven a proof stops at one of Lean's limits. For 22 of the written changes, which modify what a scheme hashes or constrains, its key generation or its layout, it is the known answers that have to fail.

The known-answer test also compares the [compact tables](../README.md#tables), which store a tree as sums of nodes, for the one-tree MQOM sets with digests from the Python code in `Test/compact.txt`.

The two other kernels come with the release of [Lean 4.35.0](https://github.com/leanprover/lean4/releases/tag/v4.35.0), whose Lean is not run. With curl and zstd:

    r=lean-4.35.0-linux   # lean-4.35.0-linux_aarch64 on arm64
    curl -L https://github.com/leanprover/lean4/releases/download/v4.35.0/$r.tar.zst | tar --zstd -x -C /tmp
    LEAN435=/tmp/$r ONLY='^(build|kernels)$' ../check.sh full

## Comparison with the Rust code

The protocol in Lean, run on transcripts of the [Rust code](../rust), sends the same bytes and refuses the same requests. Like the [replay in note 000006](../../000006-faest/lean/TESTS.md#replay-of-the-rust-code), this comparison is a test. It needs Lean, Rust and Python, runs only on x86-64 and lasts roughly an hour.

    Test/Replay/run.sh

Rust runs key generation or a dealer, presigning in the actively secure MPC and the two rounds, through a coordinator and directly among a quorum. It prints the coins and what each party puts into the box, gets from it, sends beside it, is asked and answers. `Test/Replay/Signing.lean` runs `gen`, `deal`, `boxOracles` behind `boxCallers`, and the honest coordinator `Sanity.rounds` on these coins, computing the PRF and the digest from SHAKE256 as the code does. It compares the key files, the inputs and their place before all openings, the openings, the stored presignatures and records, the tickets that round 1 opens, the answers and the signatures. Because names of sessions, pair keys and the digests that the parties compare have no definition in `Spec`, the test computes them itself from nonces, parts of keys and the values in Lean.

The 14 transcripts cover groups of 2 of 3, 3 of 5 and 4 of 7 and both parameter sets. For the fast set and the first two groups they include batches, sessions for some of the holders, a setting with fewer rounds, a batch with too few signers, the three rules with every set of holders as a quorum and two messages, false tickets, a shifted share of each secret, and corrupt signers that input other pads or MAC keys. Each batch, signature and false request must also end as the transcript intends. The comparison fails after each of the 25 changes to the Rust code and 10 changes to the definitions in `Test/Replay/planted-signing.txt`. [results/replay-signing.txt](../results/replay-signing.txt) contains the output of one run.

The comparison allows these differences.

1. Rust opens the form of a sharing in which the first $t-1$ padded shares are zero. The test computes it from Lean's public output.
2. Rust orders the entries of a ticket by signer and puts the first block of the key last in the table. It has no entries for holders that do not sign. In Lean the PRF fills them from a separate domain, and the test drops them.
3. Rust inputs key shares multiplied by their Lagrange coefficients and opens the salts before the key check.
4. The coordinator stores sums of the leaf commitments, and a signer stores two states of SHAKE128 in place of the public part. The coordinator gives out a signature only if it verifies.
5. The Rust signer records a request only if it goes on to answer it; this is `Duty.early = false`. The program that writes the transcripts maintains the trusted log, left by the code to the deployment, and enters a message before asking the signer.

Nonces, seeds, parts of pair keys and a dealer's choices (the secret point of the tag, the seed of the equations, coefficients, pair keys and the name of the group) are read from the transcript. The comparison skips the pads of a batch that stops, whose seeds are lost, the reason for a stop, a repeated name of a session, checksums, stores on disk, the wires opened under masks and the messages inside the MPC.

## Index of statements

Comments refer to the paper through its LaTeX labels. The prefix `Selection` is dropped from names. Where the section makes them clear, the namespaces of the threshold game, of the trees and of a scheme are also omitted. We write $q_{\mathsf p}$ for the number of presignatures, $q$ for the number of calls of the random oracles and $q'$ for the number of calls of the cipher. The numeric bounds are given for $q_{\mathsf p}\le2^{64}$.

### The class and the protocol

| Paper | Statements | Content |
| --- | --- | --- |
| Theorem 2(a), `thm:main` | `Unforgeable`, `ReductionCalls`, `ReductionHashCalls`, `SingleUseInOnePass` | The bound for all functions and every PRF, with an owner who may use another algorithm; the calls of the three reductions; the test of single use as one pass |
| Theorem 2(b) | `PreFromKeyOnly`, `HashCalls`, `OtherCalls`, `GuessTermLevel` | The bound for each choice of the other functions, the calls of forger and distinguisher, and the last term at level 1 |
| Two algorithms, `sec:security` | `PreFromKeyOnlyKinds`, `AskerOnList` | Part (b) if the owner presigns by another algorithm $\mathsf{Pre}'$. The distinguisher asks for sessions of either kind and makes the same calls |
| Correctness, `sec:protocol` | `SameDistribution` | The coordinator obtains the distribution of the single signer, also with corrupt members in the quorum whose answers are computed from their inputs |
| Corollary 3, `cor:rules` | `RulesGiveSingleUse`, `WrapperCalls` | Behind callers with a log, a fixed quorum or large quorums, single use never fails, whether they record each approved request, as in the paper, or only the answered ones |
| Proposition 4, `prop:keycheck` | `KeyCheckSound`, `DegreesFit` | For keys of $r$ elements and a tag on the shared key of odd degree $r'\ge r+2$, no test of the outcome tells the box from the ideal preprocessing with the simulator, beyond $r'2^{-\lambda}$ for each check; $r'=5$ and $7$ qualify |
| Lemma 13, `simulators:digest` | `StringsFromMessages`, `DigestCalls`, `MqomOne.StringIgnored` | From strings to messages, with the message hash $H_0$ as a new oracle, and the hypothesis on the verifier for MQOM |
| Compositions | `UnforgeableOnBox`, `DeployedUnforgeable`, `UnforgeableROM`, `DeployedROM` | Part (a) on the box, then behind callers with every forgery counted; parts (a) and (b) together, for the ideal preprocessing and for the box with callers |

The statements below settle what the games do.

* Honest executions go through: `OwnerSigns`, `HonestBox`, `CallersApprove`, `SignersKeepNoRecord` (one presignature, opened by two quorums at two messages).
* Settings that are broken fail: `UnmaskerWins` and `ThiefWins` ($t$ corrupt holders, or a PRF that outputs zeros), `ChosenKeyRuns` ($t$ corrupt holders presign under a key of their choice), `DeployedIsWon`, `DigestCollisionWins`, `GuessedMacWins` with `GuessedMacInstance`, `SmallDegreeFails`. A share that has been shifted is stopped, except with probability at most $r'2^{-\lambda}$ (`ShiftIsStopped`).
* The definitions of oracles, conditions and budgets match their intended reading: `RandomOracles`, `OracleForEach`, `OneKeyPerName`, `OneValuePerInput`, `ConditionsMean`, `CollisionMeans`, `RarelyFailsMeans`, `BudgetsCount`, `ScriptsFit`.
* The hypotheses are satisfiable: `Instance`, `HonestBudgets`, `CostsCanHold`.
* Theorem 2, parts (a) and (b), is instantiated for a toy scheme, Schnorr's protocol with a group oracle. This scheme satisfies the hypotheses (`ToyHypotheses`, `ToyCorrect`), and its games and budgets behave as intended (`ToyWins`, `ToyOracles`, `ToyDigestCalls`, `ToyFarSimulator`). For a single presignature and forgers that make no calls to the group oracle (one call in `ToyKeyOnly`), its bounds have no advantage terms and stay below 1 (`ToyKeyOnly`, `ToyHidden`, `ToyThreshold`). If none of the inputs to the last hash is hidden, a birthday search succeeds (`ToyPublic`), and Lemma 13 can drop neither its collision term nor its condition on the verifier (`ToyCollision`, `ToyReadsString`).

### Trees and the ideal cipher

| Paper | Statements | Content |
| --- | --- | --- |
| Lemma 9, `simulators:ratio` | `HiddenCalls`, `FreshCalls`, `HiddenCallsKinds`, `InAdvanceCalls` | The error of the simulator is at most the probability of a clash between a call on a hidden node and another call of the cipher, also for sessions of several kinds |
| Theorem 8, `simulators:prf` | `Seeds.ZkFromPrf`, `ZkFromOneKey`, `ZkIsTree`, `TreeHybrids`, `PrfFromOneKey`, `Seeds.ReductionCalls` | Both bounds for any scheme with one tree that meets `OneTree.Fits` and `OneTree.Shape`, the hybrids as equalities, and the calls that the reductions add, on every path, to those of the adversary against the tree |
| Theorem 10(a), `simulators:icm` | `ZkIdeal`, `TreeIdeal`, `PrfIdeal` | The printed bound for a simulator, for the tree, and with depth 0 for the game with many keys |
| Theorem 10(b) | `ZkHashed`, `TreeHashed`, `PrfHashed`, `BoundGrows`, `HashedFastLevel` | The same with hashed commitments, and the value of the bound at the parameters of the fast sets of Mirath and RYDE |
| Steps of the proofs | `SharedLabels`, `RepeatedBlocks`, `ChooseBound`, `LazySampling`, `UniformStreams` | Recurring values among independent samples, and lazy sampling of the cipher |

The cipher is uniform on families of permutations (`CipherUniform`), and the oracle is uniform on tables (`TableUniform`). Small signers satisfy the suppositions (`KeyedFits`, `KindsToy`, `ZkHashedFits`), and distinct nodes below $2^b$ have distinct names (`NamesApart`). Each of the last three of the five suppositions of `HiddenCalls` is needed: for each, a small signer meets the other four and is told from its simulator although nothing clashes (`SuppositionsNeeded`). For small instances, explicit distinguishers attain a bound or get within a constant factor of its main term (`KeyedTight`, `KeyedGuess`, `KeyedPairs`, `GuessingOneKey`, `GuessingInTree`, `GuessingBySeed`), and the two bounds on recurring values are met (`CountingTight`). `AskFirst`, `ServedInOrder`, `PrfPinned`, `TreePinned`, `BudgetsPinned`, `FormatsPinned`, `NamesAreRead`, `DistinctCalls` and `WithinMeans` specify the games and counts.

### Statements for each scheme

In the first three rows, a name with no prefix or remark exists in each of `Mqom`, `MqomOne` and `Sdith`. Coverage extends to all sets of level 1 and, with the exception of `MinEntropyTight`, to all choices of the functions.

| Paper | Statements | Content |
| --- | --- | --- |
| Definition 1, `def:sel` | `Correct`, `SimulatedVerifies`, `Mqom.CorrectSeeded` | Signatures verify if $\mathsf{sel}$ succeeds, and a simulated triple verifies exactly if $H$ has the values that the simulator was given |
| Lemma 6, `simulators:bij` | `PreIsPreWith`, `RecOfSigner`, `RecCopies`, `StreamsBijective`; `UniformIsSimulated` for MQOM, `TreeFits` and `CompactFits` for SDitH | The recomputation $\mathsf{Rec}$ from an opening, the bijection between the streams that the hidden leaves expand to and the masked values, and the law of the simulator |
| Proposition 7, `simulators:kappa` | `MinEntropy`, `MinEntropyTight`; `CompactMinEntropy` for one tree | Min-entropy $\kappa=256$ and $384$ of the hidden value, and no more for some functions |
| Correlated trees, `sec:tables` | `Mqom.ReleasedIgnoresHidden`, `ReleasedOfSigner`, `ReleasedBijective`, `TwoOpenings` | The sums over each level of a tree release a function of open leaves, in bijection with the opened nodes. Two openings at different indices give the first 128 bits of the key |
| One tree, `sec:tables` | `SameSignatures`; `TableReleases`, `PathLength`, `CompactSize`, `CompactDetermines`, `CompactRecovers` for MQOM; `CompactLength`, `Sdith.ReleasedIgnoresHidden`, `ReleasedDetermines` for SDitH | The weighted sums have 140 to 286 entries, release nothing of hidden nodes, determine the opening and give the same signatures as the plain table |
| The verifier | `Refusals` for MQOM, `AcceptedMeans` for SDitH | Inadmissible counters are refused; what the verifier has tested if it accepts |

`Parameters` repeats the parameter sets and, for the fast sets, the lengths of hash values; `RandomKeysUniform` fixes the random function of Lemma 11.

### Bounds for MQOM

| Paper | Statements | Content |
| --- | --- | --- |
| Theorem 12(a), `simulators:mqom` | `Mqom.IdealBound`, `Mqom.ReductionCalls`, `IdealBoundFast` | The bound with an explicit adversary for PGOW, its guesses and calls, and $4q'2^{-128}+q_{\mathsf p}2^{-111}$ for the fast set. The adversary repeats calls, and the statement allows it 82,522 calls of the cipher for each session at the fast set, apart from $\mathsf{sel}$ |
| Theorem 12(b) | `MqomOne.IdealBound`, `MqomOne.CompactIdealBound`, `CompactIdealBoundFast` | The bound for the plain table, the same with the inner nodes counted twice for the compact table, and for the latter $8q'2^{-128}+q_{\mathsf p}2^{-110}$ at the fast set |
| Theorem 12(c) | `IdealBoundKinds`, `OwnerSigner` | The owner as the specified signer, whose roots come from one seed |
| Values | `Levels` | Calls, calls on hidden nodes and the term $\varepsilon_1$ for repeated salts, for the six sets |
| Lemma 11, `simulators:gen` | `UniformInstances`, `UniformCalls`, `UniformLevels` | From keys of $\mathsf{Gen}$ to uniform instances, for PGOW and MQ with any solution: an advantage $\varepsilon$ gives at least $(1-\delta)(\varepsilon-\delta')$, where $\delta\le2^{-104}$ and $\delta'$ is the probability that two keys of the equations agree, at most $2^{-119}$ in the mean if these keys come from a random function |
| Game pre, fast sets, compact tables | `PreBoundFast`, `CompactPreBoundFast`, `ForgerCalls` | Theorem 2(b) with these bounds, and the calls of the key-only forger. It expands the equations in every session and the open inner nodes twice. Apart from $\mathsf{sel}$, the statements allow it 56,444 calls of the cipher for each session with correlated trees and 34,750 with one tree. The paper counts distinct calls: at most 26,078 and 26,111 on nodes, and the equations once, under $\mathsf{Gen}$ |
| Whole protocol, fast sets, compact tables | `Mqom.DeployedIdeal`, `MqomOne.DeployedIdeal` | Box, callers, random oracles and ideal cipher, for digests that make no counted call of the cipher and a PRF independent of the cipher. The terms left are key-only forgery on strings $\mu$, collisions, the PRF and, for correlated trees, PGOW. Here $q'$ also counts the calls made in assembling ($\mathsf{enc}$) each signature of the owner, 4,352 calls with correlated trees and 61,033 with one tree, where this adds about $2^{-109}$ for each such signature |
| Work of $\mathsf{sel}$ | `GrindingShare`, `Mqom.SelWork`, `MqomOne.SelWork`, `MqomOne.ShareBound` | With an ideal cipher, a counter passes the test on grinding bits with probability $2^{-(w_{\mathrm{pow}}-1)}$. With correlated trees, $\mathsf{sel}$ tries more than $2^{w_{\mathrm{pow}}}k$ counters with probability at most $2^{-k}$. With one tree and random indices ([A3](../SOUNDNESS.md#assumptions)) it tries more than $n$ counters with probability at most $(1-s2^{-w_{\mathrm{pow}}})^n$, where the share $s$ of admissible index vectors is at least 0.3, 0.32 and 0.0096 for the three sets |
| Signing succeeds | `Mqom.Signs`, `MqomOne.Signs` | With an ideal cipher, and random indices for one tree, $\mathsf{sel}$ fails with probability at most $2^{-1000}$ on a row chosen with knowledge of all other functions, and a signature is made and verifies except with this probability, for every $H$ and $g_j$ and every message chosen after the public part of the presignature |

Guessing the key or a seed yields a distinguisher (`KeyGuessing`, `SeedGuessing`). With one tree, a term linear in $q'$ is therefore necessary. With correlated trees the PGOW term is necessary. A program that expands the equations and tries all secret keys wins PGOW with $Q$ guesses, except with probability at most $\delta'+1/(Q(1-\delta))$ (`SearchWins`), and with two guesses it distinguishes one session with advantage at least $1/2-2^{-100}-\delta'$, and $1/2-2^{-100}$ in the mean over random keys, while the other terms of the bound of Theorem 12(a) for $\nu=4$ are at most $2^{-100}$ (`PgowNeeded`). `BlindGuessing`, `GuessesAlone`, `SolverWins` and `UniformGames` settle what the games for PGOW and MQ do; `FunctionsMean`, `MqomOne.RandomIndicesUniform` and `BudgetCounts` do the same for the oracles and budgets. The honest coordinator meets the hypotheses (`Mqom.CoordinatorMeets`).

### Bounds for SDitH

| Paper | Statements | Content |
| --- | --- | --- |
| Form (V), the VOLE-style signer | `GenGivesKeyPairs`, `EnoughWords`, `WordsBelow`, `ConstraintsVanish`, `ConstraintsDegree`, `DeltaInvertible` | Keys, rejection sampling, $F(w)=0$, degree at most 4, $\Delta\ne0$ |
| Theorem 8 | `PrfBound`, `CompactPrfBound`, `PrfReductions`, `OneKeyReductions` | Sums of 13 advantages (fast sets) or 16 (short sets), and for the plain table the lists of the reductions and their calls of the cipher, on every path and in the mean; the mean also for the reductions to one key |
| Theorem 10(a) | `LabelsFit`, `Sdith.IdealBound`, `Sdith.CompactIdealBound`, `PrfOfIdeal`, `PrfGamesIdeal`, `OneKeyOfIdeal`, `OneKeyLevel` | $9q'2^{-128}+q_{\mathsf p}2^{-109}$, with $2^{-106}$ for the short sets, for the simulator and, with the plain table, for each advantage in the first bound of Theorem 8; the printed bound with depth 0 for every adversary in its two games; with the plain table, $3q_E2^{-128}+2^{-95}$ for each advantage in the second bound, where $q_E$ adds the calls for $q_{\mathsf p}$ sessions to $q'$. With this value the second bound holds for the simulator and is below 1 at $q_{\mathsf p}=2^{50}$ and $q'=2^{64}$ |
| Work of $\mathsf{sel}$ | `Sdith.ShareBound`, `Sdith.SelWork`, `SelCallsFromShare`, `SelCallsRandom` | The share $s$ is at least 0.229 for the fast sets and 0.246 for the short sets. With random indices, $\mathsf{sel}$ tries more than $n$ counters with probability $(1-s2^{-w_{\mathrm{pow}}})^n$ if it grinds by hashing, and at most $(1-s(2^{-(w_{\mathrm{pow}}-1)}-2^{-96}))^n$ if it grinds by an ideal cipher. The bounds for grinding by the cipher suppose at most $2^{14}$ calls in the mean, which holds for random indices |
| Signing succeeds | `Sdith.Signs` | As for MQOM with one tree, for the four sets |
| Game pre | `PreIdeal`, `CompactPreIdeal` | Theorem 2(b) with these bounds |
| Whole protocol | `Sdith.DeployedIdeal`, `DeployedLevel` | As for MQOM, for the four sets and both tables, with the $\mathsf{Gen}$ of the reference code. The numeric terms are below 1 up to $2^{123}$ calls |

With the identity as the cipher under every key the simulator fails (`KeylessCipher`); with an ideal cipher its error is not zero (`EqualBlocks`). Constants, tables and budgets are fixed by `Constants`, `GenCalls`, `TablesAre`, `Sdith.BudgetCounts`, `MeetsCounts` and `Sdith.RandomIndicesUniform`, and the hypotheses are shown to be satisfied (`AlgorithmsYield`, `BudgetMet`, `Sdith.CoordinatorMeets`).
