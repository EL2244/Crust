# Moulin on a quorum at ML-DSA-65

This folder contains [Moulin on a quorum](../../ideas/test-hidden/moulin-quorum.md), an honest-majority threshold signer for ML-DSA-65. It is given as programs written in [the language of these folders](../LANG.md), as x86-64 and AArch64 binaries, and as Lean proofs covering both. Working in [the processor model of note 000015](../../../000015-processor-model/README.md) and in the random-oracle model, the proofs bound the forgery probability against the binaries in terms of the advantages against MLWE, SelfTargetMSIS and ML-KEM-768.

One ML-DSA-65 key is shared, through an untrusted coordinator, among a committee of $`N \le 128`$ parties. Up to $`f \ge 1`$ of the parties are corrupt. Approval of a message requires $`T \gt f`$ parties, and $`\max(T, 2f + 1) \le N`$. The parties run a dealerless key generation and prepare nonces in batches of 32 on [the lighter layer](../../specs/moulin-lighter-layer.md) under [the sealed layer](../../specs/moulin-majority.md#15-the-sealed-layer). Any $`n_{\mathrm{q}}`$ of the $`m`$ holders of a batch form a quorum that can sign, and the key can be reshared to a new committee. Pair keys are derived with ML-KEM-768, whose implementation is part of the proved code. The binaries further include the steps of [a dispute on a tag](../../specs/moulin-quorum.md#8-option-a-dispute-on-a-tag), a procedure that can open a pair key. This option is disabled. The calling program never invokes the entry `hear`, and a disputed tag or term is recorded by the coordinator as a pair of parties.

[The specification](../../specs/moulin-quorum.md) describes the protocol, [SPEC.md](moulin/SPEC.md) gives its byte layout, and [the benchmarks](../../benchmarks/designs/moulin-quorum.md) report its costs. The theorems assume the rules for callers and operators that [RULES.md](RULES.md) sets out. [quorum-87](../quorum-87/README.md) has the same programs for ML-DSA-87.

## Theorems

Each listed theorem rests on Lean's three standard axioms at most. Hash functions are random oracles, committees and their sizes are fixed beforehand, and the bounds count queries and not running time.

We say a party is *good* in a session when it is honest and has been neither cloned nor reset. A session has a good party if any $`2n_{\mathrm{q}} - m`$ holders of its batch (a number no smaller than the overlap $`n_\cap`$ of the committee) include one, or if the parties of its key run, meaning a key generation or a resharing, include one. A message is not counted as signed until at least $`T - f`$ honest parties have approved it.

The main result covers static corruption and classical queries. Consider an adversary that makes $`q_H \le 2^{252}`$ hash queries and $`n \le 2^{59}`$ other moves, of which $`g`$ start or clone a key generation. The adversary wins if it causes a fault, or if, while every session has a good party, it produces a valid signature on an unsigned message under a key reported by an honest party in key generation. Its winning probability is at most

```math
1.05\,\bigl(g\,(1.53\,(\varepsilon_{\rm M} + \varepsilon_{\rm S}) + 2^{-195} + \sigma) + \varepsilon_{\rm K} + \delta\bigr).
```

In this bound, $`\varepsilon_{\rm M}`$ and $`\varepsilon_{\rm S}`$ denote the advantages of explicit solvers against MLWE and against a two-oracle form of SelfTargetMSIS ([Problems](lean/Model/Problems.lean)), and $`\varepsilon_{\rm K}`$ denotes an advantage in a multi-key game for ML-KEM ([Kem](lean/Moulin/Kem.lean)). [The proof](../../proofs/moulin-quorum.md#2-assumptions-and-counts) defines the small terms $`\sigma`$ and $`\delta`$, and $`\delta`$ relies on an assumed bound on the largest probability of any one ciphertext. The search among challenges lies inside $`\varepsilon_{\rm S}`$, and at [its price](../../proofs/moulin-quorum.md#8-concrete-bounds) the bound is trivial from $`2^{215}`$ queries at $`g = 2^{10}`$.

The table below gathers the principal results out of the 687 listed theorems. Theorem names are given relative to `Threshold.Moulin`. For each theorem, [THEOREMS.md](THEOREMS.md) gives its statement along with its bound and caps. [claims.lock](../claims.lock) records a hash of every statement together with the definitions it depends on.

| Theorems | Content | Statements |
|-|-|-|
| `secure`, `secureQ` | the bound on forgery above, and its form for quantum queries; static corruption | [Game](lean/Moulin/Game.lean), [Stmt](lean/Moulin/Stmt.lean), [QStmt](lean/Moulin/QStmt.lean) |
| `secureT`, `secureTQ` | the same, with clones counted in windows of a clock that the game keeps | [Clock](lean/Moulin/Clock.lean), [ClockQ](lean/Moulin/ClockQ.lean) |
| `sure`, `hidden` | for classical queries, with no clock and a good party in every session: reported sharings hold one sound key, and no whole share of $`\mathbf{s}_1`$ in a reported sharing is found | [Sound](lean/Moulin/Sound.lean), [Hidden](lean/Moulin/Hidden.lean) |
| `aligned`, `locked`, `parted` | on the same terms: the values that honest holders send in an online phase lie on polynomials of degree $`f`$ | [Aligned](../shared/quorum/lean/Moulin/Aligned.lean), [Locked](lean/Moulin/Locked.lean), [Parted](lean/Moulin/Parted.lean) |
| `heard` | on the same terms: a dispute in the name of an honest party opens no pair key | [Heard](lean/Moulin/Heard.lean) |
| `Adaptive.secure`, `secureT`, `sure`, `hidden`, `heard`, `aligned`, `locked`, `parted` | the classical games under adaptive corruption, which reveals the party's secret, stored shares and stores | [Corruption](../shared/quorum/lean/Adaptive/Corruption.lean), [Stmt](lean/Adaptive/Stmt.lean), [Side](lean/Adaptive/Side.lean) |
| `Adaptive.opened` | the adaptive game on ML-KEM reduces to IND-CCA, at a factor of keys times ciphertexts and under a premise on decapsulation failures | [KemA](../shared/quorum/lean/Model/AK/KemA.lean), [Cca](../shared/quorum/lean/Adaptive/Cca.lean) |
| `On.secureCca`, `Adaptive.secureCca`, `secureOnCca` | the classical bounds on forgery down to IND-CCA, at this factor and under this premise | [static](lean/MoulinBinary/CcaEnd.lean), [adaptive](lean/Adaptive/CcaEnd.lean) |
| `Adaptive.bound`, `strong`, `single` | counts of signatures by requests, where `strong` takes an MSIS instance that is not that of ML-DSA; no two signatures of one message on one $`\tilde{c}`$ (`single`, from MSIS, trivial near $`2^{192}`$ queries) | [Many](lean/Adaptive/Many.lean) |
| `Guess.secure`, `secureT`, `secureQ`, `secureTQ` | adaptive corruption, also with quantum queries, by a guess of the corrupt sets in a narrower game; the factor for their number makes the bound trivial at large $`N`$ | [Guess](lean/Adaptive/Guess.lean) |
| `ByRun.*`, `Few.*` | some of the above with $`g`$ divided by the least $`N - f`$ of all committees of the family | [Static](lean/ByRun/Static.lean), [Stmt](../shared/quorum/lean/ByRun/Stmt.lean) |
| `OneOracle.*` | the bounds on forgery, on shares and on counts of signatures from SelfTargetMSIS with one oracle, at a larger factor or with a further term, for solvers with spare oracles and more work | [Form](lean/OneOracle/Form.lean), [Law](lean/OneOracle/Law.lean) |
| `Out.finishes`, `finds`, `copied`, `lines`, `lists` | with ideal links, true inputs and a good party in every session, the code of an honest coordinator names no honest party, and it gives an online phase its outcome, which can be a rejection, if a quorum of honest holders answers in time, $`T`$ of them approving. Clones are covered in online phases only, on an ideal chain of calls (`copied`). Static and classical, each bound for one phase or one line of calls | [Stage](../shared/quorum/lean/Coordinator/Stage.lean), [Stmt](lean/Coordinator/Stmt.lean), [FindStmt](../shared/quorum/lean/Coordinator/FindStmt.lean), [CopyStmt](../shared/quorum/lean/Coordinator/CopyStmt.lean), [LineStmt](lean/Coordinator/LineStmt.lean), [ListStmt](lean/Coordinator/ListStmt.lean) |
| `Out.pairs`, `proper` | on the same terms and up to the bound of `finishes`, a claim on a view tag or a term in one online phase does not stand between two honest holders; after an honest batch, outside its exceptions, the ready stores agree on the inputs of the coordinator | [PairStmt](../shared/quorum/lean/Coordinator/PairStmt.lean), [Proper](lean/Coordinator/Proper.lean) |
| `Out.judges`, `settles` | on the same terms, the coordinator's code for one dispute names no honest party | [DisputeCoordStmt](lean/Coordinator/DisputeCoordStmt.lean), [SettleStmt](lean/Coordinator/SettleStmt.lean) |
| `refines`, `refuses` | each call follows the specification in Lean and wipes the listed parts of its store | [Refines](lean/Moulin/Refines.lean), [Refuses](lean/Moulin/Refuses.lean), [Wiped](lean/Moulin/Wiped.lean) |
| `blank_refused`, `On.blank_refused` | on the inputs of the game, a start of a key run that reads a blank ML-KEM key, one whose vector $`\hat{\mathbf{t}}`$ is 0, gives an empty reply, reveals nothing and starts no process | [Blank](lean/Moulin/Blank.lean), [on binaries](../shared/all/lean/MoulinBinary/Blank.lean) |
| `Hon.honest_*` | with no corrupt party, no blank key and outside listed exceptions, runs end and an online phase gives its outcome; on the program text, for a model coordinator that is told who answers | [Code](lean/Honest/Code.lean), [Signs](lean/Honest/Signs.lean) |
| `On.carried`, `On.shown` | at a valid layout and where the program does not fault, a call of a binary gives the outputs of the program, its leakage follows from that of the program, and stack, workspace and the free registers that the code can name are zero at the return, the return address apart | [Call](../shared/all/lean/Processor/Call.lean), [Keep](../shared/all/lean/MoulinBinary/Keep.lean), [Shown](../shared/all/lean/MoulinBinary/Shown.lean) |
| other `On.*`, and names such as `Adaptive.secureOn` | the games above on both binaries, with the same bounds | [Stmt](lean/MoulinBinary/Stmt.lean) |
| `Free.*` | the statements on binaries on the relation of runs, for each program that plays the binaries | [Kept](../shared/all/lean/Steps/Kept.lean), [Play](../shared/all/lean/Steps/Play.lean), [Stmt](../shared/quorum/lean/Steps/Stmt.lean), [Check](../shared/quorum/lean/Steps/Check.lean) |
| `Perm.*` | classical forgery, static and adaptive, with the binaries' own sponge code over a random permutation and ML-KEM over random tables | [sponge](sponge/README.md) |
| `CCode.decides`, `Caller.On.decides`, `Caller.fronts` (under `Threshold`) | the tests of the calling program decide as stated, on the program and on both binaries; a forgery against calling programs that run them, on a message that fewer than $`T - f`$ honest parties approved, is a forgery in the static game, within the rules `Frame.Kept` | [Stmt](../shared/quorum/lean/Caller/Stmt.lean), [Served](../shared/quorum/lean/Caller/Served.lean), [Fronts](../shared/all/lean/Caller/Fronts.lean) |

The theorems about disputes (`heard`, `judges`, `settles`) concern the option that is switched off. In the forgery games the adversary may call `hear`, so their bounds also hold for parties that never run it.

Controls show that the statements have content ([further modules](THEOREMS.md#controls-of-the-game)).

- *Flawed programs lose.* A machine with a known key, a program whose entry `assist` applies the test of `begin` (under the premises of `honest_signs`) and coordinators with a planted flaw lose their games; small programs with a planted flaw lose the games on shares, values and disputes ([Loses](lean/Moulin/Loses.lean), [Plays](lean/Honest/Plays.lean), [coordinator](lean/Coordinator/Controls.lean)).
- *The games contain the plain one.* The statements with a clock, with quantum queries, under adaptive corruption and counted by run bound the static classical plays; honest key generations and batches are plays of the game ([Plays](lean/Honest/Plays.lean)).
- *Leaks are seen.* Small binaries with a planted leak satisfy no statement on single calls, and a small compiled program satisfies them ([binaries](../shared/all/lean/MoulinBinary/Controls.lean)).
- *Blank keys are refused for being blank.* For every kind of key run, some start that reads a blank key has its task taken, room in its stores and keys that pass the check of FIPS 203 ([blank keys](../shared/all/lean/Honest/BlankControl.lean)).

In the games for binaries, branches and addresses are visible to the adversary, oracles answer the hash calls, and each call obeys section 6 of [RULES.md](RULES.md), where rules R1 to R6 of [the proof on binaries](../../proofs/machine-code.md#8-assumed-trusted-and-owed-by-the-caller) are stated for this code. A call that never returns is a fault, hence a win for the adversary, and no statement counts steps ([runs](../../proofs/machine-code.md#6-runs-without-a-count-of-steps)). The games under `On` play the binaries through a program that is chosen to give the events of each call. The theorems under `Free` restate them for each program that gives the events of the calls that end, except for the `priced` forms, which add up the small terms of a bound, and [a few others](THEOREMS.md#8-binaries-under-any-program-that-plays-them).

### Reading the statements

[The folder of statements](../statements/README.md) prints out the 954 lines of this note beneath `On.secure` along with those of notes 000007 and 000010, and counts those of notes 000014 and 000015. It also counts the further lines under single calls, the functional theorems, the leakage transformers and the solvers, each of which, apart from single calls, adds more than a thousand. The statement files for the adaptive games, the honest runs, the coordinator and printed code are named in THEOREMS.md. Statements about function and about printed code use the notation and macros of the `Lang` modules. No theorem bounds how long a solver runs; [REDUCTIONS.md](REDUCTIONS.md) estimates that time solver by solver.

## Building and running

    for s in build audit basis lock replay generated signs; do ../check.sh $s WORK quorum-65 || break; done
    make -C moulin/binary OUT=DIR                         # calling program and coordinator on the binaries
    make -C moulin/caller OUT=DIR                         # the same on the printed C
    moulin/caller/demo.sh DIR WORK                        # the life of one key
    moulin/tests/all.sh OUT quick                         # tests, in the folder OUT; "full" runs the larger sizes

The build compiles the 4,304 modules under the folder's part of [claims.txt](../claims.txt); it needs 6 to 8 core-hours, and the replay 3 to 5 more. [check.sh](../check.sh) runs the builds and tests of all folders. The checks made at each stage are listed in [the table of stages](../README.md#checking), and WORK lies outside the tree. The stages require Lean 4.34.1 (through elan or via `LEANROOT`), gcc, llvm-mc and llvm-objdump, plus as and objcopy for both processors. `signs` needs, in addition, make, flock, llvm-objcopy and Python with numpy, numba and cryptography.

The Makefiles and scripts build for the processor that they run on. DIR is an absolute path to an empty folder outside the tree, and no two builds share a DIR. Rule [D1](RULES.md#d1) describes how a build for a party is made.

The demo generates a key at 3 of 4, makes the test signature of rule [D9](RULES.md#d9) with one holder staying silent after the batch, reshares to 2 of 4 with the accompanying test, and retires the old parties. It takes a new folder as WORK and needs flock, the Python package cryptography with ML-DSA support, and a large `ulimit -l` (or `MOULIN_UNLOCKED=1`, meant for tests only).

The tests depend on numpy, numba, llvmlite, scipy and cryptography, as listed in [requirements.txt](../requirements.txt). Some also need clang, rustc, LLVM or Bouncy Castle, with `BC_JAR` set to the jar. They run in a second copy of the tree, as they leave behind files that D1 keeps out of builds for parties.

## Layout

The Lean modules for this folder are kept in two places. [lean](lean) holds those that contain constants of ML-DSA-65; those that do not vary between folders are in the folders `all` and `quorum` under [shared](../shared). Modules sharing a name in quorum-65 and quorum-87 differ, and hence each folder has a separate build.

| Modules | Content |
|-|-|
| Lang, Processor, Small | the language with its leakage, program logic and printers; calls on the processor model; the back end |
| Fips, Kem | the hash functions, the verifier and ML-KEM over the definitions of note 000014; ML-KEM as a program |
| Moulin, MoulinProg, MoulinBinary, Honest | games, the specification on bytes and the static theorems; the programs and their refinement; the binaries; honest runs |
| Adaptive, AdaptiveBinary, ByRun | adaptive corruption, on programs and binaries; key generations counted by run |
| Caller, CallerProg, CallerBinary | the tests of the calling program: statements and the game with calling programs; the program and its contracts; the binaries |
| SelfTarget, OneOracle, OneOracleAdaptive | SelfTargetMSIS with one oracle, and the theorems restated on it |
| Coordinator, CoordinatorProg, CoordinatorBinary | the coordinator's code for online phases and disputes, and its record and tests for batches |
| Model | the typed model of the protocol and its proof, with the lighter layer in Model/Lighter |
| Calls, Oracle, Prog, Quantum | encodings and calls; the streams of ExpandA and SampleInBall; arithmetic, sampling and assembly of signatures as programs; quantum queries |
| Steps, StepsSponge | statements on the relation of runs |
| Sponge, SpongeProg, SpongeJoin, SpongeKem, SpongeEnd | the bounds over a random permutation |

Code and hints come from the Tool\* modules in Small, MoulinBinary and CoordinatorBinary, which the theorems do not trust.

| Path | Content |
|-|-|
| [moulin/gen](moulin/gen), [gen-phase](moulin/gen-phase), [gen-batch](moulin/gen-batch) | C and Rust printed from the parties' program; C printed from the coordinator's programs for online phases and for batches |
| [moulin/binary](moulin/binary) | the binaries with headers, [maps for their listings](../README.md#reading-the-binaries) and a Makefile; those of a party have 456,736 bytes (x86-64) and 333,936 bytes (AArch64) and use 2,537,856 bytes of workspace |
| [moulin/gen-caller](moulin/gen-caller) | the tests and hashes of the calling program, in C printed from a proved program |
| [moulin/caller](moulin/caller/README.md) | the rest of the calling program of a party and of the coordinator, in C written by hand |
| [moulin/COORDINATOR.md](moulin/COORDINATOR.md) | the rules of an honest coordinator |
| [moulin/ref](moulin/ref), [moulin/tests](moulin/tests/README.md), [moulin/honest/tests](moulin/honest/tests) | a second implementation in Python, tests and their results |
| moulin/check\*, moulin/binary/check | the lists of theorems on binaries and the signing scripts that build.py runs |
| [sponge](sponge/README.md) | guide, checks and tests for the bounds over a permutation |

The tests also draw on the drivers and leakage tools in [kit](../kit/README.md), and the proofs are independent of them.

## Trusted components

[The proof on binaries](../../proofs/machine-code.md#8-assumed-trusted-and-owed-by-the-caller) enumerates the assumptions and trusted components that all folders share: Lean's kernel, the processor model, the script that compares the proved bytes to the files, the linker, the processors, and the standards in note 000014. This folder adds four more points.

- The C text of a party's calling program, 626 lines across moulin.c, system.c, system.h, glue.c, checks.c and sheet.h, is trusted. Besides managing storage, coins, approvals, the clock and the links, it sets MXCSR or DIT before each call and, on most of Intel's cores, asks for SSBD. Excluded from this text are its tests on namings, descriptions, files, frames, starts and requests, and all its hashes; these are the entries of a second proved program with separate binaries. A theorem extends the static bound on forgery to a model of the calling program ([section 9 of THEOREMS.md](THEOREMS.md#9-the-tests-of-the-calling-program)), while agreement between the C text and this model depends on reading and tests. The timing tests cover the entries of the party and eight of these tests. [Its README](moulin/caller/README.md) tells which rules it meets and where it falls short.
- The C written by hand for the coordinator, 1,374 lines including a separate Keccak implementation, is trusted only as far as output and the naming of parties go (rules G1 to G7).
- The printed C and Rust have no bounds stated for them. It is proved that their syntax trees have the events of the program, except for leakage and provided it does not fault, with the printers and compilers trusted. [Keep.lean](../shared/quorum/lean/MoulinProg/Keep.lean) removes two wipes and a mark from the printed wrappers around the parties' entries, while [Plain.lean](../shared/quorum/lean/CoordinatorProg/Plain.lean) prints the coordinator's programs without wipes and without a type check for secrets. Compiled entries may leave secret-dependent values behind in registers. No build but the one in moulin/binary runs the entries without trusting a compiler.
- ML-KEM is computed with Keccak itself, which is taken to be independent of the three oracles although inputs can coincide. The bounds for classical forgery in [sponge](sponge/README.md) model Keccak-<i>f</i> as a random permutation and include a term for such inputs.

## Tests

The tests check the printed C, the printed Rust and the binaries against the implementation in Python, and trace secrets into branches, addresses and leftover memory. They plant faults in programs and callers, measure the signing rate, pit false parties against the coordinator, and run attacks that barely satisfy and barely violate the premises on corruption and clones. Apart from reading, they are the only evidence for the hand-written C of the calling program and of the coordinator. Because the Python follows the design and the code, it is not an independent reading of the specification; the cases and planted faults were also designed around the program. [The tests' README](moulin/tests/README.md) gives the results and names the processors, and the output is in [results-x64.txt](moulin/tests/results-x64.txt) and [results-a64.txt](moulin/tests/results-a64.txt).

## Limits

- Any $`f + 1`$ parties of a committee that are ever corrupted or read leak the key, and past committees are no exception. Under this calling program, a machine that is resumed from a snapshot or restored whole can have its approvals replayed. It therefore counts against the $`f`$ once for every party that it holds or decides for.
- Only online phases tolerate silence. A batch or a key run cannot proceed without every party that starts it, and silent holders are traded off against clones. For instance, at 17 of 25 with $`f = 8`$ and all 25 parties as holders, a committee can absorb four silent holders and eight cloned parties, or eight silent holders and no cloned party. Clones accumulate for as long as the keys stay in use, and clones count toward these limits only if they are taken between calls, are never read and bring back no approval. An additional clone and $`f`$ corruptions, even ones made years later, can leak the key. The coordinator chooses the holders, and a batch among 17 cannot absorb any silent party.
- The security notion is weak unforgeability, and a refusal carries no power of veto. No theorem states a signing rate or proves that a batch terminates while a cheater is present.
- The games leave out the rule on erasing old shares (D9) and the binding of operators and use to a key (D2).
- One fault in a store can give the key. So can $`f`$ cheaters who have one leaked pair key of two honest parties.
- The theorems cover $`2^{59}`$ moves ($`2^{58}`$ in each stage for output and names), and refused calls are part of that total. That amounts to about $`2^{52}`$ [signatures among 25 parties](../../proofs/moulin-quorum.md#1-the-game), and the code keeps no count of the moves. As written, the solvers for adaptive corruption run in time exponential in the number of corruptions.
- A batch can terminate in round 3 and produce no finding. A source equal to zero causes this once in about 15,000 batches ([computed](../../code/calc/moulin/lighter-layer.py)), and the coordinator's error code does not tell a zero apart from a non-square.
- The store for one batch is 15 to 134 MB in size. A link with one such store may use up to 163 MB with short messages (220 MB with frames at their caps, 720 MB with a link filled to capacity). At $`N = 128`$ the coordinator may use up to 10 GB ([computed](../../code/calc/moulin/quorum-sizes.py)). The coordinator splits a batch among the messages of one call and never across calls, so a call carrying one message uses up a whole batch.
