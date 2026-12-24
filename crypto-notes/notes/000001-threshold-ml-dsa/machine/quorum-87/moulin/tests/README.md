# Tests of Moulin on a quorum at ML-DSA-87

The theorems of [this folder](../../README.md) cover the binaries of the parties, of the tests in their calling program, and of the coordinator for online phases, disputes and batches. The tests here supply the evidence for the rest, which is the hand-written C of a party's calling program and of the coordinator, the printed C and Rust after compilation, and the agreement between the processor model and real runs of complete calls. They also measure the signature rate and mount attacks both barely inside the premises of the theorems and barely past them.

Every test passes on Xeon and EPYC servers ([results-x64.txt](results-x64.txt), 307 rows) and on an Arm virtual machine that reports part 0xd41 ([results-a64.txt](results-a64.txt), 279 rows), in each case using the binaries built for that processor. Four of the faults planted as controls in the coordinator's C change no output and go undetected, for reasons given [below](#planted-faults).

## Running the tests

    JOBS=24 bash all.sh OUT quick|full [GROUP ...]

[all.sh](all.sh) builds the code and runs the tests in the folder OUT. It writes a line per test (name, size, result) to results-x64.txt or results-a64.txt in OUT, and the logs to OUT/log. On 24 cores, mode quick lasts about 15 minutes and mode full, without the group calls, an hour and a half. The group calls adds about an hour on 12 cores and needs 25 GB of disk. Because tests of the calling programs have deadlines, the group tools needs a machine that is not overloaded, and each of its rows may be tried twice.

The script needs gcc, clang, rustc with cargo, binutils, llvm-mc, llvm-mca, llvm-objdump, flock, and Python with numpy, numba, llvmlite, scipy and cryptography. It takes the stored shares of other programs from the folders quorum-65 and chained-65. `ROWS` is a pattern for the names of the tests to run; a Bouncy Castle jar in `BC_JAR` adds that library as a second stock verifier, and a folder with NIST's ML-KEM vectors in `ACVP` brings those vectors in.

The tests use five builds, which the result files label c (the printed C under gcc -O2), b (the binaries), c-rust (the printed Rust with overflow and bounds checks), c-asan (the printed C under the address and undefined-behaviour sanitizers) and t (the calling programs on the printed C). Since the seeds are fixed, most counts agree across all builds and both processors.

| Group | What it tests |
|-|-|
| runs | the scripts that build.py runs: key generation, batches, phases with silent and false holders, disputes and resharing, under a stock verifier; plays with adaptive corruption |
| reference | the implementation in Python against itself, then its traces and changed calls on all builds |
| units | single procedures at the borders of their contracts; one party of a large batch; one holder on chosen stores; ML-KEM |
| parties | false values, changed replies, refused starts, clones and erasure, at the entries of a party |
| coordinator | the coordinator's code against false, late and silent parties; fuzzing; large committees |
| ports | the coordinator in C against a port of the model coordinator of the Lean proofs |
| rates | the share of places that accept, refusals by Assemble and signatures for each batch |
| leakage | branches, addresses and operands on secrets, and what a call leaves behind |
| calls | calls of each kind in the other tests and changes of them, on compiled code against the binaries ([kit](../../../kit/README.md#calls-of-the-tests-replayed)); in mode quick only if named |
| tools | the calling program of a party and the coordinator as processes |
| times | recorded runs, replayed on the printed C and on the binaries |

## The reference

[moulin.py](../ref/moulin.py) is a second implementation that operates on bytes. Besides following [SPEC.md](../../../quorum-65/moulin/SPEC.md), it settles some points the way the Lean text and the program settle them, so it is not an independent reading of the specification. Where SPEC.md says a message or coins are empty and not read, it ignores them. Having no store, it has no test of room, and its coordinator decodes by searching over subsets and, in batches, accuses no party. [phasecoord.py](../ref/phasecoord.py) ports the coordinator's Lean definitions for phases and disputes by hand and has its own decoder. [coord_fn.py](../honest/tests/coord_fn.py) is a port of the model coordinator under the theorems on honest runs.

## Results

### Agreement of the builds

| Test | Size | Result |
|-|-|-|
| [selftest.py](../ref/selftest.py): key generation, resharing, refused starts, false descriptions, disputes, eleven batches (3 to 128 parties, $`f \le 2`$, packing 1 to 4) with honest and dishonest phases | 64 parts | all pass |
| [replay.py](replay.py): its traces on C, binaries, Rust and sanitized C | 81 traces, 169,019 calls on each | all replies equal, no report |
| [diffmut.py](diffmut.py), [edge/changed.sh](edge/changed.sh): changed inputs before true calls, against the reference | 1,005 on C and on the binaries; 5,453 on C and Rust | none differs |
| [edge/lone.py](edge/lone.py): one party of a whole batch, up to $`f = 63`$, 128 parties and packing 63 | 11 sizes on three builds, 9 of them with the reference; 5 under sanitizers | all messages equal |
| [edge/robust.py](edge/robust.py), [still.py](edge/still.py): one holder on chosen stores against a holder written after the Lean text; calls with an empty reply | 22 stores, 9,357 calls on each of three builds; 4,769 empty replies | none differs; stores unchanged |
| [edge/units.py](edge/units.py), [folds.py](edge/folds.py): procedures against Python integers | 24,526 calls on 125 procedures; 65,487 on 26 of the batch check | none differs |
| [play.c](../../../kit/calls/play.c): recorded and changed calls on gcc, clang, Rust and sanitized C against the binaries, also with a commit that fails | about 24,600 of parties, 17,500 of their calling program, 58,100 and 26,500 of the coordinator | reveals, replies and stores equal |
| [answers.py](../../../kit/calls/answers.py): procedures in sanitized C against Rust | 14,806 calls on 357 procedures | none differs |
| [coordmath.py](../../../kit/coordmath.py), [edge/own.py](edge/own.py): arithmetic, hashes and encodings of the coordinator, and small procedures that only it has, against Python integers | 4,191 comparisons, 1,797 calls | none differs |
| [lengths.py](../../../kit/lengths.py): messages of wrong lengths in each round, on the sanitized coordinator | 1,295 cases | refused; only the sender is named |
| [left.sh](../../../kit/caller/left.sh): secrets in memory whenever the calling program calls out | the demo and callertest.py | only those in [left.txt](left.txt) |
| [parts.sh](../../../kit/caller/parts.sh): single functions of the two programs, with failing system calls, jumps of the clock and odd answers | 31 cases | as expected |
| [kem.py](../../../kit/kem.py): printed ML-KEM-1024 in C and Rust | 5,000 results against cryptography, 70 of NIST's vectors | none differs |
| [ct/same.py](ct/same.py): binary against printed C, with reveals and both stores | 4,113 calls | none differs |
| [mixed.py](mixed.py): parties in Python with the coordinator in C | 18 phases, half with a silent holder | 18 signatures, no failure |

### Parties under attack

These tests target the printed C and the binaries.

| Test | Size | Result |
|-|-|-|
| [plays.py](plays.py): a cheating coordinator with silent, false and cloned holders | 145 plays at 3 of 5; 148 with 7 holders of 9 | as expected; the controls past the premise give two responses on one nonce |
| [columns.py](columns.py), [bent.py](bent.py): false values against the batch check, also pairs whose errors may cancel; changed replies under valid tags | 110 cases in key generation, 31 in a batch, 78 with a coordinator that skips its own tests; 1,475 replies | every false run stops |
| [plays2.py](plays2.py), [starts.py](starts.py), [used.py](used.py): false conversions, refused starts, repeated coins, errors in key runs and batches, used stores | 18, 73 and 32 cases | as expected |
| [blank.py](blank.py): starts of key runs on a description with a blank ML-KEM key, at lines that the party reads and at one that it does not read; keys that are 0 but for one byte | 24 cases | a blank key that is read stops the start, and the other starts are taken |
| [keys.py](keys.py): the key and the sums of the key test, read from the shares | 40 key generations | 39 pass and one stops, as a direct computation says |
| [heard.py](heard.py): the entry for disputes on chosen pair keys | 59 cases, 1,500 random rounds | no key of an honest pair is shown to $`f`$ corrupt parties |
| [twice.sh](twice.sh): a fault that skips a verdict in a dispute (C only) | 3,642 calls | 880 replies differ and hold zeros; without the second tests 851 hold a key or notes |
| [erased.py](erased.py): zeros in what is spent, after each step | 13 phases, 240,992 positions | all right |
| [foreign.py](foreign.py), [heads.py](heads.py): descriptions and stored shares of quorum-65 and chained-65; all values of head bytes | 3 and 7 cases | no start on foreign data |
| [adaptive/run.sh](adaptive/run.sh): corruptions that reveal a party's secret, from which its stores are formed again | 27 plays and a toy | [as expected](adaptive/expected.txt) |

In the adaptive plays, five shares from three successive committees, within the counts, interpolate to no short value, and one extra corruption in any committee, even a retired one, produces the key and a forgery. Clones that responded to a changed reply or to a second request on the same nonce reveal nothing until parties are corrupted later. Once cloned and corrupted parties together reach the count at which the theorems call a session broken, the key is found, and one below it nothing of an uncorrupted party opens.

### The coordinator

No calling program opens a dispute. The coordinator's library still holds the dispute code, which these tests run on the printed C and on the binaries.

| Test | Size | Result |
|-|-|-|
| [stage.py](stage.py): up to $`f`$ liars with all secrets, late and declining holders, against the claims of the Lean statements and against phasecoord.py | 300 phases and 574 disputes with 5, 7 and 25 holders; 8 lists without a pair; 80 phases past the premises; 2 with 128 holders | no claim fails, all replies equal |
| the same, one kind of lie at a time | 51 kinds, 4 phases each | 48 kinds lead to a name, lateness or a claim; false echo tags (two kinds) and silence at the last call leave no finding |
| [judge.py](judge.py), [accuse.py](accuse.py), [copies.py](copies.py): faults of two parties among seven, a false prosecution, clones in batches | 372 cases; 1,896 tests; 9 batches among ten | no honest party is named |
| [beside.py](beside.py): batches that end with cheaters present, then phases on them | 41 plays at 3 of 5 and 5 of 7 | the honest stores meet the Lean predicates, and each outcome is the one that the stores give |
| [versus.py](versus.py): binaries against printed C | 54 kinds of fault, with 7 of 7 and 7 of 9 parties | equal |
| [fuzz](fuzz): recorded calls, changed, on sanitized C and on the binaries with guard pages | 589,760 calls (45,351 changed); 76,107 more (4,321 changed) | no report, none differs |
| [large.py](large.py), [flood.py](flood.py): the hand-written C under the address sanitizer at 5, 97 and 128 parties; 16,129 claims at 128 | 52 cases | as expected |
| [ledger.py](ledger.py): the record of findings against a port of its Lean definition | 900,000 steps | none differs |
| [drive.py](../honest/tests/drive.py), [tie.py](../honest/tests/tie.py), [false.py](../honest/tests/false.py): the port of the model coordinator drives parties, and replies as the C does on records and on false values (C only) | 80 phases; 1,589 replies; 185 forks of two batches | none fails, none differs; 9 forks fail the audit, which the model lacks |

### Leakage

The scenarios are recorded calls to the 14 entries with secret inputs. They are collected from all rounds of key generation, resharing and batches (packing 1, 2, 3 and 8), from phases with up to 128 holders, and from disputes. [The tools](../../../kit/README.md) are common to all folders. A result covers the build named and the paths that were run. The entry that assembles a signature has no secret and is read statically only.

| Test | Binary, x86-64 | gcc -O2 | clang -O2 | rustc, level 2 |
|-|-|-|-|-|
| static pass and taint on 4,113 calls | clean | clean | clean | clean |
| blocks that ran | 3,924 of 4,344 | 4,497 of 4,841 | 5,056 of 5,842 | 6,100 of 8,241 |
| traces on random secrets and on those of another party, 329 calls | equal | equal | equal | equal |
| upper halves of 64-bit factors | equal | equal | not run | not run |
| stack and workspace after a call | clean | clean | clean | clean |
| calls after which a register depends on a secret | 0 of 329 | 317 of 329 | 307 of 329 | 294 of 329 |
| stack reached, against the final wipe | not run | inside | inside | inside |

The Rust build uses `-C llvm-args=-x86-cmov-converter=false`, the flag that rule [D10](../../../quorum-65/RULES.md#d10) prescribes, and [ct/cmov.sh](ct/cmov.sh) checks on a sample that cargo passes it. If the flag is left out, taint on the 329 calls uncovers a branch on a secret in key generation ([details](../../README.md#compiled-rust)). [ct/arm.sh](ct/arm.sh) drives the binary through the same 329 calls on AArch64. There the traces and the upper halves are equal, and stack, workspace and registers come out clean after each call. [spy.sh](../binary/tests/spy.sh) wraps the 373 calls of the demo on each processor. It checks readiness on entry, the registers at the 738 commits and replies, and the wipes and the store on return, and it records no failure. Callbacks go 592 bytes deep into the stack on x86-64 and 952 bytes deep on AArch64.

### The calling programs

| Test | Size | Result |
|-|-|-|
| [callertest.py](callertest.py): damaged stored shares, changed descriptions, blank and malformed ML-KEM keys, refused approvals, kills, false frames, clocks, silent and false parties, streams of messages, retiring | 216 cases, on binaries and on printed C | as expected |
| [approvers.py](approvers.py): namings of owner, use and operators | 159 attacks and slips, 25 controls, on both builds | each attack stops, each control passes |
| [cuts.py](cuts.py): what is left on the stacks when a call is cut by a signal; missing and damaged files | 39 cases, on both builds | as expected |
| [pairs.py](pairs.py): each call of a dispute is declined; false tags make pairs, and the coordinator signs around them | 19 cases at 2 of 4 | as expected |
| [marks.py](marks.py): two programs with different marks; changed binaries and objects | 37 cases | each program refuses the other's files and runs on its own code only |
| [texts.py](texts.py): the test of namings under sanitizers, against a model with regular expressions | 30,000 texts, 5,139 taken | none differs |
| [checks.py](../../../kit/caller/checks.py): the proved tests of the calling program, printed C under sanitizers and the binary, against a reference in plain C and Python's hash functions | 20,000 cases | none differs |
| the same with secret inputs marked, under valgrind (gcc, clang, the binary for x86-64); [spy.sh](../binary/tests/spy.sh) at the calls of this binary in the demo | 2,000 cases; about 1,900 calls | no finding; a comparison that stops early is seen |
| [stream.py](stream.py), [wide.py](wide.py), [many.py](many.py): late answers, waits and cut returns; 17 of 25 with eight liars; long namings at 85 of 128 | 6, 2 and 5 cases | all sign or pass; only liars are named or late, and each pair holds one |

## Rates

[rates.py](rates.py) generates fresh keys, exhausts complete batches of 32 nonces with every party acting as a holder, and reads each place's verdict from the shares. Under the model of [the lighter layer](../../../../specs/moulin-lighter-layer.md), the probability that a place accepts is 0.751, and the probability that a list of three places contains no accepting place is 0.015. The printed C and both binaries yield identical counts.

| Run | Keys, batches, phases | Signatures | Places that accept | Empty lists of three | Refused by Assemble |
|-|-|-|-|-|-|
| 3 of 5, $`f = 1`$, packing 2 | 4, 8, 184 | 175 (21.9 a batch) | 395 of 528 = 0.748 | 4 of 176 | 4 of 179 |
| the same, one holder silent, false or left out | 4, 8, 186 | 176 (22.0) | 360 of 474 = 0.759 | 4 of 158 | 2 of 178 |
| 17 of 25, $`f = 8`$, packing 5 | 16, 64, 1,494 | 1,400 (21.9) | 3,320 of 4,359 = 0.762 | 22 of 1,453 | 65 of 1,465 (4.4%) |

At the 5% level, no count deviates from the model. None of the phases fails, every released challenge is the first one selected, no honest holder is named, and cryptography accepts every signature. Bouncy Castle, which is given every fifth signature, accepts each of them. The rates are not set by any theorem.

## Times

The table gives processor time on one Xeon core, for the printed C compiled with gcc and for the binary, taken from [record.py](record.py) and [bench.py](bench.py). Party 0's figures are medians of nine replays of each call. The coordinator's are medians of five replays on a single thread. [The benchmarks](../../../../benchmarks/designs/moulin-quorum-replays.txt) hold the output, and the cost of a signature is on [their page](../../../../benchmarks/designs/moulin-quorum.md).

| | 3 of 5 | 17 of 25 | 17 of 25, 17 holders, packing 1 | 67 of 100 | 85 of 128 |
|-|-|-|-|-|-|
| party: key generation, s | 0.076 / 0.103 | 0.152 / 0.186 | 0.152 / 0.186 | 0.408 / 0.466 | 0.503 / 0.569 |
| party: batch, s | 1.51 / 1.94 | 1.22 / 1.46 | 3.81 / 4.79 | 1.83 / 2.04 | 2.15 / 2.38 |
| party: phase, ms | 11.9 / 15.7 | 13.1 / 17.4 | 12.7 / 16.6 | 16.9 / 21.4 | 18.8 / 23.7 |
| coordinator: batch, s | 0.85 / 0.85 | 2.66 / 2.65 | 3.53 / 3.51 | 18.9 / 18.9 | 30.0 / 30.0 |
| coordinator: phase, ms | 12.4 / 16.8 | 14.2 / 19.3 | 13.6 / 18.3 | 28.0 / 37.6 | 35.7 / 47.5 |

The group times repeats such records on the current machine. Its output is stored in [times-x64.txt](times-x64.txt); the output for the Arm virtual machine is in [times-a64.txt](times-a64.txt).

## Planted faults

| Control | Planted | Seen |
|-|-|-|
| [edge/slips.sh](edge/slips.sh): slips at borders in the printed C | 30 | 30 |
| [ct/plants.sh](ct/plants.sh): branches, addresses and divisions on secrets; secrets in public outputs; wide products (gcc, x86-64) | 46; 3; 3 | all |
| [ct/arm.sh](ct/arm.sh): leaks in the binary for AArch64 | 5 | 5 |
| [unwiped.sh](../binary/tests/unwiped.sh): a binary that skips one wipe | 1 | 1 |
| [callerholes.py](callerholes.py): tests removed from the calling program of a party and from the printed C of its tests | 141 | all |
| [plants.sh](plants.sh): faults in the printed coordinator; false blames by its C | 16; 2 | all seen; both refused by the proved code |
| [plants-coord.sh](plants-coord.sh): faults in the coordinator's hand-written C | 65 | 61 |
| [planted.sh](../honest/tests/planted.sh): changes in the port of the model coordinator | 10 | 10 |

The four faults of plants-coord.sh that are not seen change no call, finding or signature. In mode full, all.sh fails if another one escapes, if a case fails with no fault planted, if a planted run of judge.py or versus.py times out, or if those scripts do not reach 2, 12 or 33. The reasons for the four rely on the functions that the coordinator's programs are proved to follow (`serves` and `batchCoords` in [THEOREMS.md](../../../quorum-65/THEOREMS.md)) and on a reading of the C.

- 2 hands an answer over twice in one wave. [`take`](../../lean/Coordinator/PhaseCoord.lean#L124) ignores an answer where no call is open.
- 12 asks for claims on echo tags of holders that answered. [`claim`](../../lean/Coordinator/PhaseCoord.lean#L249) gives such a claim only where `said` marks the echo tags, and [`answer`](../../lean/Coordinator/PhaseCoord.lean#L106) sets that mark only on an empty answer.
- 33 replays beside a missing disclosure. Without tags, [`tell`](../../lean/Coordinator/Ledger.lean#L107) repeats its verdict on the length and opens no replay.
- 43 lets an answer to a closed call serve the next one. A call opens only at a holder whose last call was answered ([`Due`](../../lean/Coordinator/PhaseCoord.lean#L200), [`release`](../../lean/Coordinator/PhaseCoord.lean#L208)), and the end of a poll or phase drops all that is awaited, so no such answer can come. The three scripts that run the planted program, pairs.py, stream.py and callertest.py, do not reach the planted line.

These cases and planted faults are tailored to the program. A blind sample from [mutants.toml](../../../../mutants.toml) holds 266 small changes of the printed C and Rust and of the C in [caller](../caller). Of these, 23 do not build or give the same program, 225 fail a test, and 18 pass every test. [The list of the missed changes](../../../../mutants-survivors.txt) states a reason for each.

## What no test shows

- All tests run on a single machine with no network between the parties. The calling programs may run with unlocked memory.
- Time on processors is measured [elsewhere](../../../../bench/ct/README.md#the-proved-binaries). The leakage tests observe what the leakage model captures, on the paths that the scenarios follow. Leakage testing of the output of gcc, clang and rustc covers x86-64 only and level 2 only, with taint in batches up to $`f = 2`$ and traces and residue at $`f = 1`$. In the runs on the secrets of another party, a call that no other party makes keeps its secrets.
- The reference executes entire batches and phases up to $`f = 2`$. Beyond that, the comparison covers one party or one holder at a time.
- No faults are planted in the Lean programs. Sanitizer builds have a control only for the coordinator's C.
- Batches with several liars are exercised with at most 25 parties. Above 25 parties, the coordinator runs as a process only in key generation and at the start of a resharing. Rates are measured up to $`f = 8`$.
- No test exercises calls at a corrupted party or disputes after a corruption.
