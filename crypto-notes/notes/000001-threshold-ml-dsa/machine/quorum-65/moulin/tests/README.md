# Tests of Moulin on a quorum at ML-DSA-65

The theorems of [this folder](../../README.md) cover the binaries of the parties, of the tests in their calling program, and of the coordinator for online phases, disputes and batches. The tests here supply the evidence for the rest, which is the hand-written C of a party's calling program and of the coordinator, the printed C and Rust after compilation, and the agreement between the processor model and real runs of complete calls. They also measure the signature rate and mount attacks both barely inside the premises of the theorems and barely past them.

The tests all pass on Xeon and EPYC servers ([results-x64.txt](results-x64.txt), 307 rows) and on an Arm virtual machine that reports part 0xd41 ([results-a64.txt](results-a64.txt), 279 rows), with each processor running the binaries made for it. Four of the faults planted as controls in the coordinator's C alter no output and go undetected, for reasons given [below](#planted-faults).

## Running the tests

    JOBS=24 bash all.sh OUT quick|full [GROUP ...]

[all.sh](all.sh) builds the code and runs the tests in the folder OUT. It writes a line per test (name, size, result) to results-x64.txt or results-a64.txt in OUT, and the logs to OUT/log. On 24 cores, mode quick lasts about 15 minutes and mode full, without the group calls, an hour and a half. The group calls adds about an hour on 12 cores and needs 25 GB of disk. Because tests of the calling programs have deadlines, the group tools needs a machine that is not overloaded, and each of its rows may be tried twice.

The script needs gcc, clang, rustc with cargo, binutils, llvm-mc, llvm-mca, llvm-objdump, flock, and Python with numpy, numba, llvmlite, scipy and cryptography. It takes the stored shares of other programs from the folders quorum-87 and chained-65. `ROWS` is a pattern for the names of the tests to run; a jar of Bouncy Castle in `BC_JAR` adds that library as a second stock verifier, and a folder of NIST's ML-KEM vectors in `ACVP` brings those vectors in.

The runs involve five builds, labelled in the result files as follows: c for the printed C under gcc -O2, b for the binaries, c-rust for the printed Rust with overflow and bounds checks, c-asan for the printed C under the address and undefined-behaviour sanitizers, and t for the calling programs on the printed C. With the seeds fixed, most counts agree across all builds and across both processors.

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

[moulin.py](../ref/moulin.py) is a second implementation, working on bytes. It follows [SPEC.md](../SPEC.md) but borrows some answers from the Lean text and the program, and for that reason it is no independent reading of the specification. It ignores a message or coins wherever SPEC.md says they are empty and not read. Having no store, it lacks any test of room, and its coordinator decodes by trying subsets and identifies no party in batches. [phasecoord.py](../ref/phasecoord.py) ports by hand the coordinator's Lean definitions for phases and disputes and adds a separate decoder. [coord_fn.py](../honest/tests/coord_fn.py) ports the model coordinator on which the theorems about honest runs are stated.

## Results

### Agreement of the builds

| Test | Size | Result |
|-|-|-|
| [selftest.py](../ref/selftest.py): key generation, resharing, refused starts, false descriptions, disputes, eleven batches (3 to 128 parties, $`f \le 2`$, packing 1 to 4) with honest and dishonest phases | 64 parts | all pass |
| [replay.py](replay.py): its traces on C, binaries, Rust and sanitized C | 81 traces, 167,481 calls on each | all replies equal, no report |
| [diffmut.py](diffmut.py), [edge/changed.sh](edge/changed.sh): changed inputs before true calls, against the reference | 1,005 on C and on the binaries; 5,451 on C and Rust | none differs |
| [edge/lone.py](edge/lone.py): one party of a whole batch, up to $`f = 63`$, 128 parties and packing 63 | 11 sizes on three builds, 9 of them with the reference; 5 under sanitizers | all messages equal |
| [edge/robust.py](edge/robust.py), [still.py](edge/still.py): one holder on chosen stores against a holder written after the Lean text; calls with an empty reply | 22 stores, 9,340 calls on each of three builds; 5,798 empty replies | none differs; stores unchanged |
| [edge/units.py](edge/units.py), [folds.py](edge/folds.py): procedures against Python integers | 24,313 calls on 125 procedures; 52,953 on 26 of the batch check | none differs |
| [play.c](../../../kit/calls/play.c): recorded and changed calls on gcc, clang, Rust and sanitized C against the binaries, also with a commit that fails | about 24,300 of parties, 17,300 of their calling program, 57,700 and 36,000 of the coordinator | reveals, replies and stores equal |
| [answers.py](../../../kit/calls/answers.py): procedures in sanitized C against Rust | 15,110 calls on 358 procedures | none differs |
| [coordmath.py](../../../kit/coordmath.py), [edge/own.py](edge/own.py): arithmetic, hashes and encodings of the coordinator, and small procedures that only it has, against Python integers | 4,191 comparisons, 1,797 calls | none differs |
| [lengths.py](../../../kit/lengths.py): messages of wrong lengths in each round, on the sanitized coordinator | 1,295 cases | refused; only the sender is named |
| [left.sh](../../../kit/caller/left.sh): secrets in memory whenever the calling program calls out | the demo and callertest.py | only those in [left.txt](left.txt) |
| [parts.sh](../../../kit/caller/parts.sh): single functions of the two programs, with failing system calls, jumps of the clock and odd answers | 31 cases | as expected |
| [kem.py](../../../kit/kem.py): printed ML-KEM-768 in C and Rust | 5,000 results against cryptography, 70 of NIST's vectors | none differs |
| [ct/same.py](ct/same.py): binary against printed C, with reveals and both stores | 4,109 calls | none differs |
| [mixed.py](mixed.py): parties in Python with the coordinator in C | 18 phases, half with a silent holder | 16 signatures, no failure |

### Parties under attack

These tests target the printed C and the binaries.

| Test | Size | Result |
|-|-|-|
| [plays.py](plays.py): a cheating coordinator with silent, false and cloned holders | 145 plays at 3 of 5; 151 with 7 holders of 9 | as expected; the controls past the premise give two responses on one nonce |
| [columns.py](columns.py), [bent.py](bent.py): false values against the batch check, also pairs whose errors may cancel; changed replies under valid tags | 110 cases in key generation, 31 in a batch, 78 with a coordinator that skips its own tests; 1,475 replies | every false run stops |
| [plays2.py](plays2.py), [starts.py](starts.py), [used.py](used.py): false conversions, refused starts, repeated coins, errors in key runs and batches, used stores | 18, 72 and 32 cases | as expected |
| [blank.py](blank.py): starts of key runs on a description with a blank ML-KEM key, at lines that the party reads and at one that it does not read; keys that are 0 but for one byte | 24 cases | a blank key that is read stops the start, and the other starts are taken |
| [keys.py](keys.py): the key and the sums of the key test, read from the shares | 40 key generations | 39 pass and one stops, as a direct computation says |
| [heard.py](heard.py): the entry for disputes on chosen pair keys | 60 cases, 1,500 random rounds | no key of an honest pair is shown to $`f`$ corrupt parties |
| [twice.sh](twice.sh): a fault that skips a verdict in a dispute (C only) | 3,632 calls | 877 replies differ and hold zeros; without the second tests 852 hold a key or notes |
| [erased.py](erased.py): zeros in what is spent, after each step | 13 phases, 240,992 positions | all right |
| [foreign.py](foreign.py), [heads.py](heads.py): descriptions and stored shares of quorum-87 and chained-65; all values of head bytes | 3 and 7 cases | no start on foreign data |
| [adaptive/run.sh](adaptive/run.sh): corruptions that reveal a party's secret, from which its stores are formed again | 27 plays and a toy | [as expected](adaptive/expected.txt) |

In the adaptive plays, five shares from three successive committees, within the counts, do not interpolate to any short value, but one corruption more in any committee, retired ones included, produces the key and a forgery. Clones that answered a changed reply, or a second request on a nonce, disclose nothing until parties are later corrupted. The key is recovered once cloned and corrupted parties together reach the count at which the theorems call a session broken, but at one below that count nothing of an uncorrupted party opens.

### The coordinator

No calling program opens a dispute. The coordinator's library still holds the dispute code, which these tests run on the printed C and on the binaries.

| Test | Size | Result |
|-|-|-|
| [stage.py](stage.py): up to $`f`$ liars with all secrets, late and declining holders, against the claims of the Lean statements and against phasecoord.py | 300 phases and 571 disputes with 5, 7 and 25 holders; 8 lists without a pair; 80 phases past the premises; 2 with 128 holders | no claim fails, all replies equal |
| the same, one kind of lie at a time | 51 kinds, 4 phases each | 48 kinds lead to a name, lateness or a claim; false echo tags (two kinds) and silence at the last call leave no finding |
| [judge.py](judge.py), [accuse.py](accuse.py), [copies.py](copies.py): faults of two parties among seven, a false prosecution, clones in batches | 372 cases; 1,896 tests; 9 batches among ten | no honest party is named |
| [beside.py](beside.py): batches that end with cheaters present, then phases on them | 41 plays at 3 of 5 and 5 of 7 | the honest stores meet the Lean predicates, and each outcome is the one that the stores give |
| [versus.py](versus.py): binaries against printed C | 54 kinds of fault, with 7 of 7 and 7 of 9 parties | equal |
| [fuzz](fuzz): recorded calls, changed, on sanitized C and on the binaries with guard pages | 600,120 calls (45,051 changed); 78,096 more (5,027 changed) | no report, none differs |
| [large.py](large.py), [flood.py](flood.py): the hand-written C under the address sanitizer at 5, 97 and 128 parties; 16,129 claims at 128 | 52 cases | as expected |
| [ledger.py](ledger.py): the record of findings against a port of its Lean definition | 900,000 steps | none differs |
| [drive.py](../honest/tests/drive.py), [tie.py](../honest/tests/tie.py), [false.py](../honest/tests/false.py): the port of the model coordinator drives parties, and replies as the C does on records and on false values (C only) | 80 phases; 1,577 replies; 185 forks of two batches | none fails, none differs; 10 forks fail the audit, which the model lacks |

### Leakage

The scenarios are calls to the 14 entry points that take secrets, captured in each round of key generation, resharing and batches (packing 1, 2, 3 and 8), in phases of 128 holders or fewer, and in disputes. [The tools](../../../kit/README.md) are common to all folders. The scope of a result is the named build and the paths that ran. The entry point that assembles a signature takes no secret, and static reading is the only check it gets.

| Test | Binary, x86-64 | gcc -O2 | clang -O2 | rustc, level 2 |
|-|-|-|-|-|
| static pass and taint on 4,109 calls | clean | clean | clean | clean |
| blocks that ran | 3,920 of 4,340 | 4,486 of 4,826 | 5,083 of 5,865 | 6,106 of 8,241 |
| traces on random secrets and on those of another party, 336 calls | equal | equal | equal | equal |
| upper halves of 64-bit factors | equal | equal | not run | not run |
| stack and workspace after a call | clean | clean | clean | clean |
| calls after which a register depends on a secret | 0 of 336 | 324 of 336 | 314 of 336 | 301 of 336 |
| stack reached, against the final wipe | not run | inside | inside | inside |

The Rust code is compiled with `-C llvm-args=-x86-cmov-converter=false`, the flag that rule [D10](../../RULES.md#d10) prescribes, and [ct/cmov.sh](ct/cmov.sh) checks on a sample that cargo passes it. A build that omits the flag also shows no branch on a secret under taint on the 336 calls. [ct/arm.sh](ct/arm.sh) replays the same 336 calls through the binary on AArch64 and finds equal traces and upper halves, with no call leaving a trace in stack, workspace or registers. [spy.sh](../binary/tests/spy.sh) wraps the 373 calls of the demo on each processor, checking readiness on entry, the registers at the 738 commits and replies, and the wipes and the store on return, and no check fails. The stack reached by callbacks is 592 bytes on x86-64 and 952 bytes on AArch64.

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

[rates.py](rates.py) generates fresh keys, consumes batches of 32 nonces to the end with all parties as holders, and recovers the verdict at each place from the shares. The model of [the lighter layer](../../../../specs/moulin-lighter-layer.md) puts the chance that a place accepts at 0.683, and the chance that a list of three places has no accepting place at 0.032. The counts agree across the printed C and both binaries.

| Run | Keys, batches, phases | Signatures | Places that accept | Empty lists of three | Refused by Assemble |
|-|-|-|-|-|-|
| 3 of 5, $`f = 1`$, packing 2 | 4, 8, 186 | 172 (21.5 a batch) | 368 of 531 = 0.693 | 4 of 177 | 8 of 180 |
| the same, one holder silent, false or left out | 4, 8, 181 | 163 (20.4) | 295 of 438 = 0.674 | 5 of 146 | 5 of 168 |
| 17 of 25, $`f = 8`$, packing 5 | 16, 64, 1,433 | 1,270 (19.8) | 2,812 of 4,095 = 0.687 | 49 of 1,365 | 96 of 1,366 (7.0%) |

No count differs significantly from the model at the 5% level. No phase fails, the challenge released is always the first one selected, no honest holder is ever named, all signatures verify under cryptography, and Bouncy Castle, which gets one signature in five, accepts each one it gets. No theorem pins down these rates.

## Times

The entries are processor times on one core of the Xeon, for the printed C compiled with gcc and for the binary, obtained with [record.py](record.py) and [bench.py](bench.py). For party 0 an entry is the median of nine replays of each call, and for the coordinator the median of five replays on one thread. The output goes to [the benchmarks](../../../../benchmarks/designs/moulin-quorum-replays.txt), and the cost of a signature appears on [their page](../../../../benchmarks/designs/moulin-quorum.md).

| | 3 of 5 | 17 of 25 | 17 of 25, 17 holders, packing 1 | 67 of 100 |
|-|-|-|-|-|
| party: key generation, s | 0.068 / 0.094 | 0.139 / 0.169 | 0.139 / 0.169 | 0.375 / 0.427 |
| party: batch, s | 1.11 / 1.44 | 0.93 / 1.12 | 2.74 / 3.40 | 1.43 / 1.59 |
| party: phase, ms | 9.6 / 13.1 | 10.6 / 14.3 | 10.0 / 13.2 | 14.5 / 18.4 |
| coordinator: batch, s | 0.67 / 0.64 | 2.07 / 2.03 | 2.75 / 2.72 | 14.7 / 14.4 |
| coordinator: phase, ms | 9.9 / 13.7 | 11.8 / 16.4 | 11.0 / 15.1 | 27.4 / 35.5 |

The group times repeats records of this kind on whichever machine runs it. Its output is in [times-x64.txt](times-x64.txt), with that for the Arm virtual machine in [times-a64.txt](times-a64.txt).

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

The four faults of plants-coord.sh that are not seen change no call, finding or signature. In mode full, all.sh fails if another one escapes, if a case fails with no fault planted, if a planted run of judge.py or versus.py times out, or if those scripts do not reach 2, 12 or 33. The reasons for the four come from the functions that the coordinator's programs are proved to follow (`serves` and `batchCoords` in [THEOREMS.md](../../THEOREMS.md)) and from a reading of the C.

- 2 hands an answer over twice in one wave. [`take`](../../lean/Coordinator/PhaseCoord.lean#L124) ignores an answer where no call is open.
- 12 asks for claims on echo tags of holders that answered. [`claim`](../../lean/Coordinator/PhaseCoord.lean#L249) gives such a claim only where `said` marks the echo tags, and [`answer`](../../lean/Coordinator/PhaseCoord.lean#L106) sets that mark only on an empty answer.
- 33 replays beside a missing disclosure. Without tags, [`tell`](../../lean/Coordinator/Ledger.lean#L107) repeats its verdict on the length and opens no replay.
- 43 lets an answer to a closed call serve the next one. A call opens only at a holder whose last call was answered ([`Due`](../../lean/Coordinator/PhaseCoord.lean#L200), [`release`](../../lean/Coordinator/PhaseCoord.lean#L208)), and the end of a poll or phase drops all that is awaited, so no such answer can come. The three scripts that run the planted program, pairs.py, stream.py and callertest.py, do not reach the planted line.

These cases and planted faults are tailored to the program. A blind sample from [mutants.toml](../../../../mutants.toml) holds 1,188 small changes of the printed C and Rust and of the C in [caller](../caller). Of these, 117 do not build or give the same program, 933 fail a test, 9 make a test hang, and 129 pass all tests. [The list of the missed changes](../../../../mutants-survivors.txt) explains each entry.

## What no test shows

- The tests put all parties on one machine, with no network in between, and let the calling programs run with unlocked memory.
- Time on processors is measured [elsewhere](../../../../bench/ct/README.md#the-proved-binaries). The leakage tests see what the leakage model sees, along the paths that the scenarios take. Leakage tests of the output of gcc, clang and rustc use x86-64 at level 2 and no other target or level. Compiled code is tested for taint in batches up to $`f = 2`$, and for traces and residue at $`f = 1`$. A call unique to one party keeps its secrets in the runs on the secrets of another party.
- Up to $`f = 2`$ the reference runs whole batches and phases. At higher values, the comparison goes one party or one holder at a time.
- The Lean programs receive no planted faults, and the builds under sanitizers have a control for the coordinator's C and for no other code.
- Batches with several liars are played with up to 25 parties. With more than 25 parties, the coordinator runs as a process only in key generation and at the start of a resharing. Rate measurements go up to $`f = 8`$.
- No scenario plays calls at a corrupted party or disputes after a corruption.
