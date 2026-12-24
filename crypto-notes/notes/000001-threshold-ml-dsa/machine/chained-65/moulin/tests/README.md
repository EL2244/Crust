# Tests of chained Moulin at ML-DSA-65

The theorems of [this folder](../../README.md) cover a party's program, the tests and hashes of its calling program, and the binaries of both. The tests supply the evidence for everything else, namely the C text of the calling program, the coordinator in C, the printed C and Rust once compiled, and end-to-end calls of the binaries on real processors. The tests also measure how often online phases sign. In addition, they run attacks that barely satisfy the premises of the theorems and attacks that barely violate them.

Every test passes on Xeon and EPYC servers ([results-x64.txt](results-x64.txt), 166 rows) and on an Arm virtual machine that reports part 0xd41 ([results-a64.txt](results-a64.txt), 149 rows), each with the binary for that processor. Of the 111 holes planted in the printed C, the tests miss 6, which are listed under [planted faults](#planted-faults). The folder [chained-44](../../../chained-44/moulin/tests/README.md) runs the same script at the sizes there.

## Running the tests

    JOBS=16 bash all.sh OUT quick|full [GROUP ...]

[all.sh](all.sh) builds the code, runs the tests in the folder OUT, and writes a line per test (name, size, result) to results-x64.txt or results-a64.txt in OUT, with the logs in OUT/log. Called again on OUT, it reruns only what has not passed; `ROWS` is a pattern for the names of the tests to run. The sizes are set in [sizes.sh](sizes.sh). The quick mode runs in roughly 8 minutes on 16 cores and omits the groups rates, holes, leakage and times. The full mode runs in roughly an hour and needs up to 6 GB for a single test. The group calls adds about an hour on 12 cores and needs 25 GB of disk.

The script requires gcc, clang, rustc with cargo, binutils, llvm-mc, llvm-mca, llvm-objdump, flock and Python with [these packages](../../../requirements.txt). It also builds chained-44, which the tests across programs use. When `BC_JAR` points to the Bouncy Castle jar, that jar acts as a second verifier. When `ACVP` points to a folder holding NIST's ML-KEM vectors, those vectors are also run.

Five builds take part: the printed C under gcc -O2 (c in the result files), the binary (b), the printed Rust with overflow and bounds checks (c-rust), the printed C under clang -O3 (c-clang3), and the calling programs on the printed C (t). Because the seeds are fixed, most counts come out identical on every build and on both processors.

| Group | Subject |
|-|-|
| runs | the scripts that build.py runs: two keys, batches, signatures and a resharing under a stock verifier |
| reference | the [second program in Python](../SPEC.md#11-the-second-program-in-python) against itself, then its traces on all builds |
| changed | changed replies, chosen stores and chosen answers of the hash function, compared between builds and with the second program |
| units | single procedures at the borders of their contracts, and ML-KEM |
| parties | false values, a cheating coordinator, clones, used stores, erasure, and the naming of cheaters in a batch |
| ports | the coordinator in C against a port of the coordinator in the theorems on honest runs |
| rates | the share of places that accept, refusals by Assemble and signatures for each batch |
| holes | faults planted in the printed C |
| leakage | branches, addresses and operands on secrets, and what a call leaves behind |
| calls | calls of each kind in the other tests and changes of them, on compiled code against the binaries ([kit](../../../kit/README.md#calls-of-the-tests-replayed)); in mode quick only if named |
| tools | the calling program and the coordinator as processes |
| times | recorded runs, replayed on three builds |

Because it follows SPEC.md, and the Lean text wherever SPEC.md leaves a point open, the second program is not an independent reading. There is one known case in which it departs from the program. Given a start on an own stored share with a value out of range, the second program refuses it, while the program accepts it and leaves it to the caller (D3 of [RULES.md](../../RULES.md)).

## Agreement of the builds

| Test | Size | Result |
|-|-|-|
| [selftest.py](../ref/selftest.py): key generation, batches, phases and resharing at 3 of 5, 3 of 7, 5 of 9, 3 of 15 and 17 of 25; faults, false descriptions, shifted values, other encodings of hints | 11 parts | all pass |
| [replay.py](replay.py): its traces on C, binary, Rust and clang -O3 | 31 traces, 11,529 calls on each | all replies equal |
| all traces but those of 17 of 25 under the address and undefined-behaviour sanitizers | 6,242 calls | no report |
| [edge/run.c](edge/run.c): changed replies, often under valid tags, on gcc, clang, Rust and the binary | 8,419 calls; 1,821 under sanitizers | replies, reveals and stores equal |
| [edge/pycheck.py](edge/pycheck.py), [diffmut.py](diffmut.py): changed calls against the second program | 1,293 on C; 1,152 on C and on the binary | none differs |
| [edge/run.c](edge/run.c): one ready store with constant lists, 3 to 128 signers, $`f \le 62`$, on C, Rust and the binary | 8 stores, 2,160 changed calls | equal |
| [edge/hostile.sh](edge/hostile.sh): all answers of the hash function under one label replaced by a pattern, on C and Rust | 64 runs, 4,576 calls | equal, no fault |
| [edge/run.c](edge/run.c): one [recorded](record.py) party of 17 of 25 on C, Rust, the binary and sanitized C | 160 calls | equal |
| [edge/units.py](edge/units.py): procedures against Python integers, on gcc -O1, Rust and sanitized clang | 10,498 calls on 123 procedures | none differs |
| [play.c](../../../kit/calls/play.c): recorded and changed calls on gcc, clang, Rust and sanitized C against the binaries, also with a commit that fails | about 15,800 of parties, 14,700 of their calling program | reveals, replies and stores equal |
| [answers.py](../../../kit/calls/answers.py): procedures in sanitized C against Rust | 13,927 calls on 337 procedures | none differs |
| [coordmath.py](../../../kit/coordmath.py): arithmetic, hashes and encodings of the coordinator against Python integers | 4,191 comparisons | none differs |
| [lengths.py](../../../kit/lengths.py): messages of wrong lengths in each round, on the sanitized coordinator | 1,274 cases | refused; only the sender is named |
| [left.sh](../../../kit/caller/left.sh): secrets in memory whenever the calling program calls out | the demo and callertest.py | only those in [left.txt](left.txt) |
| [parts.sh](../../../kit/caller/parts.sh): single functions of the two programs, with failing system calls, jumps of the clock and odd answers | 21 cases | as expected |
| [kem.py](../../../kit/kem.py): printed ML-KEM-768 in C and Rust | 5,000 results against cryptography, 70 of NIST's vectors | none differs |
| [mixed.py](mixed.py): parties in Python with the coordinator in C | 3 of 5, 3 of 7 | 41 signatures, all accepted |
| [tie.py](../honest/tests/tie.py): the coordinator in C against [a port by hand](../honest/tests/coord_fn.py) of its Lean definition | 4 sessions up to 17 of 25, 3,982 replies | all bytes equal |

## Parties and coordinator under attack

These tests run on the printed C and on the binary.

| Test | Size | Result |
|-|-|-|
| [plays.py](plays.py): false values in each round, false requests and keys, clones, repeated coins | 40 plays | as expected; with all signers cloned, one nonce signs two messages |
| [plays2.py](plays2.py): false conversions of the key; equal coins and stored shares across this program and chained-44 | 16 plays | as expected |
| [judge.py](judge.py): one cheating party in a batch of 3 of 7, and whom the coordinator names | 52 cases at packing 2 and at packing 3 | as expected |
| [stale.py](stale.py): starts on used stores and later calls on other arrays, which D4 forbids | 15 cases, most of them controls | a used public part gives two valid signatures on one nonce |
| [blank.py](blank.py): starts of key runs on a description with a blank ML-KEM key, at lines that the party reads and at one that it does not read; keys that are 0 but for one byte | 24 cases | a blank key that is read stops the start, and the other starts are taken |
| [erased.py](erased.py): zeros in what is spent, after each step of two batches | 156,207 positions | all right; kits that a short list leaves idle stay until the batch ends |
| [keys.py](keys.py): the key and the sums of the key test, read from the shares | 400 key generations | 397 pass and 3 stop, as a direct computation says; a key that stops leaves no stored share |
| [callertest.py](callertest.py), [faults.py](faults.py), [cuts.py](cuts.py), [many.py](many.py), [marks.py](marks.py): damaged files, changed descriptions and namings, blank keys, approvals, signals, clocks, retiring, parties of another program | 79 (80 on C), 54, 36, 36 and 54 cases | as expected |
| [spy.sh](../binary/tests/spy.sh): registers, stack, workspace and store at each entry, callback and return of the binary in the demo | about 450 calls | no finding; frames of callbacks reach 592 bytes below the stack pointer of the call on x86-64 and 952 on AArch64 |
| [checks.py](../../../kit/caller/checks.py): the proved tests of the calling program, printed C under sanitizers and the binary, against a reference in plain C and Python's hash functions | 20,000 cases | none differs |
| the same with secret inputs marked, under valgrind (gcc, clang, the binary for x86-64); spy.sh at the calls of this binary in the demo | 2,000 cases; about 1,600 calls | no finding; a comparison that stops early is seen |

## Rates

Each run is honest and uses the binary, with 32 nonces per batch. The bits are read from the shares ([bits.py](bits.py), [rates/run.py](rates/run.py)). Simulating in the clear ([rates/sim.py](rates/sim.py), 4,800 batches on 200 keys) yields 0.683 as the fraction of places that accept, and 3.2% as the fraction of full lists in which none accepts.

| Committee | Batches, keys | Places that accept | Full lists with none | Refused by Assemble | Signatures for each batch |
|-|-|-|-|-|-|
| 3 of 5, packing 2 | 12, 4 | 0.696 ± 0.016 | 8 of 265 | 5 of 265 | 21.7 |
| 3 of 7, packing 3 | 21, 7 | 0.659 ± 0.013 | 17 of 439 | 16 of 440 | 20.2 |
| 17 of 25, packing 5 | 45, 15 | 0.687 ± 0.009 | 33 of 947 | 67 of 951 | 19.6 |

With 17 of 25, in every phase the coordinator released the first place that accepts, and never did both sides of a kit accept. No correlation of the bits, noise or shifts within a list, coin, nonce, batch or key is larger than two standard deviations ([rates/stats.py](rates/stats.py)). In [hints.py](../ref/hints.py), which simulates the refusals by Assemble, 130, 141 and 184 of 2,400 responses exceed 55 hints at $`f = 1, 8, 33`$ respectively. All 801 signatures from the runs of bits.py are accepted by Bouncy Castle.

## Times

Times are for party 0, which acts as dealer and signer, on a single core, as the median over nine replays per call ([record.py](record.py), [bench.py](bench.py)). Each cell gives the binary first, with the printed C under gcc 13 -O2 in brackets. Rows for x86-64 come from [the replays of the benchmarks](../../../../benchmarks/designs/moulin-quorum-replays.txt). Rows for AArch64 come from [times-a64.txt](times-a64.txt), which additionally reports clang -O3, bytes sent and the coordinator. The output of the group times on x86-64 is in [times-x64.txt](times-x64.txt).

| Committee | Processor | Key generation, s | Batch, s | Online phase, ms |
|-|-|-|-|-|
| 3 of 5, packing 2 | x86-64 | 0.058 (0.044) | 2.63 (1.87) | 12.6 (9.5) |
|  | AArch64 | 0.056 (0.036) | 2.50 (1.67) | 18.2 (10.9) |
| 17 of 25, packing 5 | x86-64 | 0.120 (0.102) | 1.54 (1.20) | 14.3 (11.1) |
|  | AArch64 | 0.121 (0.078) | 1.50 (1.00) | 20.1 (12.2) |
| 67 of 100, packing 16 | x86-64 | 0.337 (0.298) | 1.68 (1.44) | 28.8 (25.0) |
|  | AArch64 | 0.351 (0.244) | 1.71 (1.13) | 35.1 (22.3) |

## Leakage

[The leakage tools](../../../kit/README.md#leakage-tools) run nine recorded process lifetimes ([ct/scen.py](ct/scen.py)) covering key generation, a batch at 3 of 5 with its phases, and a resharing. Together these come to 192 calls, along with 716 side calls on damaged replies.

| Build | Taint | Blocks that ran | Traces with factors and shifts | Residue in memory | Registers that differ after a call |
|-|-|-|-|-|-|
| binary, x86-64 | clean | 3,856 of 4,246 | same | none | 0 of 192 |
| C, gcc -O2 with the flags of [the Makefile](../caller/Makefile) | clean | 4,183 of 4,474 | same | none | 188 of 192 |
| Rust, level 2 with the flags of [D10](../../RULES.md#d10-code) | clean | 5,832 of 7,800 | not run | none | 175 of 192 |
| C, clang -O2 | clean | 4,675 of 5,504 | not run | not run | not run |
| binary, AArch64 | no such tool | | same, also on 908 calls with side calls | none | 0 |

Taint is also clean on phases that end without a challenge, which are forced by running a copy with a lowered filter (`LOWER` in [sizes.sh](sizes.sh)). In the printed code, registers are left to the caller.

Before returning, each entry of the printed code wipes a fixed depth of stack. In a copy with the wipe removed, [ct/depth.sh](ct/depth.sh) measures how deep each entry reaches on x86-64. Under gcc 13 -O2, clang 18 -O2 and -O3 -march=x86-64-v3, and rustc at level 2, every one of a party's twelve entries stays within the wipe, and `step` reaches no more than 1,019,208 of 1,024,305 bytes. The exception is gcc -O3 -march=x86-64-v3, under which `step` reaches 1,026,464 bytes, past the wipe.

## Planted faults

| Control | Planted | Seen |
|-|-|-|
| [planted_c.py](planted_c.py), [hunt.py](hunt.py): holes in the printed C, against honest traces and changed or forged calls | 111 | 105 |
| [plant.py](plant.py): mutants that drop or force one test or guard | 746 | 660 on x86-64, 661 on AArch64 |
| [edge/slips.sh](edge/slips.sh): slips at borders, against units.py | 8 | 8 |
| [ct/plants.sh](ct/plants.sh), [ct/arm.sh](ct/arm.sh): leaks in the printed C on x86-64 and in the binary for AArch64 | 27, 5 | 27, 5 |
| [planted.sh](../honest/tests/planted.sh): changes of the port of the coordinator | 4 | 4 |
| [unwiped.sh](../binary/tests/unwiped.sh): a binary that does not wipe the workspace of `step` | 1 | 1 |
| [callerholes.py](callerholes.py): tests removed from the calling program | 27 | 27 |

A hole is counted as seen if a reply or a reveal differs. Two of the unseen holes cannot change a reply, because no nonce has two unused items (fresh-same-nonce, return-used). Two others depend on an event that did not occur in any run, namely a repeated challenge or too few pairs of bits (pick-no-distinct, pairs-too-few). One more requires an input that no test supplied (nu-beyond). Another merely omits an erasure, which is visible in the store but in no reply (load-keeps-x). Because the search jobs pool their findings and run under a time limit, the mutant count varies by a handful between runs. No mutant touches the line that refuses malformed and blank keys. The result files count the surviving mutants by procedure, without separating equivalent mutants from untested ones.

A blind sample from [mutants.toml](../../../../mutants.toml) holds 638 small changes of the printed C and Rust and of the C in [caller](../caller). Of these, 24 do not build or give the same program, 550 fail a test, one makes a test hang, and 63 pass all tests. [The list of the missed changes](../../../../mutants-survivors.txt) gives a reason for each.

## Limits

The tests demonstrate agreement and refusal for the inputs they ran. Full runs extend to 67 of 100, traces of the second program to 17 of 25, and the leakage tools to committees of five. As a result, blocks that only larger committees reach go untraced. Timing on processors is measured [elsewhere](../../../../bench/ct/README.md#the-proved-binaries). Rates below roughly $`10^{-3}`$, a coordinator running over a network and hardware faults are outside what the tests cover. The leakage scenarios never invoke Assemble, which operates on public values, and none of the leakage tools reads the calling program or the coordinator. The coordinator's port is compared only on honest sessions.
