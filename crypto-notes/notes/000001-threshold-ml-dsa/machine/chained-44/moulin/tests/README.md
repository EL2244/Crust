# Tests of chained Moulin at ML-DSA-44

The code in this folder goes through [the tests of chained-65](../../../chained-65/moulin/tests/README.md). That page covers the script [all.sh](all.sh) and its requirements, the builds and the groups, and this folder inherits the limits noted there. Tests that span programs use a build of chained-65, which the script makes; the sizes are set in [sizes.sh](sizes.sh).

    JOBS=16 bash all.sh OUT quick|full [GROUP ...]

No test fails on Xeon and EPYC servers ([results-x64.txt](results-x64.txt), 167 rows) or on an Arm virtual machine that reports part 0xd41 ([results-a64.txt](results-a64.txt), 149 rows), with the matching binary on each. Of 132 holes planted in the printed C, 11 survive the tests. [The second program](../../../chained-65/moulin/SPEC.md#11-the-second-program-in-python), in [ref](../ref), shares its numbers with the program under test, and that rules it out as an independent reading of them.

## Agreement of the builds

| Test | Size | Result |
|-|-|-|
| [selftest.py](../ref/selftest.py): 3 of 5, 3 of 7, 5 of 9, 3 of 15, 17 of 25; faults, false descriptions, shifted values, the empty message | 12 parts | all pass |
| [replay.py](replay.py): its traces on C, binary, Rust and clang -O3; all but those of 17 of 25 under sanitizers | 32 traces, 11,851 calls on each; 6,496 | all replies equal, no report |
| [edge/run.c](edge/run.c): changed replies on gcc, clang, Rust and the binary | 7,818 calls; 2,009 under sanitizers | replies, reveals and stores equal |
| [edge/pycheck.py](edge/pycheck.py), [diffmut.py](diffmut.py): changed calls against the second program | 1,941 on C; 1,192 on C and on the binary | none differs |
| [edge/run.c](edge/run.c) on one ready store, 3 to 128 signers, $`f \le 62`$; [edge/hostile.sh](edge/hostile.sh); edge/run.c on one [recorded](record.py) party of 17 of 25 | 2,292, 4,832 and 160 calls | equal, no fault |
| [edge/empty.py](edge/empty.py): requests with the message empty, ff and 00, on C and on the binary | 36 requests | ff changes nothing, the others are taken |
| [edge/units.py](edge/units.py); [kem.py](../../../kit/kem.py) | 10,745 calls on 127 procedures; 5,000 and 70 results | none differs |
| [play.c](../../../kit/calls/play.c): recorded and changed calls on gcc, clang, Rust and sanitized C against the binaries, also with a commit that fails | about 15,200 of parties, 14,700 of their calling program | reveals, replies and stores equal |
| [answers.py](../../../kit/calls/answers.py): procedures in sanitized C against Rust | 13,847 calls on 338 procedures | none differs |
| [coordmath.py](../../../kit/coordmath.py): arithmetic, hashes and encodings of the coordinator against Python integers | 4,191 comparisons | none differs |
| [lengths.py](../../../kit/lengths.py): messages of wrong lengths in each round, on the sanitized coordinator | 1,274 cases | refused; only the sender is named |
| [left.sh](../../../kit/caller/left.sh): secrets in memory whenever the calling program calls out | the demo and callertest.py | only those in [left.txt](left.txt) |
| [parts.sh](../../../kit/caller/parts.sh): single functions of the two programs, with failing system calls, jumps of the clock and odd answers | 21 cases | as expected |
| [mixed.py](mixed.py): parties in Python with the coordinator in C | 3 of 5, 3 of 7 | 43 signatures, all accepted |
| [tie.py](../honest/tests/tie.py): the coordinator in C against the port of its Lean definition | 4 sessions up to 17 of 25, 3,973 replies | all bytes equal |

## Parties and coordinator under attack

| Test | Size | Result |
|-|-|-|
| [plays.py](plays.py), [plays2.py](plays2.py) (against chained-65), [judge.py](judge.py), [stale.py](stale.py) | 41, 16, 52 at each of two packings, 15 | as expected |
| [blank.py](blank.py) | 24 cases | as expected |
| [erased.py](erased.py) | 171,515 positions | all right |
| [keys.py](keys.py) | 400 key generations | 399 pass and 1 stops, as a direct computation says |
| [callertest.py](callertest.py), [faults.py](faults.py), [cuts.py](cuts.py), [many.py](many.py), [marks.py](marks.py) | 81 (82 on C), 54, 36, 36 and 54 cases | as expected |
| [spy.sh](../binary/tests/spy.sh) | about 450 calls | no finding; frames of callbacks reach 592 bytes below the stack pointer of the call on x86-64 and 952 on AArch64 |
| [checks.py](../../../kit/caller/checks.py); with secret inputs marked; spy.sh on the binary of these tests | 20,000 cases; 2,000; about 1,600 calls | none differs; no finding |

## Rates

These are honest runs of the binary, with 32 nonces to a batch, and [bits.py](bits.py) extracts the bits from the shares, which [bitsum.py](bitsum.py) sums into the rows of [results-x64.txt](results-x64.txt). Conditioned on the opened shifts, the law of the noise has 0.755 of the places accept ([bitsum.py](bitsum.py)).

| Committee | Batches, keys | Places that accept | Full lists with none | Refused by Assemble | Signatures for each batch |
|-|-|-|-|-|-|
| 3 of 5, packing 2 | 12, 4 | 0.758 ± 0.015 | 3 of 266 | 8 of 271 | 21.9 |
| 3 of 7, packing 3 | 21, 7 | 0.759 ± 0.011 | 11 of 476 | 12 of 473 | 22.0 |
| 17 of 25, packing 5 | 18, 6 | 0.765 ± 0.012 | 6 of 408 | 28 of 407 | 21.1 |

In the simulation that [hints.py](../ref/hints.py) runs, the number of responses out of 2,400 with more than 80 hints is 87, 150 and 160 at $`f = 1, 8, 33`$, and [margins.py](../ref/margins.py) computes this share for other margins and numbers of offsets. Bouncy Castle ([Verify.java](../ref/Verify.java)) accepts all 1,103 signatures from the runs in the table.

## Times

A time outside brackets measures the binary, and a time in brackets measures the printed C under gcc 13 -O2. The measurements are for party 0 on one core, taken from [the replays of the benchmarks](../../../../benchmarks/designs/moulin-quorum-replays.txt) and from [times-a64.txt](times-a64.txt). [times-x64.txt](times-x64.txt) captures the output of the group times on x86-64.

| Committee | Processor | Key generation, s | Batch, s | Online phase, ms |
|-|-|-|-|-|
| 3 of 5, packing 2 | x86-64 | 0.048 (0.036) | 2.05 (1.44) | 9.7 (7.1) |
|  | AArch64 | 0.046 (0.029) | 1.87 (1.28) | 14.2 (8.3) |
| 17 of 25, packing 5 | x86-64 | 0.101 (0.085) | 1.20 (0.91) | 11.3 (8.6) |
|  | AArch64 | 0.101 (0.065) | 1.14 (0.76) | 15.7 (9.4) |
| 67 of 100, packing 16 | x86-64 | 0.291 (0.256) | 1.32 (1.12) | 26.3 (22.7) |
|  | AArch64 | 0.301 (0.211) | 1.33 (0.88) | 31.7 (19.7) |

## Leakage

The scenarios ([ct/scen.py](ct/scen.py)) span nine lives of processes, with 192 calls and 716 side calls. [ct/run.sh](ct/run.sh) runs [the leakage tools](../../../kit/README.md#leakage-tools) on x86-64 and [ct/arm.sh](ct/arm.sh) on AArch64, and the result files hold the figures.

| Build | Taint | Blocks that ran | Traces with factors and shifts | Residue in memory | Registers that differ after a call |
|-|-|-|-|-|-|
| binary, x86-64 | clean | 3,856 of 4,249 | same | none | 0 of 192 |
| C, gcc -O2 with the flags of [the Makefile](../caller/Makefile) | clean | 4,178 of 4,466 | same | none | 188 of 192 |
| Rust, level 2 with the flags of [D10](../../../chained-65/RULES.md#d10-code) | clean | 5,781 of 7,726 | not run | none | 175 of 192 |
| C, clang -O2 | clean | 4,618 of 5,424 | not run | not run | not run |
| binary, AArch64 | no such tool | | same, also on 908 calls with side calls | none | 0 |

[ct/cmov.sh](ct/cmov.sh) has cargo build a sample, in which it finds no jump on a sign with the flags of D10 and one jump once the pass of LLVM is switched back on. In [ct/depth.sh](ct/depth.sh) all twelve entries of a party keep within the wipe of the stack under gcc 13 -O2, clang 18 -O2 and -O3 -march=x86-64-v3, and rustc at level 2, with `step` peaking at 1,019,080 of 1,024,305 bytes. Under gcc -O3 -march=x86-64-v3, by contrast, `step` reaches 1,029,248 bytes and overruns the wipe.

## Planted faults

| Control | Planted | Seen |
|-|-|-|
| holes in the printed C ([planted_c.py](planted_c.py)) | 132 | 121 |
| mutants of tests and guards ([plant.py](plant.py)) | 746 | 658 on x86-64, 659 on AArch64 |
| [slips at borders](edge/slips.sh); leaks on [x86-64](ct/plants.sh) and [AArch64](ct/arm.sh); [changes of the port](../honest/tests/planted.sh); [a binary without one wipe](../binary/tests/unwiped.sh) | 8; 27, 5; 4; 1 | all |
| tests removed from the calling program ([callerholes.py](callerholes.py)) | 27 | 27 |

Two of the unseen holes have no way to change a reply (fresh-same-nonce, return-used), three depend on an event that no run encountered (pick-no-distinct, pairs-too-few, filter-short), and two on an input that no test supplied (nu-beyond, triples-top-3). Four modify the store, yet in no run did the modification propagate to a reply (ready-more-phases, return-released, free-position-0, load-keeps-x). The result files count the surviving mutants by procedure.

A blind sample from [mutants.toml](../../../../mutants.toml) holds 155 small changes of the printed C and Rust and of the C in [caller](../caller). Of these, 7 do not build or give the same program, 127 fail a test, and 21 pass all tests. [The list of the missed changes](../../../../mutants-survivors.txt) gives a reason for each.
