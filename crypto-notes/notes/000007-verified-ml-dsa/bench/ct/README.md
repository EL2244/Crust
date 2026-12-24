# Tests for leaks

We check the binaries, the compiled C and the shell for leaks with a statistical timing test and with taint tracking of the secrets.

On fourteen processors no operation of the binaries showed a running time that depends on its secrets, apart from half a cycle in three procedures on Zen 5, which is not seen in core cycles. The timing test inserts known delays to measure its *detection limit*, the size of difference that it would see. For a shift common to a class of secrets, the median limit is 0.35 cycle in a short procedure, 3 cycles in a long one, 32 in a signing attempt and 89 in a full call; individual limits reach 5,000 on busy hosts. Four procedures of the compiled C show differences of around a cycle or less. Within the paths that it runs, taint tracking finds no branch, address or variable-time instruction depending on a secret in the binaries, the compiled C or the shell, nor any secret left in memory.

The tools and their method are those of [tools/ct](../../../../tools/ct/README.md). This folder holds the adapter, which describes our code to these tools, and the classes of inputs. The terms *entry*, *reveal*, *reply*, *shell*, *quiet* and *quick* are as in [code/README.md](../../code/README.md#entries).

## What is tested

*Reveals.* A signer may show its reveals, which steer its path. That is why the [adapter](adapter.c) overwrites each reveal with fixed values, so that all calls follow one path unless something else leaks. Each operation has a script that fixes the order and length of its reveals and the verdicts on attempts; a call that departs from it fails. For the shell, the calls of entries are redirected at link time to the same end and the coins drawn from the input.

*Procedures.* Procedures are also timed separately, as a difference of one cycle is lost in a call of half a million. Those timed are Keccak-f, the samplers, packing, the number-theoretic transforms, the constant-time SampleInBall and its parts, rounding, the norm checks, the hints, and accepted and rejected attempts. [parts.py](parts.py) calls them at their addresses in the unchanged bytes of a binary, and [same.py](same.py) confirms that binary and C give equal outputs. In C the procedures are compiled with their callers replaced, which means a compiler may inline them differently in the library.

| timed ([time.sh](time.sh)) | procedures | whole calls |
|---|---|---|
| binaries | 36 at ML-DSA-65, 14 at -44, 3 at -87 | key generation and quiet signing at all sets; at -65 quick signing with four attempts, and key generation and signing through the shell |
| C by gcc 13.3 and by clang 18.1, with the flags of `shell/Makefile` | 16 at ML-DSA-65 | key generation and quiet signing at -65, for gcc also through the shell |

*Classes.* [classes.py](classes.py) compares random secrets with zeros, extremes, sparse and repeated values, coefficients next to each bound of rounding and of the norm checks, short keys at their extremes, and seeds of SampleInBall with the most and fewest rejected bytes, repeats and negative signs.

*Mode.* Procedures and entries run in the mode that the shell sets (MXCSR 0x1FBF, or DIT on cores that have it).

## Timing

The servers are virtual machines or containers on shared hosts, with a constant-rate clock and speculative store bypass enabled ([processors.txt](results/processors.txt)). On Apple's cores, under macOS, the timings cover only operations of the binaries, namely 39 on M2 and, on M4, the 15 of them for which the runs give a limit.

The tables give the median and the largest detection limit, in cycles, among the operations that pass. For a single input among many the limits are larger by a factor of roughly 10 to 25; around one pass in thirteen has no limit for a delay that hits only some calls. [cells.csv](results/cells.csv) holds every limit, [table.md](results/table.md) arranges them by operation, and [controls.csv](results/controls.csv) holds the leaky and clean functions that go with the runs. For an operation timed more than once, the row shows the run that differs, or otherwise the pass with the lowest limit.

| binaries | passed | procedures under 15,000 cycles | longer procedures | one attempt | entries and shell |
|---|--:|--:|--:|--:|--:|
| Cascade Lake | 62 of 62 | 0.13, 1.7 | 3.5, 12 | 22, 28 | 69, 767 |
| Ice Lake | 62 of 62 | 0.22, 0.87 | 3.7, 18 | 40, 58 | 108, 474 |
| Sapphire Rapids | 62 of 62 | 0.37, 5.6 | 3.1, 14 | 115, 219 | 323, 1981 |
| Emerald Rapids | 62 of 62 | 0.091, 0.86 | 2.4, 9.8 | 71, 81 | 357, 1813 |
| Granite Rapids | 62 of 62 | 0.23, 1.2 | 2.9, 11 | 47, 70 | 245, 1007 |
| Zen 2 | 62 of 62 | 0.35, 0.87 | 0.65, 4.5 | 22, 34 | 40, 3037 |
| Zen 3 | 62 of 62 | 0.36, 0.85 | 2.5, 9.5 | 21, 50 | 180, 5072 |
| Zen 4 | 62 of 62 | 0.37, 0.54 | 1.4, 6.2 | 23, 28 | 59, 1499 |
| Zen 5 | 59 of 62 | 0.43, 0.74 | 1.6, 5.3 | 19, 24 | 115, 453 |
| Neoverse N1 | 62 of 62 | 0.32, 2.2 | 3.3, 13 | 49, 65 | 66, 365 |
| Neoverse V1 | 62 of 62 | 0.26, 0.75 | 2.5, 5.5 | 23, 30 | 29, 917 |
| Neoverse V2 | 62 of 62 | 0.2, 0.95 | 2.8, 13 | 92, 165 | 118, 623 |
| Apple M2 | 39 of 39 | 1.4, 1.9 | 4.2, 8.5 | 31, 35 | 39, 70 |
| Apple M4 | 15 of 15 | 2.5, 2.8 | 5.3, 7.7 |  |  |

| C by gcc and clang | passed | procedures under 15,000 cycles | longer procedures | one attempt | entries and shell |
|---|--:|--:|--:|--:|--:|
| Cascade Lake | 38 of 38 | 0.079, 0.37 | 1.7, 5.9 | 24, 30 | 21, 52 |
| Ice Lake | 38 of 38 | 0.23, 0.67 | 2.9, 16 | 45, 67 | 44, 56 |
| Sapphire Rapids | 38 of 38 | 0.2, 2.3 | 1.5, 42 | 64, 80 | 736, 1245 |
| Emerald Rapids | 38 of 38 | 0.12, 0.29 | 1.2, 4.3 | 57, 63 | 103, 461 |
| Granite Rapids | 37 of 38 | 0.11, 0.3 | 1.1, 5 | 45, 54 | 116, 787 |
| Zen 2 | 38 of 38 | 0.34, 0.47 | 1.8, 4.2 | 11, 12 | 25, 29 |
| Zen 3 | 37 of 38 | 0.34, 0.71 | 2.8, 8.8 | 30, 41 | 23, 29 |
| Zen 4 | 37 of 38 | 0.35, 0.45 | 0.91, 2.4 | 9.3, 13 | 25, 34 |
| Zen 5 | 36 of 38 | 0.4, 0.54 | 1.6, 4.4 | 19, 23 | 27, 48 |
| Neoverse N1 | 38 of 38 | 0.29, 0.64 | 2.4, 3.6 | 20, 22 | 20, 32 |
| Neoverse V1 | 38 of 38 | 0.23, 0.66 | 1.6, 2.3 | 15, 18 | 17, 22 |
| Neoverse V2 | 38 of 38 | 0.29, 1 | 2.3, 3 | 31, 43 | 20, 62 |

**Operations that did not pass.** [differences.csv](results/differences.csv) lists the figures that were flagged (beyond 4.5 standard errors) twice, or that a repetition left open.

- *Zen 5.* Three procedures of the binaries (`fplaces`, from SampleInBall, at 44 and 87, and `tops`, HighBits, at 44) and two of gcc's C (`fplaces` and `lows_joint`, the test on r₀) run between 0.2 and 1 cycle faster on inputs with many zeros or equal values, roughly 10⁻⁴ of a call. We read this as an effect of the clock frequency. Counted in core cycles, each passes one run, at limits of 0.04 to 0.7, which for `fplaces` at 44 and `lows_joint` lie close to the size of the difference. The clean control also differs on this core among random inputs, by 0.06 cycle in 5,000.
- *Zen 4.* clang's `mask` (ExpandMask) is 0.3 cycle faster in its fastest calls on the seed of all ones.
- *Granite Rapids.* gcc's `answer_joint` (z and its test) differs by 0.04 to 0.1 cycle on constant and sparse inputs in two of three runs, for an unknown reason. With speculative store bypass disabled it was flagged once, without being settled, and passed twice at wider limits ([repeats.csv](results/repeats.csv)).
- *Zen 3.* In clang's `secrets` (the unpacking and transform of s₁ and s₂) no class was flagged, but the inserted delays were not measured at their size, so no claim is made.

**Loaded words on Zen 3 and Zen 4.** The x86-64 binaries reload pointers and counters through a vector register ([why](../../lean/models/README.md#timing)). As a control, the build `plain` replaces each such reload with a plain load. It differs in 12 of 16 procedures on Zen 4 and in 6 on Zen 3, and random secrets then scatter by up to 37 and 18 cycles r.m.s., most in the expansion of the mask and the unpacking of s₁ and s₂. The binaries pass in all these procedures, at limits smaller than the effect except in three on Zen 3, where the effect is small (the commitment `commit_to`, `lows_joint`, `answer_joint`). The compiled C obeys no such rule; its random secrets do not scatter in these builds.

**Reloads on Ice Lake.** The 95 plain reloads of recently stored secrets are in Keccak-f, which passes on states of zeros, ones, repeated and small words at a limit of 0.7 cycle.

## Taint tracking

[taint.sh](taint.sh) runs seven calls of entries, two of them with a refused length, and six calls of the shell, in three builds for three sets, 117 operations in total. Three entries run once more with secrets in the workspace that they are given. The adapter answers the shell's system calls and jumps on each byte of a public result, so that a secret in such a result is reported.

| tool | code | result | planted leaks seen |
|---|---|---|---|
| steptaint | x86-64 | no report; no secret left on stack or heap, or in registers after a binary or the shell; no vector product of secrets outside the shell's MXCSR | 19 of 19 |
| valgrind | both, on the processor | no report | 14 of 14 |
| scan | both, on the processor | nothing left in memory, nor in registers after a binary or the shell | 4 of 4 |

The planted leaks are branches, an address, a division, a secret in a result, and a missing wipe or (on x86-64) mode, spread over key generation, the signers, a binary and the shell. The shell clears the secrets that compiled entries leave in registers ([accept.txt](accept.txt)). The outputs are [taint-x86-64.txt](results/taint-x86-64.txt) and [taint-aarch64.txt](results/taint-aarch64.txt).

## Limits

A pass holds for the named classes, builds and processors, with warm caches, and covers only the calling process. The limits of whole calls are too wide for the effects above, which appear inside the procedures. Code at entries and callbacks is timed only in whole calls. The contents of a reveal are taken as public here; the [tests against the reference](../../code/tests/README.md) check them. Taint tracking follows the scripts' paths and omits exhausted samplers and shell failures. On AArch64 only Valgrind, of these tools, follows the secrets, within [its limits](../../../../tools/ct/valgrind/README.md), and it is blind to the mode; the [tests of the shell](../../code/tests/README.md) inspect DIT at each reveal. No test here covers data-dependent prefetchers, power, faults, transient execution or a neighbouring thread.

## Running

    bash build.sh OUT && python3 same.py OUT        # a minute
    bash time.sh OUT RESULTS short                  # also long, sets, entries, gcc, clang, compiled; plain after BUILDS=plain bash build.sh OUT
    bash taint.sh OUT steptaint valgrind scan       # on AArch64: valgrind scan; a quarter of an hour on nine cores
    python3 summary.py                              # the tables above

Options after the group of operations (short, long, …) are passed to the run.py of tools/ct. `--label` names the processor, `--only` picks operations, `--ssbd` disables speculative store bypass, and `--options=-a` counts core cycles on Zen. cells.csv joins the files of that name in RESULTS. `TARGET=aarch64` builds for AArch64 on another machine. `CC`, `CLANG` and `HARDEN` choose other compilers and flags.
