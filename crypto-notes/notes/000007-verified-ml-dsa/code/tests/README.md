# Tests

These tests run the code that Lean generates, in both of its forms (the binary for each processor and the C), together with the shell, the unverified code that applications call. No stage found a fault in the binaries, the generated C or the shell. [Mutants](#mutants) measure what the tests notice, and [bench/ct](../../bench/ct/README.md) holds the tests for leaks through time, branches and addresses.

The terms come from [code/README.md](../README.md#entries). Binary and C each have six *entries*, the internal functions of FIPS 204. An entry works in a *workspace* that its caller provides, emits *reveals* (the values that it declassifies) and produces one *reply*; signing has a *quiet* form and a *quick* form that aborts an attempt early. A *verdict* is the result of a verification.

Tests and benchmarks draw their noise from SplitMix64, Marsaglia's xorshift or Knuth's MMIX generator and sum their outputs by FNV-1a, with the published constants.

## Running

    ./run.sh WORK            # the stages vectors, same, clean and shell; under a minute
    ./run.sh WORK full       # all stages, at most 75 minutes on 24 cores; or name them

The output also goes to WORK/results.txt. [results-x86-64.txt](results-x86-64.txt) and [results-aarch64.txt](results-aarch64.txt) contain the output of every stage except fuzz and guards on Intel Ice Lake and on Arm Neoverse N3 (shell: Cascade Lake and an Arm virtual machine that reports part 0xd41), with gcc 13.3 and clang 18.1, each on that processor's binary. The outputs of fuzz are in [fuzz/](fuzz/), and those of guards in [results-guards.txt](results-guards.txt).

The run without `full` needs gcc, binutils, make and Python 3; the table below gives the requirements of the other stages, and [REQUIREMENTS.md](../../REQUIREMENTS.md) the install lines.

    export OSSL="DIR/include:DIR .." BC_JAR=bcprov-jdk18on-1.87.jar NIST=SOURCES

`stock/build.sh` builds drivers for what it finds: OpenSSL from [openssl-library.org](https://openssl-library.org/source/) (each DIR an absolute path, after `./Configure && make`; else by pkg-config), Go from [go.dev](https://go.dev/dl/), and the jar of Bouncy Castle from Maven Central. SOURCES holds the files of NIST and Wycheproof as [note 000003](../../../000003-fast-mlkem-mldsa/vectors/README.md) describes; without it a full run leaves out the stage nist. The driver for Go is built inside the standard library, by an overlay, to reach the internal package `crypto/internal/fips140/mldsa`.

## Stages

Numbers are for ML-DSA-44 / -65 / -87 and hold on both processors unless stated.

| stage | needs | what is compared | result |
|-|-|-|-|
| vectors | | the ML-DSA cases kept in [note 000003](../../../000003-fast-mlkem-mldsa/vectors) (a selection from ACVP and Wycheproof, rare and edge cases) and `ct0.txt` (four signatures at the bound on ct₀, below), through binary, C and the shell on each; signatures in both forms | all right |
| nist | NIST | the complete ACVP and Wycheproof sets, in the same way | ACVP: 25 keys, 120 signatures, 45 verdicts (shell 15) in each set; Wycheproof: 152 / 176 / 158 signing cases, 175 / 205 / 236 verdicts (shell 176 / 206 / 237): all right |
| same | | all reveals and replies of the binary against the C, on honest keys, keys out of range, wrong lengths and changed signatures | 8,599 / 8,599 / 8,602 calls equal |
| clean | | what calls of binary and C leave in registers, workspace and stack (below) | 500 calls in each build: as specified |
| ref | numpy | calls of the same kinds, binary and C against the Python implementation in `../ref` | 1,550 calls equal |
| oracles | numpy | answers that SHAKE never gives: each loop bound and each test reached and just missed, binary and C against `../ref` | 743 / 569 / 569 calls equal |
| stock | cryptography | OpenSSL 3.5.9 and 3.6.4, Go 1.27, Bouncy Castle 1.87, Python's cryptography (OpenSSL 4.0.3) | for each library 56 keys and 1,680 verdicts equal; 560, 560, 336 and 224 signatures equal, 56 of cryptography's accepted |
| ct0 | numpy | `ct0.txt` made again, and its signatures against note 000003 and Bouncy Castle; the attempts in the vectors (with NIST, the complete sets) that only the test on ct₀ rejects | 4 of 4 equal; 13 attempts |
| many | OpenSSL | deterministic signatures on 1,000 keys, each form, binary and C | 20,000 equal; moving a bound on z, r₀ or the number of hints by one changes 18 to 117 of them |
| builds | clang with its sanitizers | the C at other levels and with sanitizers, against the binary | 518 calls equal in 13 builds (AArch64: 11) |
| shell | | the decisions of the shell, the processor mode, callbacks, leftover secrets and short stacks (below) | 34,824 checks in each set; 133 pairs of calls and 1,734 blocks hold no secret; 539 short stacks give a result or an error |
| api | cryptography | the C interface: results, refusals, outputs on failure | 960 checks on the binary and on the C |
| fuzz | clang with libFuzzer, llvm-cov, OpenSSL | inputs from libFuzzer for ten minutes, with coverage and sanitizers on the C and its shell: all reveals and replies of the C against the binary, and keys, signatures and verdicts against the shell on each and OpenSSL 3.5.9; then ten faults planted in the C for 44 and in the shell | 34,133 / 62,635 / 80,411 inputs (AArch64: 37,159 / 111,694 / 71,944) without a difference or a report, reaching all but 11 lines of each `mldsa.c`; each fault found within about 6,000 inputs |
| guards | clang | floating point and, on x86-64, conditional moves from memory in binary, C and shell; a program that calls all entries of the three sets, with landing pads and a shadow stack checked at each branch, and on AArch64 with BTI enforced and return addresses signed ([tools/ct](../../../../tools/ct/landing/README.md)) | no floating point; conditional moves from memory only where clang's build of the shell picks the entry by the flags of the call; no fault |

**Inapplicable cases.** Verifying on μ is not available, and the shell verifies nothing but the M′ of Algorithm 3. Wycheproof expects a secret key with s out of range to be refused, something FIPS 204 does not ask for and this code does not do (two cases in each set; the edge cases of note 000003 have two more). Ten Wycheproof cases in each set, nine for the shell, have inputs of a length that the interface cannot take: a seed, in the shell a key, and in the entries a context of more than 255 bytes.

**Clearing.** The stage clean calls binary and C with junk in workspace, stack and registers, and with read-only inputs next to unmapped pages. Each call is repeated on other secrets with the same reveals, and with reveals that make it give up. Afterwards the stage inspects preserved registers, workspace and stack, and for the binary also registers and flags at each callback and at the return. Everything runs twice, on different junk, and the C also without `__GNUC__`. barriers.c tests the value barriers and the wipe.

**The shell.** With entries, allocator, coins, stack pointer and processor features simulated, the stage shell checks arguments, results, limits, restored state and the order of steps. It links three sets into one program, which must hold the bytes of the binaries and export only the names `mldsaN_*`. At each reveal and in the allocator it inspects DIT or MXCSR and the signal mask; it also covers four refused system calls, calls made while another thread calls setuid, builds for four unsupported targets and short stacks. Both callbacks give back the registers that the model keeps, their arguments and the mode; on AArch64 `reply` changes x18 and the upper halves of v8 to v15, which the model leaves open. After calls on two keys, registers, stack and freed blocks are searched, and a shell that does not wipe registers and memory is caught. This search covers the shell as built by gcc; a build by clang has no such test.

**The test on ct₀.** This test can fail only at 44, and random signatures do not get that far. In 13 Wycheproof cases an attempt is rejected by this test and by no other, with ‖ct₀‖ from γ₂ to γ₂ + 2,272. `ct0.txt` fixes the bound exactly. Since t₀ enters neither the mask nor the challenge, `ct0.py` sets each polynomial of t₀ against the challenge of an attempt on one of four messages, so that the extreme coefficient of ct₀ is ±(γ₂ − 1) or ±γ₂ and all other tests pass. Each move of the bound by one changes one of the four signatures.

**Fuzzing.** Each input is either a raw call or an honest key or signature with a few changes. Since a changed signature almost never verifies, the target also sets t₁ = 0 and recomputes c̃; then only the tests on z and on the encoding of h decide the verdict. Inputs of the compared calls are read-only and end at an inaccessible page, which catches a binary that writes to them or reads past their end. The shell, on the C and on the binary, is included wherever its interface can express the call. OpenSSL sees roughly three of every four inputs, since it is skipped for secret keys that it refuses to import, for changed keys on which our reply is empty, and for the empty M′ at 87. The search for planted faults starts from honest calls without the vectors. Eleven searches cover the ten faults. In two of them, one of which repeats a fault, the only comparison for the C is with OpenSSL. The unreached lines read a longer stream for an entry of A, reply after a sampler has run out, or output part of a Keccak lane. The stage oracles reaches the first two. No call needs the last.

**Limits.** The scripts choose compilers and flags themselves (gcc with the flags of `shell/Makefile` for the wipes of the shell) and reuse any build already in WORK, which means that another build is tested only if they name it and WORK is new. The tests say nothing about power, faults or transient execution, or about a signal, cancellation or kill that arrives during a call.

## Mutants

The [shared tool](../../../../tools/mutate/README.md) makes small wrong changes to the shell, the generated C and the binaries. [mutants.toml](../../mutants.toml) names the tests that each change has to fail. For the shell these are the stages shell, api and vectors. For generated code, `hunt.py` runs 518 calls as in ref, the vectors, oracles and clean, then repeats calls and oracles with unread arguments filled, noise in the workspace and, for the binary, any address. The C runs under the sanitizers for addresses and undefined behaviour.

The shell and the C are changed at every place that the tool recognises (in tables, at eight entries); the C has 188 further faults written by hand, for instance a reveal too many or a test left out. The binaries are changed as `listing.s`: every branch condition, every constant that is loaded or compared and every instruction that clears a register, at 44 all of the test on ct₀, and from each procedure a sample of 30 (ML-DSA-65) or 8 other changes of opcodes, registers, offsets and entire instructions.

| code | mutants | no program, or the same | refused | survive |
|-|-|-|-|-|
| shell | 321 | 5 | 299 | 17 |
| C | 3,818 / 3,783 / 3,876 | 101 / 105 / 107 | 3,351 / 3,303 / 3,387 | 366 / 375 / 382 |
| binary for x86-64 | 2,466 / 3,930 / 2,343 | 4 / 9 / 7 | 1,882 / 3,061 / 1,766 | 580 / 860 / 570 |
| binary for AArch64 | 3,404 / 4,807 / 3,285 | 135 / 214 / 140 | 2,577 / 3,695 / 2,472 | 692 / 898 / 673 |

For the C, the same means equal under the test build, under the shipped flags and without `__GNUC__`. A call that does not terminate is counted as refused. The records are `results/mutants-*.txt` in the note's folder; `hunt.py` stores reference answers in ~/.cache/crypto-notes.

[mutants-survivors.txt](../../mutants-survivors.txt) gives a reason for each survivor, for example an argument that goes unread, an array that is zero already, a loop for a remainder that no length has, or the test on ct₀ at 65 and 87. The reasons are argued. A line with an ellipsis in the list names one procedure and matches no mutant that a test refuses.

One class of survivors holds changes that make a binary wrong. Changes that step beyond an array, a table or a loop, or that were not traced one by one, have no effect in any test and are left to the validator, which `refuse.py` runs on their bytes ([record](../../results/mutants-validator.txt)). The kernel refuses 749 of 870 such changes; the other 121 change the length of the code, so they do not fit the validator's table of parts and are not run.
