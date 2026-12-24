# Checks of the C and Rust code

Every build of the C code in our [C and Rust implementations](README.md) should pass `make check`, with gcc and with clang. For the Rust implementation's crate, the equivalent is `make check-rust`. Since constant time and clearing in compiled code are properties of a given build, repeat the checks [on secrets](#secrets) for each compiler, target and set of flags. Tests of our [Go implementation](../../go/README.md) are covered [on a separate page](../../go/README.md#tests).

All targets run in this directory. See [REQUIREMENTS.md](../../REQUIREMENTS.md) for the tools and [testdata/README.md](testdata/README.md) for where the vectors come from. `make check-all` runs `make check` and every target below that is not under [long runs and further tools](#long-runs-and-further-tools) or [timings](#timings), and it runs check-rust-cpus only on x86-64.

[commands.txt](../../bench/results/commands.txt) records runs of most targets on x86-64 and AArch64, with gcc as the compiler for `make check`. Of the targets below, it records no run of check-methods, check-mutants (recorded [separately](../../bench/mutants/README.md)), fuzz, check-rust-long, check-miri-long or check-cosim. There is also no run of check-combs on x86-64, and none of check-sanitize, check-arm, check-plain, Miri or Kani on AArch64.

## Skipped backends

Outside qemu, a host is limited to the *backends* (`field` in the code; each is the arithmetic code for one kind of multiplier) that its processor supports. Covering x86-64 in full calls for a core with AVX-512 IFMA, an extension qemu does not emulate. When the host cannot run a backend of the target architecture, the C tests and check-rust-steps report that backend as skipped, whereas the tests inside the Rust implementation's crate pass over it silently.

The code that runs is chosen according to a [CPU feature word](C.md#choosing-the-backend), the bits that describe a processor, and the tests are not confined to the host's own word. [choices.h](tests/choices.h) lists words that select each backend, each [setting by core](MACHINE.md#settings-by-core) and each set of [routines](MACHINE.md#routines) (assembly for a whole scalar multiplication, chosen to match the core), and the C tests run every one of these words whose instructions the host supports. One routine, in SVE2, runs only on Neoverse V2 and not under qemu, and elsewhere only the generator's emulator runs it.

Setting `FASTP_REQUIRE=ifma,avx2,mulx`, or setting the variable on AArch64 to `neon,words,sve,dit,sb` (three backends, the [mode DIT](MACHINE.md#processor-modes), which is Arm's data-independent timing, and the barrier `sb`), makes it an error to skip anything that the variable names. In C, `ifma` includes the backend [ifma128](README.md#backends), and one more name, `lanes`, stands for the routine in SVE2. The variable applies to the Rust implementation in check-rust, check-rust-cover and check-rust-steps, and of the three, only check-rust-steps accepts `lanes`. check-arm, check-bti, check-plain and check-cpus set it to the backends of the emulated core.

## C

`make check` covers:

- the instructions of the [bytecode interpreter](MACHINE.md) that runs the curve arithmetic, one at a time on each backend that has them, against reference arithmetic, and the bytecode programs, lists of those instructions without data-dependent branches;
- the routines against the portable code, on scalars, points and scales at the edges and with whatever the registers and stack held before, how much stack they use, and on x86-64 Linux the steps of the divisions that follow them with IFMA ([DIVIDE and PAIR](MACHINE.md#routines)), carries that no scalar causes and the registers that the routines clear;
- [the further calls](C.md#further-calls), on points whose logarithms are known to the test, and with false signatures, out-of-range numbers and inputs that force the [complete path](../../writeup/08-verification.md#fast-path-and-complete-path);
- 10,430 vectors, a comparison with libcrypto (its headers must be installed) and the example programs in examples/;
- rarely taken paths; range, zero and equality tests on values that sit one bit from their thresholds;
- feature detection (on x86-64 also in builds for macOS and OpenBSD) and, on x86-64, the pacing of the ifma backend, which spreads its vector code out to stay below the threshold at which the clock frequency drops (Linux);
- data that calls leave behind and the stack that they take, for batch verification as for other calls, under Linux on x86-64 and AArch64 and under macOS on AArch64, and with glibc also when the loader binds each call into the C library as though it were the first;
- on Linux: how secrets flow through signing, which memory the calls access (guard pages, also at the end of a short stack), the processor mode at the moment each secret is first read and at the moment the result is first written, unwinding, and the files and symbols of libfastp.a;
- on x86-64 Linux: that only the [entry point for public numbers](MACHINE.md#verification-in-floating-point) reaches floating-point arithmetic, and that the assembly never jumps to a computed address (`check-reach`).

| target | what it shows |
|---|---|
| `check-combs` | the tests of instructions, programs, further calls and memory, the vectors and the comparison with libcrypto under each of the five [other layouts](C.md#other-methods-and-layouts) of the comb. The tests [on secrets](#secrets) check-steps, check-trace and check-taint do not run under these layouts |
| `check-layouts` | the untrusted [Python version](../../writeup/06-exceptions.md#layout-files) of the layout checker finds no exceptional scalar in the layouts of [layouts.c](c/layouts.c), which are all the layouts except the one that [starts from 2P](../../writeup/06-exceptions.md#starting-from-2p), and rejects three controls. Needs proofs/tools-schedule |
| `check-methods` | under each of the ten [other methods](C.md#other-methods-and-layouts) for ECDH: the vectors, the comparison with libcrypto, the tests of memory, check-steps on ECDH, check-trace (signing), check-taint, and the tests of the Rust implementation's crate with the same programs and tables as in C. Under ten pairs of a method and a layout: the vectors and the tests of programs |
| `check-coverage` | every condition in c/ decides its branch both ways (MC/DC) and every branch in asm/ goes both ways. The exceptions are the places listed in [uncovered.txt](tests/uncovered.txt), each with its reason, and, for AArch64, those listed in [uncovered_a64.txt](tests/uncovered_a64.txt), which are mostly C that only x86-64 reaches. Needs clang 18 and a run on each target, on a core with IFMA and on Neoverse V2; conditions without a branch are not seen |
| `check-sanitize` | the address and undefined-behaviour sanitizers on the tests of instructions, programs, routines and further calls, the examples, the comparison with libcrypto and a part of the vectors |
| `check-options` | vectors, guard pages, data left behind and, except with `-march=native`, secrets in signing, under other compiler options |
| `check-trapv` | the Makefile drops `-ftrapv` from the caller's flags, since gcc would turn signed arithmetic into calls that branch. The vectors and check-taint (the valgrind test under [Secrets](#secrets)) pass when the option is given |
| `check-stacks` | the Makefile drops `-fsplit-stack`, since clearing needs one whole stack. The tests of guard pages and of data left behind pass when the option is given. The C refuses to compile under SafeStack |
| `check-switches` | builds that omit parts pass the RFC vectors of [testdata/rfc.txt](testdata/rfc.txt) (RFC 5903, 6979 and 9180: key generation, signing, ECDH; no verification), and the parts are gone |

## Rust

`make check-rust` exercises arithmetic, thresholds, vectors, the further calls, the other methods and layouts, data that calls leave behind and memory they write, the stack of a batch, the steps of INVERT (the bytecode instruction for modular inversion), DIT, feature detection on processors simulated through ptrace, and digests of up to 4 GiB. Stepped one instruction at a time, INVERT executes identical machine instructions for two secrets, one of which is zero, and it stops early when its input is a public zero. The target also compares results with libcrypto, compares the bytecode programs and precomputed tables with their C counterparts, and compares the list of routines with [routines.h](c/routines.h).

Three more builds repeat part of these tests. A build without the feature `asm` runs everything again except the long digests and the comparisons with libcrypto and with the C. A build for the host's processor leaves out the same and also rust/tests/public.rs, the tests of the further calls. A build with debug assertions repeats most of these tests as well, leaving out rust/tests/public.rs, the steps of INVERT and the scan of registers and stack for data that calls leave behind.

| target | what it shows |
|---|---|
| `check-rust-combs` | under each other layout of the comb, the tests except those for the long digests, and the same programs and tables as in C |
| `check-rust-cover` | every region of the Rust implementation's crate runs and every condition is both true and false, apart from those in tools/cover-rust.txt. Needs llvm-tools and a core with IFMA or SVE2; conditions without a branch are not seen |
| `check-rust-cpus` | feature detection on the x86-64 cores of check-cpus, under qemu |
| `check-rust-apple` | feature detection on Apple's systems, with the system's answers simulated, on any host |

## Secrets

| target | what it shows |
|---|---|
| `check-steps` | secrets followed through each instruction of the build, in all calls on secrets, including the further ones, on every backend and set of routines that the host can run ([below](#rules-of-check-steps)). 24 to 37 minutes while other checks run; `CALLS=1` follows only signing, and `JOBS` caps the number of processes |
| `check-rust-steps` | the same on the Rust implementation. The rules on loads below are checked only in its assembly, whereas in C the rule on loaded words that reach an address or branch is also checked in the compiled code around the assembly |
| `check-trace` | signing, single-stepped, executes the same sequence of instructions for different secrets; memory addresses are not compared (in C, on each backend and set of routines that the host can run; it takes minutes) |
| `check-taint` | valgrind with secrets marked, on the portable C, on neon and words on AArch64, and on mulx and avx2 on x86-64, both with and without the routines of Apple's M4, Cascade Lake and Zen 2 ([below](#valgrind-for-check-taint)) |
| `check-rust-taint` | the same valgrind on the portable code of the Rust implementation and, on AArch64, the neon backend; the test issues Valgrind's client requests using the instruction sequence and codes from its headers |

### Valgrind for check-taint

Valgrind's tool Memcheck tracks uninitialised values, so secrets marked as uninitialised are followed into branches and addresses. Its handling of flags and branches is made for finding memory errors in compiled code, and it can lose a secret in three cases:

- on AArch64, the flags that `adcs` and `sbcs` set count as independent of the carry that these instructions read;
- on x86-64, the flags that instructions such as `inc`, `dec` and rotations leave unchanged count afterwards as independent of their earlier value, a choice that Valgrind's source explains;
- the translator may join two branches to the same place into one, and a public condition can then hide a secret one. The option `--vex-guest-chase=no` prevents this.

[tools/valgrind.sh](tools/valgrind.sh) builds Valgrind from source with a few changed lines that close all three ([commands](../../REQUIREMENTS.md#valgrind)). Both targets include controls, branches on a secret that have to be reported: a plain one, one through flags passed on in this way (in C also without a jump in between) and a joined one. Valgrind 3.22 as released reports only the plain one of the C controls, on both architectures ([run](../../bench/ct/results/valgrinds.txt)), so the target fails under it.

Valgrind may still overlook the address of a prefetch, or of a load whose value is not used, but check-steps reports both.

### Rules of check-steps

The test single-steps each call, marking everything derived from a secret and treating the status, the success or error code of the call, as public when the interpreter returns. It fails unless:

- no secret flows into a branch, an address, a prefetch, the mask of a memory access, a conditional move from memory, the count of a shift that Intel does not list or an instruction absent from a list ([step_x86.h](tests/step_x86.h), [step_a64.h](tests/step_a64.h)), and the test knows the operands of every instruction that runs;
- with the x86-64 assembly, a value loaded into a general-purpose register while any of the last 64 stores wrote a secret reaches an address or branch only after a fence or 64 secret-free stores (returns are exempt);
- the AArch64 assembly complies with the rules for loads and stores in [step_test.c](tests/step_test.c) and step_a64.h;
- no call or jump takes its target from a register or from memory while the register of the first argument points to a key or nonce;
- the AArch64 assembly finds x18 clear when it is entered, although the test fills it beforehand;
- DIT, [MXCSR](../../writeup/13-constant-time.md#mxcsr-dependent-timing) (the control word of x86-64 vector arithmetic) and the matching barriers are in place;
- no key, nonce or digest remains afterwards.

A second run with other secrets tests the tracking: general registers without a mark must hold the same values in both runs.

One call is treated differently: `fastp_prepare_peer`, which uses a seed to build the stored tables of an ECDH peer's point at a [random scale](../../writeup/04-variable-base.md#random-scale). For this call the test does not trace marks into addresses and branches, but compares the addresses and branches with those of runs on two other seeds. It also skips, for this call, the portable code with DIT and the ifma backend's [settings for Intel's cores](MACHINE.md#settings-by-core), which here only add fences, and ifma128 along with them.

## Assembly and generator

| target | what it shows |
|---|---|
| `check-gen` | the tests of [gen/](gen/README.md) pass; asm/, c/chains.h and rust/src/chains.rs match its output; the AArch64 text never names x18; no return that [shift.py](tools/shift.py) covers in the x86-64 text shares the low ten bits of its address, by which the prefetcher of Granite and Emerald Rapids tells loads apart, with a load of numbers; the x86-64 text without comments has the checksum in the Makefile, which is to change only after [the measurements on Granite and Emerald Rapids](MACHINE.md#granite-and-emerald-rapids) are repeated |
| `check-bytes` | the same assembly bytes appear in programs built by gcc, clang and rustc (ELF; needs toolchains for x86-64 and AArch64), on x86-64 with the checksum in the Makefile. Rust is linked with `--no-relax`; otherwise LLD rewrites six address computations on AArch64 |
| `check-plain` | the tests of instructions, programs and routines on assembly written with `PLAIN=1`, which drops most scheduling and [stored orders](gen/README.md#orders). The AArch64 tests run under qemu, and the x86-64 tests run on the host, which needs IFMA |
| `check-bti`, `check-rust-bti` | under qemu with branch targets enforced. For C they run the RFC vectors (key generation, signing, ECDH), and for Rust they run all calls except the further ones (via -Zbranch-protection). They cover each AArch64 backend and the portable one, in C with the routines except the one in SVE2, and in Rust without routines; each has a control that must crash |

[tools/same.sh](tools/same.sh) compares the bytes in another program. Other options can alter those bytes, and no target tests this.

## Other processors and systems

| target | what it shows |
|---|---|
| `check-arm` | check-bti; then the tests of `make check` that run under qemu-aarch64, as Neoverse V1 and as N2; then check-switches, as N2. It covers the interpreter's SVE2 instruction handlers with vectors of 256 and 512 bits, and the data left behind by the assembly also with vectors of 2,048 bits |
| `check-cpus` | under qemu: `fastp_cpu`, which returns the CPU feature word, on other cores (0 on x86-64 in a build without assembly); the RFC vectors on a core without DIT and `sb` and on one without AVX-512. The assembler confirms that no instruction outside the assembly text for IFMA goes beyond AVX2, BMI1, BMI2, ADX, FMA and `endbr64` |
| `check-macho` | C and assembly compile for macOS on both targets, and the assembly loses none of its text when linked as rustc links it |
| `check-targets` | the RFC vectors on MIPS64, POWER, RISC-V and s390x under qemu, and one instruction that clears a register in what gcc emits for each. Other checks only compile, without running: the C detects nothing under NetBSD, objects without assembly carry the marks for IBT and BTI, and clang's `-faltivec-src-compat=xl` is refused |
| `check-rust-targets` | compiled only: the Rust implementation clears x18 for Linux, the BSDs and bare metal, but not for Android, OpenHarmony or with the crate's feature `fixed-x18`; it detects nothing under NetBSD or SGX, or on AArch64 under the BSDs or on bare metal; it does not ask for IFMA under macOS, and detection differs between OpenBSD and FreeBSD |

## Long runs and further tools

| target | what it shows |
|---|---|
| `fuzz`, `check-rust-long` | longer searches against libcrypto, for C by libFuzzer |
| `check-mutants SET=cpu` | in the loaded code, drops or alters each instruction that the routines and divisions selected by the CPU feature word `cpu` (in decimal) run in their first case, and each of their constants. It lists the changes that go unnoticed by 300 cases for each routine and four whole calls. The list is meant to be read, and the target does not fail on it. [Stored lists](../../bench/mutants/README.md) hold 3.0% of the changes on x86-64 and 5.3% on AArch64. Rare carries can stay unnoticed on the processor and rest on the tests of gen/ and the proofs. Ten of the 15 [planted faults](../../bench/differential/README.md#planted-faults) that only those tests see are in the routine for [k]G on P-384 for AArch64. It runs on Linux and takes minutes; set `OPEN=1` for the routines in floating point |
| `check-miri`, `check-miri-long` | the portable code of the Rust implementation under Miri, in parts (eleven minutes) or all calls except the further ones, under the default method (about an hour) |
| `check-kani` | twelve properties of small portable functions, for all inputs within the bounds in rust/src/kani.rs |
| `check-cosim` | the translation of the Rust implementation's crate into Lean by Charon and Aeneas matches its source, and on the cases of rust/src/cases.rs and proofs/tools-aeneas/more.rs it computes what rustc's code computes, down to the panics. The cases are whole calls of key generation, ECDH, signing, verification and the further calls on the portable interpreter, the first four also under each other method and layout; the programs stored in the curve (not those that write combs) for all backends, methods and layouts, and those of the further calls (not on ifma128); and the choices among the backends of the host's architecture. Needs x86-64 Linux with AVX-512; [the cases for AArch64](../../proofs/tools-aeneas/README.md#running) are written on a core with DIT and SB |

[A differential run](../../bench/differential/README.md) gave C (gcc and clang) and Rust (a nightly rustc) 103 million inputs for all 18 calls that compute, on thirteen server cores, the M2 and the M4, with most inputs close to the edges of ranges, limbs, combs, windows and the fallbacks of verification. All 659 million results agree with AWS-LC 5.12; they range over the backends and sets of routines that each core can run and, on the servers, over the methods and layouts. Shorter runs of the same program saw 877 of 959 faults planted in builds for the two architectures. Another 40 fail tests of `make check` and 15 fail tests of gen/, and according to our reading of the code the other 27 leave results unchanged.

## Timings

`build/bench` (built by `make build/bench`) and `cargo run --release --example bench` time back-to-back calls. `build/bench` signs with a given nonce, and `build/bench 24` (the mask that keeps only DIT and SB) times the portable code. `build/methods` times ECDH under each method, and `build/bench_public` times the further calls. For the statistical timing tests, see [bench/ct](../../bench/ct/README.md#the-c-and-rust-implementations).
