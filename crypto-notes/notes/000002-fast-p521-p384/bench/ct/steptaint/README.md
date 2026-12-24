# steptaint: taint tracking by single-stepping

steptaint traces secrets through x86-64 code, including the AVX-512 code that Valgrind cannot execute. It single-steps a call, tracking whether each byte of the registers and of memory, each flag and each bit of a mask register may depend on a secret input. Whenever a secret reaches a branch, an address or an instruction listed as variable-time, it issues a [report](#reports). We use it here to check our [C, Rust and Go implementations](../../../code/small/README.md) for [this note](../../../README.md) on P-384 and P-521.

Branches on secrets in the traced calls are limited to rejections and finished results. A rejection is a test whose failure ends the call (or, in Go's key generation, discards a draw): a key or nonce out of range, r or s zero, a zero denominator. A finished result is a signature or public key that has been computed and is then encoded or parsed. The Rust and Go runs let such branches through, which limits their result to secrets that take the same side of them as the run.

steptaint is a test, backed by [a soundness argument](#soundness-argument). Its decoder and rules are exercised by tests but not proved. It takes no measurements of time and has no model of speculation, caches, power or prefetchers.

The propagation rules are not specific to these curves and can serve other code, given a rule for each instruction that it executes. What is specific is that the adapters ([ops.h](ops.h)) describe inputs with the lengths of P-384 and P-521, and that the report on MXCSR expects the value that [this code sets](../../../writeup/13-constant-time.md#the-mxcsr-guard). The [shared version of the tool](../../../../../tools/ct/steptaint/README.md) in the repository takes inputs of any length; this version adds [a mode for Go](#the-mode-for-go).

## Result

No run reports more than branches on rejections and finished results and, in Go, the index of `bzhi` in the inversions ([small-x86.txt](results/small-x86.txt)). The inversions in the assembly shared by C and Rust also pass a secret index, but only [the mode for Go](#the-mode-for-go), which steps through a copy of a stopped Go process, looks at this index.

*C and Rust.* The script [small.sh](small.sh) steps nine calls on each curve: key generation, signing, ECDH, the making of stored peer tables, ECDH with those tables (on its own, and after making the tables), and the [further calls](../../../code/small/C.md#further-calls) on secrets, which multiply a point and make eight keys or eight signatures. It steps them in builds by gcc 13, clang 18 and rustc, under 21 values of `cpu` (the processor features as bits). These values cover the five backends (`field` in the code) that run on x86-64, the settings of ifma and avx2 for particular cores, and all nine sets of [routines](../../../code/small/MACHINE.md#routines). A run therefore covers 1,134 operations and 1.3 billion instructions; 504 of the operations are stepped a second time, with the stack and buffers at other addresses and another value of MXCSR on entry. C reports nothing, and Rust only its branch on the status in key generation and signing.

The [counts](#reports) that accompany these verdicts show the following.

- *Plain loads.* Calls that take no seed (the seed of the [random scale](../../../writeup/04-variable-base.md#random-scale) of a peer's tables) make no [plain load](../../../writeup/13-constant-time.md#avoiding-plain-loads) of a secret word when they use the assembly, but the portable code makes thousands of such loads.
- *Bytes left.* These calls leave no tainted byte on the stack or in registers, except for four bytes (the size of the status) in either or both in some builds and, in key generation and signing from Rust, up to twice the length of the public result in each; the runs count these bytes without identifying them. Calls that take a seed leave tables at the random scale, except for ECDH computed by a routine.
- *Inputs read twice.* No call reads a key, nonce or digest twice, but the Rust implementation reads the seed twice when it makes stored peer tables. The other nonzero counts of this kind come from the adapters, which copy the point of P-521 for Rust and write a byte of output before the tables are made.

*Other compilers.* [compilers.sh](compilers.sh) steps through eight of these calls (not ECDH after making the tables) in the portable C, compiled by gcc 9 to 14 and by clang 14 to 20 for Haswell, Skylake and Skylake with AVX-512. Nothing is reported for any of the 65 builds ([compilers.txt](results/compilers.txt)). Builds from every version of clang run masked moves at `-Os` for Haswell and scatters at `-Os` with AVX-512, and builds from clang 17 to 19 run gathers with AVX-512 at all three levels. In all these cases the masks and indices are public. No build from gcc runs any of them.

*Go.* The Go implementation is run in each of its three backends for x86-64, and ifma is run in each of its five settings. The settings for Zen make the [stores of zero](../../../go/README.md#constant-time) that Intel's cores skip. In the other two backends, signing is run both with and without these stores. Additional passes cover a build with `GOAMD64=v3`, a build with the tag `purego`, allocation and the growth of the stack inside the traced call, and a different MXCSR on entry. [The page of the timing tests](../README.md#taint-tracking) lists the branches on secrets that these runs let through.

## Reports

| report | a secret reaches |
|---|---|
| branch, target | a conditional jump, or the target of a jump, call or return |
| address | a base, index, stack pointer, count of `rep`, or index of a gather or scatter |
| mask on memory | the mask of `vpmaskmov` or of any instruction with a memory operand |
| variable time | a division, a root, a scalar floating-point instruction, a compress or an expand, a register operand of a gather (the words that it loads are followed and not reported), or the mask of `pdep` or `pext` |
| MXCSR | a vector instruction that multiplies or computes in floating point while MXCSR is not 0x1fbf; `ldmxcsr` |
| unusual double | (an operand or result of vector floating-point arithmetic is subnormal, infinite or not a number, or a result underflows; only for the inputs that were run) |
| secret stored outside stack and output | any other memory (globals, the inputs, the caller's frame) |
| unknown instruction | (the run fails on any instruction not listed in [src/table.rs](src/table.rs), and on rare forms like `push ax`) |
| output without taint | (a byte of the output reached by no secret; the test would then have been empty) |

The following four quantities are counted but do not fail the run:

- *plain loads* of secret words outside libc, namely `mov r, [base + offset]`, `movzx` of a byte and `pop` (background in [../../uarch](../../uarch/README.md));
- *loaded words*: loads of any word into a general register or the flags such that the loaded value reaches an address, a jump or a saved register of the caller with no lfence in between ([the timing test](../README.md#loaded-words-as-addresses-zen-3-and-zen-4)), not counting return addresses, the caller's own loads or loads in libc;
- secret bytes still on the stack and in registers when the call returns, apart from the status (the return value) and the flags;
- bytes of the input read twice, or read after a byte of the output has been written.

## Soundness argument

Provided the rules are sound, a report-free run covers every value of the secrets simultaneously, including the rare digits of recoded scalars and special points missed by tests on sampled inputs.

Consider two calls that differ only in their secrets. They start at the same instruction and agree on all untainted state. Assume each propagation rule is sound, meaning that anything a rule leaves untainted depends only on untainted values. Consequently, after the instruction the two calls continue to agree on all untainted state. If the run reports nothing, the next instruction and every address are untainted, hence equal in both calls. By induction, for every value of the secrets the call takes the executed path with identical addresses and identical taint.

This conclusion holds for the run's public parameters, and in Rust and Go it holds for the side of the branches on rejections that the run took. The public parameters are the build, the placement of the stack and of the buffers (which do not overlap), MXCSR on entry, the registers on entry (which are cleared except in Go), the state of Go's runtime (with the collector and preemption disabled and system calls emulated) and the public inputs.

The peer's point is a public input in all three implementations. So is the digest length in C and Rust, and in Go the digest outside deterministic signing. In C and Rust, the seed of the [random scale](../../../writeup/04-variable-base.md#random-scale) at which a peer's tables are kept is a secret input of every call that takes it; in Go, it is a secret input of three operations. Everywhere else, the seed and the [stored peer tables](../../../writeup/04-variable-base.md#stored-peer-tables) made from it, which are computed once for a peer's point and then kept, are public.

## Trusted components and tests

The trusted components are the decoder together with the propagation rules, the stepping, and the list of variable-time instructions.

The decoder obtains operands, implicit registers and flags from iced-x86. The propagation rules are written in src/table.rs and in `step` in src/main.rs. By default a result depends on all of its sources.

More precise rules cover copies, `and` and `or` byte by byte; vector operations, insertions, extractions, gathers and scatters element by element; masks bit by bit; flags one by one; `xor r, r` and similar idioms; operands that `vpternlog` ignores; `vpshufd`, `vinserti128` and `vpermq` with an immediate; `vpbroadcastb`, which reads one byte; and `vpshufb`, `vpmaskmovq` and `vpblendvb` when the indices or the mask are public. Two further rules, used for Go only, cover `cmov` under public flags and `bsf` and `bsr` of a public register. These two go through the first two kinds of test below but not the others.

Stepping copies each instruction out of line and has the processor execute it, restoring all registers before the instruction and saving them after it. Jumps, calls and returns are interpreted, and the outcome is compared against that of a direct call.

Four kinds of test cover the decoder and the rules:

- Trials: each executed instruction is also run on its own, four times, with random values and random taint, and again with the tainted values changed. Anything the rule leaves untainted must match across the two. Trials skip jumps, calls, `ldmxcsr`, `rdtsc`, `cpuid`, `xgetbv`, variable-time instructions, scatters and a few forms of address (through `fs`, absolute, base equal to index, destinations relative to rip), and a wrong rule can pass four trials undetected.
- Runs: every function is run on two random inputs and on zeros (except for keys and nonces, which are small numbers), all with the same public inputs, and before each instruction the runs must agree on every untainted byte of the registers.
- leaks.c contains 160 short functions that leak on purpose, each of which must be reported under the right heading; 38 that merely appear to leak and must pass; 5 that leak only when buffers, stack or MXCSR are moved; and 20 that exercise the count of loaded words. All 100 functions that concern branches, targets or addresses, or that must pass, and that need no AVX-512 are also run under Valgrind, through [taint.py](taint.py) on a build with `-DNO_AVX512` (`bash valgrind.sh build`). Valgrind, [built to follow all flags](../../../code/small/CHECKS.md#valgrind-for-check-taint), reaches the same verdict on 98 of them; one of the other two leaks through the address of a prefetch, which Memcheck does not look at, and one through the upper half of a register, which the processor keeps when `bsf` on 32 bits has a zero source and Valgrind clears ([valgrind-leaks.txt](results/valgrind-leaks.txt)). The 98 include a branch on a carry kept across `dec`, which version 3.22 as released [does not follow](../results/valgrinds.txt).
- mutants.py applies 87 alterations to the tool's source, one at a time, and each alteration has to be detected. All of them are ([results/mutants.txt](results/mutants.txt)).

Last, small.sh runs [seeded.py](seeded.py), which injects leaks one at a time into copies of the implementations; every leak that it injects has to be reported ([results](../README.md#taint-tracking)).

src/table.rs marks the variable-time instructions by hand with the flag `SLOW`. This list is an assumption about the processor, and whether the remaining instructions execute in constant time is not tested in this work.

## The mode for Go

[src/go.rs](src/go.rs) handles Go by copying a stopped process and stepping the copy between two marker functions, which [the test program](../go/ctgo/step.go) calls before and after the traced call. It departs from the mode for C and Rust in the following ways.

- It is the one mode to report a secret shift count. It interprets system calls as well, and reports a secret argument to any of them.
- It alone looks at the index of `bzhi`: a secret index in the assembly of the inversions is listed, and one anywhere else fails the run.
- From the moment the public key and the signature are parsed or encoded, it considers them public, and it compares the runs only as far as that point.
- Rather than reporting stores, it counts the secret bytes that remain in memory. After a call that neither returns nor parses a key, it fails if those bytes contain a copy of the key or of a nonce passed in as input (it does not search for derived nonces).
- Just one tainted byte of output suffices (none, once such a result is public). Plain loads and loaded words are left out of the listing.

## Value barriers

[barrier.c](barrier.c) scans a 32-entry table under masks in three variants. One has no [value barrier](../../../writeup/13-constant-time.md#compilers-and-value-barriers), one has a barrier on the index only, and one has a barrier on each mask. steptaint reports no build by gcc 11 to 14. The table lists the clang versions whose builds it reports ([barrier.txt](results/barrier.txt)).

| barrier | -O1 | -O2 | -O3 | -Os |
|---|---|---|---|---|
| none | 16 to 20 | none | 17 to 20 | 16 to 20 |
| on the index only | none | none | 17 to 20 | 16 to 20 |
| on each mask | none | none | none | none |

The portable C scans with masks taken from vector comparisons, and in that code these compilers make no branch even [without its barriers](../README.md#taint-tracking).

## Usage

    sh run.sh build                                          # builds the tool and tests it on leaks.c
    python3 mutants.py build && python3 mutants.py build run
    WORKERS=12 bash small.sh build > results/small-x86.txt   # C, Rust and Go, then the injected leaks; half an hour
    CCS='gcc-13 clang-18' bash compilers.sh build            # the lines of results/compilers.txt for these compilers
    CCS='gcc-13 clang-18' bash barrier.sh build              # the lines of results/barrier.txt for these compilers

The tool runs on x86-64 Linux and needs cargo (crates iced-x86 and libc), Python 3 and binutils. Beyond these, run.sh and small.sh need a processor with AVX-512 IFMA, and small.sh needs gcc, clang, Go and perl. `WORKERS` sets the number of concurrent processes in small.sh and compilers.sh and defaults to four.

These variables, among others, affect steptaint when it is not in its mode for Go:

| variable | effect |
|---|---|
| `STEPTAINT_LOADS=1` | lists the plain loads and the loaded words |
| `STEPTAINT_KINDS=1` | lists the instruction forms that were executed |
| `STEPTAINT_HELD=1` | lists the taint of the registers and the tainted bytes of the stack when the call ends |
| `STEPTAINT_PLACE=A,B,C,M` (hexadecimal) | displaces the input by A bytes, the output by B bytes, and both of them and the stack by another 16·C bytes; begins the function with MXCSR = M |
