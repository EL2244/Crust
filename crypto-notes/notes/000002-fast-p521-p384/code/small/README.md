# The C, Rust and Go implementations

Our [C](C.md), [Rust](rust/README.md) and [Go](../../go/README.md) implementations of the formulas of [this note](../../README.md), on fast constant-time scalar multiplication for P-384 and P-521, are intended to be read and adapted. Each provides key generation, ECDH, and ECDSA signing and verification on both curves, with optional per-key tables for verification and [stored peer tables](../../writeup/04-variable-base.md#stored-peer-tables) (comb tables for an ECDH peer's point, computed once and kept private).

C, Rust and Go share one method, described [below](#method), and each has several [backends](#backends). The C and Rust implementations add [routines](MACHINE.md#routines) that run a whole scalar multiplication in assembly on fourteen kinds of core, and they offer [further calls](C.md#further-calls) such as batch verification. Using their assembly, they take less time than AWS-LC in every call [timed below](#speed). For one build each, the assembly is [proved](#proofs) correct and, on keys and nonces, constant-time in a model of x86-64 and AArch64, with listed gaps.

| | source | assembly | page |
|---|---|---|---|
| C | [c/](c/), 4,700 lines, 1,380 of them for the further calls and [other methods](C.md#other-methods-and-layouts), and 320 generated ones; `make` builds `build/libfastp.a` | [asm/](asm/) | [C.md](C.md) |
| Rust | [rust/](rust/), a `no_std` crate that mirrors c/ | the same files | [rust/README.md](rust/README.md) |
| Go | [../../go/](../../go/), in place of calls to crypto/ecdsa and crypto/ecdh | its own | [go/README.md](../../go/README.md) |

The three pages have the same main sections in the same order. The C and Rust implementations are kept in this directory. [MACHINE.md](MACHINE.md) describes what the two implementations share: a bytecode interpreter with 33 instructions, which runs the curve arithmetic as fixed bytecode programs, together with its assembly and the routines. [gen/README.md](gen/README.md) describes the program that generates their assembly (written in Go, though not part of the Go implementation), and [CHECKS.md](CHECKS.md) their tests.

The AArch64 assembly is stored in [two parts](../parts/join.sh), which `make` joins; before `cargo` on AArch64, run `sh ../parts/join.sh` once.

A short path through the code starts with [the method](#method) and [the security claims](#security-claims) on this page. It then takes the interface, the programs and the portable interpreter for one curve, about 3,000 lines [in C](C.md#reading-order) or 3,600 [in Rust](rust/README.md#reading-order), and last [the generator](gen/README.md#reading-the-generator) of one backend, of which mulx is the smallest: about 3,300 lines with the interpreter, for P-384. The further calls and the other methods can wait.

[Appendix A](../../writeup/A-lifting.md#choosing-an-implementation) compares the three implementations for readers who need to choose among them.

## Speed

Entries are microseconds per call, back to back, for ECDH / signing with nonce generation / verification. Clock rates differ between machines, so times compare only within a row.

| | P-384: C | Go | AWS-LC | P-521: C | Go | AWS-LC |
|---|---|---|---|---|---|---|
| Cascade Lake | 85 / 26 / 98 | 135 / 39 / 157 | 178 / 109 / 245 | 146 / 43 / 169 | 210 / 55 / 244 | 248 / 216 / 407 |
| Ice Lake | 35 / 13 / 38 | 41 / 17 / 46 | 152 / 91 / 208 | 57 / 20 / 63 | 65 / 26 / 75 | 221 / 174 / 346 |
| Sapphire Rapids | 42 / 12 / 47 | 47 / 17 / 53 | 147 / 80 / 195 | 64 / 20 / 73 | 82 / 26 / 93 | 219 / 156 / 316 |
| Emerald Rapids | 39 / 12 / 42 | 42 / 16 / 47 | 148 / 81 / 196 | 58 / 19 / 66 | 69 / 25 / 78 | 219 / 157 / 316 |
| Granite Rapids | 32 / 9.9 / 35 | 35 / 13 / 39 | 119 / 66 / 160 | 47 / 14 / 53 | 54 / 18 / 61 | 178 / 126 / 259 |
| Zen 2 | 101 / 27 / 70 | 116 / 30 / 130 | 166 / 95 / 226 | 111 / 32 / 129 | 188 / 43 / 213 | 283 / 199 / 426 |
| Zen 3 | 75 / 19 / 56 | 77 / 21 / 87 | 144 / 84 / 198 | 76 / 24 / 86 | 119 / 30 / 132 | 237 / 168 / 342 |
| Zen 4 | 31 / 10 / 33 | 35 / 13 / 39 | 136 / 79 / 187 | 51 / 15 / 55 | 56 / 19 / 65 | 228 / 160 / 326 |
| Zen 5 | 19 / 7.0 / 21 | 27 / 9.0 / 30 | 91 / 54 / 124 | 28 / 8.5 / 31 | 41 / 12 / 46 | 149 / 107 / 220 |
| Neoverse N1 | 168 / 40 / 187 | 268 / 59 / 299 | 313 / 209 / 455 | 204 / 55 / 232 | 429 / 83 / 469 | 676 / 510 / 1,037 |
| Neoverse V1 | 92 / 22 / 104 | 112 / 27 / 124 | 194 / 106 / 261 | 132 / 28 / 150 | 155 / 40 / 172 | 304 / 222 / 458 |
| Neoverse V2 | 62 / 15 / 71 | 85 / 21 / 94 | 168 / 87 / 221 | 101 / 23 / 112 | 110 / 29 / 122 | 264 / 180 / 380 |
| Neoverse N3 | 79 / 17 / 89 | 91 / 22 / 100 | 167 / 89 / 222 | 101 / 23 / 117 | 135 / 36 / 152 | 341 / 197 / 463 |
| Apple M2 | 55 / 9.5 / 62 |  | 117 / 66 / 162 | 76 / 19 / 85 |  | 167 / 130 / 261 |
| Apple M4 | 37 / 6.9 / 40 |  | 70 / 46 / 104 | 57 / 11 / 63 |  | 97 / 81 / 163 |

The C implementation (built with gcc 13, and with clang on the Macs), the Go implementation and AWS-LC 5.12 were timed by the same processes. The Go times are for server cores only, and exclude the cost of entering Go from the benchmark program. The C implementation derives nonces by RFC 6979 on the servers and by one hash on the Macs. On the Macs, the measurements ran in virtual machines on performance cores. The times come from the runs *three* and *mac* in [small.csv](../../bench/results/small.csv). For [C](../../writeup/E-results.md#the-c-and-rust-implementations) and for [Go](../../writeup/E-results.md#the-go-implementation), Appendix E gives the conditions and the remaining calls, which were timed in other runs.

The first four points below are for back-to-back calls.

- Where a routine runs, the bytecode programs without the routine take up to 1.4 times as long in key generation, signing and ECDH, and up to 1.7 times as long in verification ([by core](../../writeup/E-results.md#routines-against-programs)).
- On the server cores the Rust implementation takes 0.91 to 1.06 times as long as the C implementation.
- [Verified Garbage](https://github.com/pyca/verified-garbage) is the Python Cryptographic Authority's Rust crate with formally verified assembly (commit f1d1d33). In a separate run in which both ran in the same processes, the C implementation is 1.3 to 3.7 times as fast at key generation, ECDH, signing and verification on the twelve server cores other than Zen 2, and 1.8 times as fast in the geometric mean. The Go implementation is 1.0 to 1.8 times as fast without `AroundSecrets`, its hook for a function called before and after work on a key. The rows for Go come from [other processes](../../bench/results/SUMMARY.md#rows-of-the-go-implementation).
- In C, per-key tables reduce the time of verification to between a fifth and about a third, while ECDH with stored peer tables needs 0.8 to 1.4 times the time of key generation on the server cores.
- Calls that are not back to back can take longer: in C, the extra time is 5 to 32 µs from main memory on the server cores, and after a 1 ms sleep it depends on the host: up to 73 µs on Ice Lake, 36 on Zen 2, 23 on Zen 3 and 20 on Cascade Lake in one run, and up to 109, 53 and 58 µs on the first three in another ([by core](../../writeup/E-results.md#cold-and-spaced-calls)).

On some AMD cores the speed of a call can depend on where the pages of the program's file are placed in memory. We timed 1,050 to 1,200 copies of the shared object on each core, about half of them for each curve. Some call took over 1.1 times its usual time in 12 copies on Zen 5 (at worst 2.7 times), in 8 on Zen 2 (at worst 2.5 times), in 3 on Zen 3 (at worst 1.2 times) and in 15 on Zen 4 (1.1 times), and in no copy on the other cores tested ([copies.csv](../../bench/results/copies.csv)).

## What the caller does

| task | C and Rust | Go |
|---|---|---|
| random bytes | caller | `rand.Read` |
| nonces | caller: uniform or by RFC 6979, never used for two digests or keys | implementation |
| seed that blinds an ECDH peer's tables by a [random scale](../../writeup/04-variable-base.md#random-scale), a random common denominator for their coordinates | caller: 32 random bytes, fresh for each call and independent of the key | implementation |
| encodings | caller: SEC 1, DER; compressed points through a further call | implementation: DER, uncompressed SEC 1 |
| memory | caller: curve structure (a curve's bytecode programs and tables of G), work area (scratch memory), tables, the objects of the further calls, up to 56 KiB of stack | implementation |
| random weights in batch verification | caller: 16 fresh random bytes for each claim [s]G = R + [h]A of the batch, independent of one another and unknown to the senders | no batches |
| alternate signal stack | caller: [block signals or clear it](#clearing) | implementation, [in some builds](../../go/README.md#clearing) |

In C, Rust and Go alike the caller hashes the message, and a verifier computes the digest itself, since anyone can make a digest and a signature that verify under any key. The caller is also responsible for low s, fault checks, blinding against power analysis, and clearing any copies of secrets that it keeps. In C and Rust, curve structures, per-key tables, stored peer tables, and the programs and stored multiples of a key that the further calls use must be protected from modification, and stored peer tables must also stay secret, because they contain their seed. Further duties are listed for [C](C.md#what-the-caller-does), [Rust](rust/README.md#what-the-caller-does) and [Go](../../go/README.md#what-the-caller-does), and build rules in [appendix A](../../writeup/A-lifting.md#compiled-code).

Certain processors need further measures ([chapter 13](../../writeup/13-constant-time.md) describes the effects and [appendix A](../../writeup/A-lifting.md#processors) gives the rules). SSBD means disabling speculative store bypass, preferably for the whole process. On Linux and Android, `fastp_store_bypass(0)` (`store_bypass(false)` in Rust) sets it for the calling thread and for the threads and programs that it starts, as [examples/sign.c](examples/sign.c) does.

| processor | C and Rust | Go |
|---|---|---|
| Granite Rapids, Emerald Rapids; client cores for which Intel documents a similar data-dependent prefetcher (not measured) | SSBD | SSBD |
| Ice Lake | use the assembly; SSBD for compiled code | SSBD |
| Zen 3, Zen 4, Zen 5 | use the assembly; SSBD does not help compiled code on Zen 3 and Zen 4 | SSBD and signing with a random source on Zen 3 and Zen 4; [small differences](#timing-tests) remain |
| Apple M2 | a seed that the peer cannot predict; leave the [CPU feature word](C.md#choosing-the-backend) as detection sets it | nothing further |
| AArch64 with DIT, Arm's mode for data-independent timing | leave the bits for DIT and the barrier `sb` set in the CPU feature word (`cpu`); on systems whose run-time detection of processor features does not look for them, set the ones that the core has | set where Go detects the bit |

## Security claims

The secrets are private keys, nonces, the shared x-coordinate (both coordinates in `fastp_multiply`) and the seed of ECDH, whose handling takes place partly in compiled code and outside DIT. In C and Rust the digest being signed is secret as well, except for its length and, on P-521, for digests over 65 bytes long. Other points, signatures and the status a call returns are public.

By constant time we mean that secrets affect no branch or address, that tables are always read in full, and that secrets never reach variable-time instructions or floating-point arithmetic. On Zen 2 and Zen 3, verification on P-384 multiplies in floating point, on public numbers only: no entry point for secrets in the assembly reaches that code (`make check-reach`). See [the Go page](../../go/README.md#constant-time) for the Go implementation's exceptions.

Which instructions run in constant time is [an assumption](../../writeup/13-constant-time.md#assumptions-about-instruction-timing). Intel guarantees its list, on Ice Lake and later, solely in a mode (DOITM) that unprivileged code cannot set. Arm's list covers only one mode, DIT, and hence only cores that implement it; what was tested in that mode is given in [chapter 13](../../writeup/13-constant-time.md#dit-and-landing-pads-on-arm). As far as we know, AMD has no such list.

The shared assembly departs from these lists in a few places.

- On AArch64 it confines work on secrets to instructions in [our extract](../tools/dit_a64.txt) of Arm's list, with three exceptions: the vector `bic` on registers and the single-lane `st1` of the table scans, for which the evidence is the timing tests, and a shift by a register holding a public count.
- On x86-64 it steps outside Intel's list with `bzhi` (whose index is secret in the inversions), `rorx`, `sarx`, `shld` and `shrd` (with public counts), `vpbroadcastw`, `vpbroadcastd` and `vpbroadcastq`, and, in the routines for cores without IFMA, with moves, blends and shuffles that are named as floating-point instructions, such as `vshufps`. The evidence for these is the timing tests.

Conditional moves on secrets never read memory, since a conditional move that is not taken may skip its load. The instructions that `make check-steps` allows secrets to reach are listed in [step_x86.h](tests/step_x86.h) and [step_a64.h](tests/step_a64.h), which also name those that are not on the vendors' lists. Compiled code has no constant-time guarantee beyond what the tests of a given build show.

These claims say nothing about power, frequency, faults, speculation across calls or the data-dependent prefetchers of cores other than those [covered below](#data-dependent-prefetchers).

### Timing tests

[Statistical tests](../../bench/ct/README.md) contrast classes of keys and nonces with random ones on server cores from Intel, AMD and Arm and on Apple's M2 and M4. The *limit* of a test is the smallest delay that it detects nine times in ten (in long series, half of the time), and a *row* is one run of an operation in one backend and setting. *Long series* use no classes and ask, over many processes, whether random inputs differ among themselves; a *single process* varies when they differ in a way particular to that process. None of [the differences found](../../bench/ct/README.md#confirmed-differences) has led to key recovery.

*Shared assembly, from C and Rust.* The classes follow the digits of each comb, window and routine. They agree with random inputs in all 1,708 rows, 367 of them with a routine. The [limits](../../bench/ct/README.md#the-c-and-rust-implementations) are 0.93 to 130 cycles in signing, up to 140 cycles in ECDH from the first use of the key and up to 1,100 cycles in the further calls on eight keys at once. These are the smallest values from repeated runs without SSBD or a busy sibling thread. [Long series](../../bench/ct/README.md#long-series) of key generation and signing on Zen 2 to Zen 5 and four Intel cores find no difference among random keys in the code selected by detection. On Zen, their [limits](MACHINE.md#ice-lake-zen-3-and-zen-4) are 0.05 to 0.4 cycle. [A longer run](../../bench/ct/README.md#two-clocks-on-zen-5) on Zen 5 finds IFMA signing 0.2 to 0.4 cycle faster for one-bit nonces, and inversions timed in isolation 0.4 to 0.8 cycle faster for some values. Both differences appear in the constant-rate counter but not in core cycles.

*Portable C and Rust.* Of 845 rows, 19 differ, all but one on P-384. C built by gcc differs by 2 to 7 cycles on Ice Lake without SSBD and by up to 11 on Zen 4 with SSBD, and Rust differs by 3 to 5 on Zen 3 with SSBD. In three rows a difference is neither confirmed nor cleared. The limits reach 280 cycles in signing and 1,100 in ECDH. In long series on Zen 3 and Zen 4, random keys differ among themselves by 0.8 to 3.4 cycles in 10 of 16 calls with SSBD on, and by 0.4 cycle in one of 16 calls with SSBD off; on Zen 5 none does. On Zen 3 and Zen 4, 39 of 3,808 [single processes](../../bench/ct/README.md#single-processes) vary in C, by up to 30 cycles, and 14 of 4,256 vary in Rust, by up to 57 cycles. The rows time the portable backend in builds that include the assembly; C built without it was not timed.

*Go.* No class differs in complete calls of [the main run](../../bench/ct/README.md#the-go-implementation), which has no rows for the M2. Fifteen rows, all of ECDH, are too noisy for a claim. The other tests find the differences below, in cycles ([details](../../go/README.md#timing-tests)). In a control build with [the scalar first in the key](../../bench/ct/README.md#the-first-word-of-a-key-in-go), ECDH with stored peer tables on Zen 4 differs among keys by 0.1 to 0.2 cycle.

| test | core and code | difference |
|---|---|---|
| inversions timed in isolation | Zen 5, Neoverse V2 | eight rows differ, by up to 1.2 on Zen 5 (constant-rate counter) and 0.19 on Neoverse V2 |
| the longer run | Zen 5, IFMA signing | 0.3 to 0.7 faster for one-bit nonces, only by the constant-rate counter |
| long series of random inputs | Zen 3, ECDH with stored peer tables on P-521 in AVX2 | differs by 1.0 without SSBD, and three of its single processes vary, by up to 6.8 |
| long series of random inputs | Zen 4, deterministic signing on P-384 with IFMA | two of five series differ by 0.1 without SSBD, three single processes vary, by up to 1.4, and four follow a byte, by up to 3.7 |
| long series; single processes | Zen 4, signing on P-384 with IFMA and the same random bytes | one of four series without SSBD differs, by 0.12; with and without SSBD, 11 of 624 processes vary, by up to 3.3, and 25 follow a byte, by up to 10 |
| longer single processes | Zen 4, signing on P-384 with IFMA | 6 of 312 vary, by up to 2.9, and 14 follow a byte, by up to 5.2, with and without SSBD |
| single processes | Zen 4, IFMA | without SSBD, five of 4,592 vary, by up to 6.5, and in eight the time of signing [follows a byte](../../bench/ct/README.md#long-series) of the input, by up to 6.5 |
| long series; single processes | Zen 3, portable backend of P-384 (its arithmetic in Go, without assembly) | without SSBD, differs by 0.8, and 31 of 576 processes vary, by up to 15 |

### Data-dependent prefetchers

There are signs of a [data-dependent prefetcher](../../writeup/13-constant-time.md#data-dependent-prefetchers) on Granite and Emerald Rapids. A probe ([Granite](../../bench/ct/README.md#granite-rapids), [Emerald](../../bench/ct/README.md#emerald-rapids)) sets words of keys and nonces to address-like values and looks for loads from those addresses. Other code on the core can *train* the prefetcher to take the words that a load reads as addresses.

- While the prefetcher is untrained, the probe detects no such load in the shared assembly, with one exception that has not been traced: the [backend](#backends) mulx called from Rust on P-521 on Granite Rapids, at a few stack locations. It does detect some in the portable C and in Go, and in one run of the portable Rust.
- After training, the probe detects such loads in every kind of call of the portable C and Rust, in some kinds of call in each backend of Go, in the assembly of mulx and, after a small share of calls, in that of avx2. With the ifma backend of C and Rust, which detection selects, it detects none in any of 72 kinds of call (1,114,112 runs of 16 calls and 255,360 of 128) on each core.
- With SSBD active no run reaches [the probe's threshold](../../bench/ct/README.md#the-pointer-probe), in the assembly, in the portable C and Rust or in Go, though not every setting ran under it. In some of these runs of the portable Rust, one of the probe's lines is found in the cache after one of 16 calls.

The probe has limits. Any one process can miss a load: after training, the probe's control (one load placed 16 words before an address-like word) is detected in only 19 of 64 processes on Granite Rapids, and in only 24 of 64 on Emerald Rapids. The probe does not target the product r·d in signing, or words of field elements. The untrained result depends on where the code is located, and for that reason `make check-gen` pins the x86-64 text. Any change to that text, to the programs or to these cores' [fences and register widths](MACHINE.md#settings-by-core) means the measurement has to be repeated ([the rule in the assembly](MACHINE.md#granite-and-emerald-rapids)).

On Apple's M2 the prefetcher ignores DIT. C, Rust and Go therefore hold the points of an ECDH peer at [a random scale](../../writeup/04-variable-base.md#random-scale), which prevents the peer from giving the form of an address to words that the key selects. The scale has three gaps. Words stored before the scale is applied follow the peer's point alone and can have that form. It does not hide an x-coordinate of zero, which a peer can induce. Finally, a peer that can predict the seed [defeats it](../../bench/ct/README.md#apple-m2-and-m4). C and Rust can leave the seed recoverable from the work area after ECDH without stored tables or `fastp_multiply`, so each seed must be passed to at most one call; stored peer tables keep their seeds. These measures are tested (in C and Rust without stored peer tables, in Go on the M4 only) but have not been proved.

### Clearing

Before a call on secrets returns in C and Rust, the shared assembly clears the secrets in the work area, the scratch registers ([which ones](MACHINE.md#proofs)) and 16 KiB of stack, a size chosen for a signal frame, below the stack of a routine if one has run. Compiled code tries to do the same but gives no guarantee. Tables at the random scale can stay in the work area after ECDH (a routine writes none there). On AArch64 the assembly does not touch x18, and in most builds its callers zero that register before each run ([details](MACHINE.md#signals)). No clearing reaches alternate signal stacks, larger signal frames (Arm's SME, systems other than Linux), deep handlers, calls left by a long jump or state the kernel saves.

When a signal is handled on an alternate stack, the registers remain on that stack until at least the next signal. Programs with such a stack block signals around calls on secrets, like [examples/sign.c](examples/sign.c), or clear that stack afterwards. In glibc, setuid and setgid reach other threads through a signal that cannot be blocked and that runs on that stack. [MACHINE.md](MACHINE.md#clearing) goes into the details, and the Go page gives [a table by build](../../go/README.md#clearing).

## Proofs

*Proved* refers to a Lean theorem checked by Lean's kernel from Lean's three standard axioms. The full claims appear in [SOUNDNESS.md](../../SOUNDNESS.md) for [C and Rust](../../SOUNDNESS.md#c-and-rust-implementations) and for [Go](../../SOUNDNESS.md#go-implementation), along with their [limits](../../SOUNDNESS.md#limitations) and the premises that [have witnesses](../../SOUNDNESS.md#evidence-that-the-statements-have-content). The table concerns key generation, ECDH, signing and verification, with and without stored tables (per-key tables and stored peer tables). In the column for Go, routines are *Go's assembly routines*, the assembly functions that Go calls, none of which is a whole scalar multiplication. For C and Rust, a [*listed case*](C.md#proofs) fixes the predefined macros of a compiler and target, a digest length, a CPU feature word and an offset within a cache line. Several theorems on the C and Rust source code replace each call of the assembly by a *stand-in*, a function with the properties proved for that call.

| claim | [C](C.md#proofs) | [Rust](rust/README.md#proofs) | [Go](../../go/README.md#proofs) |
|---|---|---|---|
| **method** meets a specification [tied to the standards](../../SOUNDNESS.md#chain); no secret scalar meets an exceptional case of the incomplete formulas, except one pair for which a routine selects a doubling | proved, on the bytecode programs and tables dumped after `fastp_init` and on [each routine](../../proofs/NistP/Routines/README.md) | the same programs | proved, on a model of the Go code |
| **assembly**, read from | [the text](MACHINE.md#proofs) of the ELF build with all thirteen [backends](#backends) (counted per curve) and sixteen routines, rewritten by a trusted script that compares it with the bytes that GNU as produces | the same assembly | a trusted disassembly of the bytes that Go 1.27.5 links for Linux without cgo |
| results, memory, calling convention | proved for each call, with and without routines (with IFMA for listed values of the word that sets widths and fences) | the same | proved for all assembly routines but two that identify the core, on listed arguments |
| constant time | proved (shift counts not observed), with listed gaps, for calls on keys, nonces and digests; nothing is stated for the runs that build a peer's tables from the seed or for the routines in floating point, which take public numbers | the same | proved on secrets, for the same routines and arguments (shift counts not observed) |
| clearing | proved, with listed gaps, for calls on keys and nonces; the call that reads a digest leaves it in one slot of the work area and, on AArch64, in scratch registers | the same | proved for the routines that zero registers and for `drain` and `drainSlowly`, which fill the store queue with zeros (state at exit); their use and the stack are tested |
| **source**, read from | source text or LLVM IR | translation by Charon and Aeneas; LLVM IR | go/ssa and syntax trees |
| results | *around the stand-in*, with the output in memory separate from the inputs: proved for these calls, `fastp_init` and the two `prepare` functions (which build stored tables), for every digest length and every CPU feature word that selects the backend, with and without routines, in the build with all backends, under one compiler each. *Detection*: in part. *Without the stand-in, and in portable C* (not the two `prepare` functions): mostly listed cases | proved for `new`, these calls and the small functions around them, with and without routines, for all inputs, on stated premises | proved for most exported functions, for digests of up to 128 bytes, joined down to the assembly, with SHA-2 and the fallback to crypto/ecdsa assumed |
| constant time | *around the stand-in*, with the output separate: proved for calls on keys and nonces that return, with and without routines, for digests of up to 72 bytes (public on P-521 above 65). *In portable C*: in listed cases, not for `fastp_ecdh` as a whole | proved for calls on keys and nonces that return: around a stand-in for digests of up to 72 bytes, inside the portable bytecode interpreter in listed cases | proved layer by layer, not for a whole function |
| clearing | proved in the same cases, given that the assembly clears its memory. *Without the stand-in*: listed cases. *In portable C*: the work area only, not the seed. Values from the random scale may stay; registers, spills and stack are tested | proved in the same cases, with a stand-in given that the interpreter clears its memory. Values from the random scale may stay; registers, spills and stack are tested | proved in listed calls for the workspace and, with listed exceptions, for key and nonce in allocated objects; stack and registers are tested; what refused keys and draws and a peer's scale leave in allocated objects is neither proved nor tested |
| **compiled code** | tested | tested | tested |
| **effect of the measures** against data-dependent loads and prefetchers | measured in part, with [findings](#data-dependent-prefetchers); no proof | the same | the same |

The assembly theorems are relative to the processor model of [note 000015](../../../000015-processor-model/README.md), which covers the code's AVX2, AVX-512 IFMA, floating-point, NEON and SVE2 instructions. The model is [trusted](../../SOUNDNESS.md#t4-processor-models), and it is compared against [real cores](../../proofs/tools-linked/README.md). Under [assumptions on the system](../../proofs/sail/README.md#what-is-trusted), the theorems on results, accesses and most of the clearing are [carried over](../../proofs/sail/README.md) to the assembled bytes on patched versions of two public Sail models, but those on timing and on [other listed points](../../proofs/sail/README.md#what-is-not-proved) are not. [The README of the proofs](../../proofs/README.md#the-processor-models) describes the model's scope. Beyond the models, the note [trusts](../../SOUNDNESS.md#trusted-base) the parsers, translators and compilers, the stand-ins, and the premise that real calls between layers are runs that the theorems admit. The machine code that compilers emit is tested; no proof covers it.

The other calls are proved in part.

- For the [further calls](../../proofs/NistP/Small/README.md#further-calls), the theorems cover their programs and the runs of these in assembly (not on mulx for P-521), the C around them, with the stand-in, for listed lengths and counts (not `fastp_check_claims` as a whole, nor `fastp_verify_even` where routines run), and the results of the Rust implementation for all inputs, with the contract of the assembly as a premise.
- Under each of the [other methods](../../proofs/NistP/Small/README.md#other-methods-and-layouts), they cover ECDH: in the assembly for AArch64, with constant time and, within limits, clearing; in C in listed cases and in Rust for all inputs, on x86-64 both with the contract of the assembly as a premise.
- Under the other layouts, they cover key generation, signing and ECDH with stored peer tables, in the assembly of ifma and, without timing, in C in listed cases (on neon with the contract of the assembly as a premise); in Rust they cover the results and take the contract of the assembly as a premise.
- For `fastp_store_bypass`, the request from the C to Linux is proved on four arguments.

## Tests

    make check                # C and assembly; run it with gcc and with clang
    make check-rust check-gen # the crate; the generator
    make check-all            # nearly all targets
    (cd ../../go && go test -timeout 30m ./...)

Since constant time and clearing of compiled code are properties of a build, the checks need to be run with each compiler, target and set of options. [CHECKS.md](CHECKS.md) explains what each target shows, [the Go page](../../go/README.md#tests) describes the Go tests, and [REQUIREMENTS.md](../../REQUIREMENTS.md) names the tools.

Plain names are targets of `make` (C, Rust) or tests that `go test` runs.

| kind of test | C | Rust | Go |
|---|---|---|---|
| Wycheproof, NIST and RFC vectors | check | check-rust | `go test` (without those of RFC 9180) |
| comparison with an outside library | check (libcrypto) | check-rust (libcrypto) | `go test` (crypto/ecdsa, crypto/ecdh, math/big) |
| each backend against plain arithmetic, with limbs at their bounds | check | shared assembly; check-rust for the portable code | TestFields and tests by backend ([references](../../go/ASSEMBLY.md#references)) |
| routines against the portable code, on scalars, points and scales at the edges, with rare carries | check (carries on x86-64 Linux only) | shared assembly | no routines |
| further calls | check | check-rust | none |
| other methods and comb layouts | check-methods, check-combs, check-layouts | check-methods, check-rust-combs | none |
| comparisons one bit from their thresholds | check | check-rust | TestCompare\* |
| long searches | fuzz | check-rust-long | testdata/fuzz.sh |
| every condition goes both ways, but for listed exceptions | check-coverage (C and assembly) | check-rust-cover | testdata/modes.sh (Go and assembly) |
| small wrong changes to the routines, listed where tests miss them | check-mutants | shared assembly | no routines |
| memory errors, undefined behaviour | check (guard pages), check-sanitize | check-rust (memory written), check-miri, check-kani | TestFences (guard pages), testdata/modes.sh (race detector) |
| secrets followed through each instruction | check (signing), check-steps, check-taint ([patched valgrind](CHECKS.md#valgrind-for-check-taint)) | check-rust-steps, check-rust-taint (the same) | none in the package; [stored runs](../../bench/ct/README.md#taint-tracking) on amd64 |
| equal traces for different secrets | check-trace (signing, instructions only), check-steps (second run on other secrets) | check-rust (inversion only), check-rust-steps (as in C) | TestTraces |
| secrets kept from loads that reach addresses ([rules](MACHINE.md#rules-on-loads-and-prefetchers)) | check-steps | check-rust-steps (assembly only) | TestSteps (arm64, a related rule); on amd64 single measures only (TestArgumentsByVectors, TestGap, TestOffsets, TestSumPlace, TestNoSplit, TestDrains, TestFirstWord, TestLoads, rules of TestTraces) |
| no path from secrets to floating point | check (x86-64), check-steps | check-rust-steps | TestInstructions (assembly), TestTraces |
| data left behind | check | check-rust | TestWiped, TestRegisters, TestSignalStack, TestDumps |
| [processor modes](MACHINE.md#processor-modes) (DIT, MXCSR) | check, check-steps | check-rust, check-rust-steps | TestDIT, TestMXCSR |
| detection, choice of backend | check, check-cpus | check-rust, check-rust-cpus | TestChoice, TestModels, TestTrioChoice, TestOtherCores, TestPaces |
| generator, and that the assembly is its output | check-gen, check-plain | the same | TestGenerated, TestForms, testdata/modes.sh |
| equal bytes from different toolchains | check-bytes | check-bytes | not applicable |
| branch target identification (BTI) | check-bti | check-rust-bti | none: [no landing pads](../../go/ASSEMBLY.md#interface-of-the-routines), as in compiled Go |
| other options and builds | check-options, check-trapv, check-stacks, check-switches | check-rust | testdata/modes.sh |
| other processors and systems | check-arm, check-targets, check-macho (compiled and linked, not run) | check-rust-bti (AArch64 under qemu), check-rust-targets (compiled only) | testdata/modes.sh (arm64 under qemu, 386; others `go vet` only) |
| processor models against cores | [tools-linked](../../proofs/tools-linked/README.md) | the same assembly, called from C | tools-linked |
| the proofs' reading of the source against compiled code | [with the proofs](../../SOUNDNESS.md#t7-parsers-of-c-llvm-ir-and-go) | check-cosim; LLVM IR as for C | [with the proofs](../../proofs/NistP/GoSmall/README.md#tests-of-the-interpreter-and-the-parsers) |
| timing by class of key, prefetcher probes | [bench/ct](../../bench/ct/README.md) | the same | the same |
| a skipped backend counts as an error | `FASTP_REQUIRE` | `FASTP_REQUIRE` | `FASTP_REQUIRE`; `FASTP_WANT` for the selected backend |

## Method

The shared method is a [signed comb](../../writeup/A-lifting.md#design-of-the-c-and-rust-implementations). Within a column, table entries are added [over common denominators](../../writeup/03-addition.md#levels-and-trees). Columns are joined by steps R ← 2R + T, which are computed [through a parabola](../../writeup/03-addition.md#addition-through-a-parabola) or, when the portable C and Rust read stored tables under secrets, [as two sums](../../writeup/03-addition.md#doubling-as-two-sums). For a point used in a single call, the bases of its table are produced by doublings in the [slope plane](../../writeup/02-doubling.md#the-slope-plane), where each doubling needs two rounds of four multiplications. In C and Rust these operations are encoded as fixed bytecode programs, without data-dependent branches, for [the interpreter](MACHINE.md#bytecode-programs), so that, where the assembly runs, all work on a key or nonce is a single call into the assembly. Go implements the group law in Go itself and uses assembly for the field arithmetic, table scans and the loops of doublings, column steps and the inversion. That keeps the structure which [Go's policy on assembly](../../go/ASSEMBLY.md#gos-policy-on-assembly) asks for: routines that Go calls and tests against references in Go. The price is compiled code between the routines, whose timing and clearing are tested, not proved.

C and Rust run [k]G, [k]P or both as one instruction of the interpreter on the kinds of core where this was measured to be faster. The handler of that instruction calls a [routine](MACHINE.md#routines), which has its own representation, tables and formulas: for G it uses a comb with tables compiled in, and for P it uses [windows](../../writeup/04-variable-base.md#single-table-windowed-method) or a [comb built in the call](../../writeup/04-variable-base.md#run-time-comb). The generator writes the routines from formulas, like all other assembly. Checks, scalars, the random scale, output, the processor's mode and clearing stay with the programs and the interpreter, and the routines are tested with the comb as the reference.

The addition formulas are incomplete, yet within these layouts (the tables and the order of additions described above) they [cannot fail](../../writeup/06-exceptions.md#c-rust-and-go-implementations) on nonzero multiples of a single point. The argument for the layouts of C and Rust is given in [curve.c](c/curve.c), at `shapes`, and at the head of [layouts.c](c/layouts.c). The argument for the routines is given in [the generator's files](gen/README.md#routines). One routine meets equal points for one pair of scalars, k and n − k, and in that case it selects a doubling. If an addition in a sum were to fail, the call would return an error (the Go methods that return the public key would panic). During verification, a multiple of the key can collide with a multiple of G. When that happens, C and Rust compute the two multiples separately and add them with a case distinction, while Go falls back to crypto/ecdsa.

## Backends

Here a *backend* (`field` in the code) means the arithmetic code for one kind of multiplier ([representations](MACHINE.md#backends)). The choice depends on the features that detection reports, and the call rate plays no part in it unless the caller asks. On AArch64, detection in C and Rust queries only Linux, Android and Apple's systems; elsewhere they run the portable code without DIT unless the caller supplies the bits.

| processor | C and Rust | Go |
|---|---|---|
| x86-64 with AVX-512 IFMA and VBMI2 | ifma, or, at the caller's request, ifma128 (no instruction wider than 128 bits) for [infrequent calls on Ice Lake and some loads that lower the clock of later Intel cores](C.md#choosing-the-backend) | ifma |
| AMD cores without IFMA | avx2 | avx2 |
| other x86-64 | mulx | avx2 |
| AArch64 with SVE2 | sve | sve2 |
| other AArch64, P-384 | words (64-bit words in general registers) on cores with DIT, else neon | words on Apple's cores and where the system reports neither SVE nor the maker, else neon |
| other AArch64, P-521 | neon | neon |
| all others | portable | go |

Every x86-64 backend in assembly requires AVX2, BMI1 and BMI2, and those of C and Rust also require ADX. On Windows, C and Rust run the portable code. Under NetBSD, where signals [can corrupt the AVX registers](https://go.dev/issue/80285), detection on x86-64 picks the portable code. In C and Rust it reports no IFMA under macOS, and under OpenBSD it reports no routines on cores with IFMA ([reasons](C.md#choosing-the-backend)).

Per-core settings and routines are chosen according to the model that the processor reports (on Apple's systems, according to its features). A hypervisor may alter that report. Cores for which no timings were taken receive the backend and settings of their type. Among these cores, those with IFMA, AMD cores of Zen 2 and later, Skylake servers and Apple cores with DIT also receive the routines of their type, which need FMA on x86-64. The others run no routines.
