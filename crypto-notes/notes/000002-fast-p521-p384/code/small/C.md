# P-384 and P-521 in C

Our C implementation of [this note's](../../README.md) method offers key generation, ECDH, and ECDSA signing and verification on P-384 and P-521 via the functions in [fastp.h](c/fastp.h), which also declares [further calls](#further-calls) for batches, for several inputs at once and for protocols beyond ECDSA. It consists of about 5,000 lines of C, of which 320 are generated. It never allocates and keeps no global state.

The work on keys and nonces is done in assembly on x86-64 and AArch64 whenever [the `cpu` argument](#choosing-the-backend), a word of processor features, selects assembly, and in portable C otherwise. Use the assembly wherever it runs. The arithmetic code for one kind of multiplier, for instance IFMA, AVX2 or mulx on x86-64, is a *backend* (`field` in the code). The C code writes the operations as *programs*, lists of instructions free of data-dependent branches, for a bytecode interpreter that has 33 instructions (`machine` in the code). On some cores two of these instructions run a whole scalar multiplication as [a routine](MACHINE.md#routines).

For the ELF build with all backends and with [listed gaps](MACHINE.md#proofs), the results of the assembly, routines included, and its constant time and clearing on keys and nonces, are proved in a Lean [model of x86-64 and AArch64](../../proofs/README.md#the-processor-models). Compiled C depends on the compiler and is tested build by build.

The method, the speeds, the security claims and the obligations shared by every caller are in [the overview](README.md). [MACHINE.md](MACHINE.md) describes the bytecode programs and the assembly, which the C shares with our [Rust implementation](rust/README.md).

## Use

`make` compiles c/ and asm/ into build/libfastp.a. The example [sign.c](examples/sign.c) generates a key, signs, verifies, and demonstrates the precautions a program takes:

    make
    cc -Ic examples/sign.c build/libfastp.a

A program calls `fastp_init(&curve, &work, 384 or 521, fastp_cpu())` one time to build a curve structure, which contains the programs, the tables of G and the chosen backend. It then hands that structure to every call along with a work area, the scratch memory that the caller supplies.

| function | result |
|---|---|
| `fastp_public_key` | the public key of a private key |
| `fastp_ecdh` | the shared x-coordinate; takes a seed of 32 random bytes |
| `fastp_sign`, `fastp_verify` | an ECDSA signature for a given nonce and digest; its verification |
| `fastp_prepare_key`, `fastp_verify_prepared` | [per-key tables](../../writeup/08-verification.md#per-key-tables), computed once for a verification key; verification with them |
| `fastp_prepare_peer`, `fastp_ecdh_prepared` | [stored peer tables](../../writeup/04-variable-base.md#stored-peer-tables), secret comb tables of a peer's point, made once at a [random scale](../../writeup/04-variable-base.md#random-scale) (a common denominator of their points, derived from a seed); ECDH with them |
| `fastp_store_bypass` | allows or disables speculative store bypass for the calling thread (Linux and Android), and is the only call that touches the setting |

Integers are encoded big-endian in 48 or 66 bytes. A point is encoded as x then y, and a signature as r then s. Functions return 0 on success and 1 on failure. fastp.h documents the contract, including what a failed call leaves in its outputs and which buffers may overlap. Byte buffers must also not overlap `fastp_extra` or `fastp_room`, the structures of the [further calls](#further-calls).

### Choosing the backend

`fastp_init` selects [the backend](README.md#backends) according to `cpu`, a set of bits (listed in [fastp.h](c/fastp.h)) that it does not verify against the processor. Normally the caller passes the value returned by `fastp_cpu`. A caller may clear bits to force a different backend. Such a caller should leave `FASTP_DIT` and `FASTP_SB`, which are the bits for Arm's DIT mode and its speculation barrier `sb`, exactly as `fastp_cpu` reports them. If those two are the only bits remaining, the portable code is used, and a value of 0 selects the portable code without DIT.

`FASTP_TUNED` lets [routines](MACHINE.md#routines) run, and the other bits determine which ones. Without it the bytecode programs do all the work. Detection sets it on these cores:

- on x86-64, if they have FMA: cores with IFMA, Zen 2 and later AMD cores, and Skylake and Cascade Lake servers;
- on AArch64: Neoverse V1 and N3, V2 if the thread's SVE vectors have 128 bits, and Apple's cores with DIT.

A caller that forces another backend and leaves the bit set can get the routines meant for another kind of core. The routines for cores without IFMA do not follow [the rule on strided loads](MACHINE.md#granite-and-emerald-rapids), so on Granite and Emerald Rapids such a caller needs to keep `FASTP_SPACED` set, which bars these routines, or clear `FASTP_TUNED`. Following [the rule for the M2](MACHINE.md#apple-m2), a caller on Apple's cores that keeps `FASTP_A64`, the bit for the AArch64 assembly, also keeps `FASTP_PAIRS`, the bit that moves products to general registers.

Some systems need attention:

- On x86-64, `fastp_cpu` returns 0 in builds without assembly and under NetBSD, where signals [can corrupt the AVX registers](https://go.dev/issue/80285).
- It does not report `FASTP_IFMA` under macOS on x86-64, because in releases 10.15.6 to 12.1 signals [can corrupt the mask registers of AVX-512](https://go.dev/issue/49233).
- Key generation and signing on Zen 4, Zen 5 and Neoverse V1, V2 and N3, and verification on V2 (P-384) and N3 (P-521), [load part of their own machine code](MACHINE.md#routines) as data. Code is execute-only under OpenBSD, so there detection leaves `FASTP_TUNED` clear on cores with IFMA. A caller that supplies its own bits on such a system leaves `FASTP_TUNED` clear there and on AArch64.
- On AArch64 `fastp_cpu` queries only Linux, Android and Apple's operating systems, and returns 0 on other systems. There the caller supplies the bits for DIT and SB that the core has. It may supply the other bits, on Apple's cores as far as [the rule for the M2](MACHINE.md#apple-m2) allows.
- The bits that tune the ifma backend and select routines depend on the model of the core. On x86-64 the model is what CPUID reports, and a hypervisor may change it. The caller can then add such a bit (routines also need FMA), as [some of our timings on Granite Rapids](../../bench/results/SUMMARY.md#hosts-and-processes) did with `FASTP_SHORT`.

Two choices depend on the load, which detection cannot see. On Zen 2 and Zen 3 a busy sibling thread slows avx2 more than mulx, and clearing `FASTP_AVX2` selects mulx with its routines. On P-384, mulx with its routines was 1.2 to 1.7 times as fast while the sibling thread ran an empty loop in bash ([loaded.csv](../../bench/results/loaded.csv), run *sibling*) and 0.7 to 1.1 times as fast on an idle core ([small.csv](../../bench/results/small.csv), run *builds*), except in verification without tables (0.6 to 0.9) and in ECDH on Zen 2, where both run the same routine. On P-521, avx2 is still the faster of the two.

The second concerns Intel's cores with IFMA, and its bit is never detected. Ice Lake turns its 256-bit unit off within a millisecond without use, and only the caller knows whether its calls are that infrequent. `FASTP_NARROW` selects the backend ifma128, which has no instruction wider than 128 bits. On Ice Lake, a call in ifma128 takes 0.46 to 0.74 of the time that it takes in ifma after a sleep of 1 ms, and 0.46 to 0.78 of that time after 1 ms of scalar work, while frequent calls in ifma128 take 1.4 to 1.8 times as long as in ifma. When a copy of 1 KiB every 0.4 ms keeps the unit on, calls in ifma128 cost 1.4 to 1.8 times as much on P-384 and 0.5 to 0.6 times as much on P-521, counting the [drop in clock frequency](../../writeup/11-machine.md#frequency-levels) ([loaded.csv](../../bench/results/loaded.csv), run *narrow*, 1 ms between calls).

The bit also helps where calls slow the work around them: ECDH in ifma128 costs 0.7 to 0.8 times as much as in ifma among compression on Ice Lake, and 0.3 to 0.8 times as much among TLS records on Emerald Rapids ([calls among other loads](../../bench/clock/README.md#calls-among-other-loads)). On Emerald, Sapphire and Granite Rapids the bit is a trade that the caller has to measure. On Emerald Rapids it gains if ECDH or verification is called milliseconds apart under a load at which the clock falls, as it did in four of six loads. There, beside TLS records, at 4 ms between calls, an ECDH then costs the two threads together 71 µs on P-384 and about 130 µs on P-521, against about 300 and 530 µs without the bit and 271 and 315 µs in AWS-LC. Where the clock holds, the bit adds about 20 and 50 µs to an ECDH, and it adds 5 to 8 µs to key generation and signing back to back ([small.csv](../../bench/results/small.csv), run *builds*). On one busy host each, Sapphire and Granite Rapids also gain among TLS records at 4 ms, but at 1.7 ms calls on P-521 cost 0.94 to 1.2 times as much with the bit. Beside a loop of dash the bit adds up to 21 µs on P-384 and 48 µs on P-521 to an ECDH on Sapphire Rapids (under one of two such loads it saves 55 to 233 µs on P-521), and 41 to 81 µs on P-521 on Granite Rapids, where it saves up to 33 µs on P-384.

### Memory

All memory is supplied by the caller.

| | KiB | use |
|---|--:|---|
| curve structure | 321 | written by `fastp_init`, then only read, by any number of threads |
| work area | 70 | one call at a time |
| stack | under 21 (26 for a batch), with a routine up to 56 | 16 KiB of it are cleared after a call on secrets, and with a routine its frames as well |
| per-key tables | 220 | |
| stored peer tables | 81 | secret |
| programs of the further calls (`fastp_extra`) | 68 | written by `fastp_extend`, then only read |
| room for a batch (`fastp_room`) | 282 | one call of `fastp_check_claims` |

On the server cores listed in [the overview](README.md), `fastp_init` with the assembly needs between 0.2 ms (P-384, Zen 5) and 2.0 ms (P-521, Neoverse N1). Portable C needs as much as 6.3 ms ([appendix E](../../writeup/E-results.md#building-tables)).

### Stored curves, keys and peers

With no pointers in it, the curve structure can be made read-only, or compiled in with [tools/dump.c](tools/dump.c), which writes it for the host's `cpu` or for one that it is given. A stored curve is tied to its `cpu`. The caller checks that this value is what it would pass to `fastp_init` on the processor at hand, which in sign.c is the value of `fastp_cpu`. A test that the processor has the features is not enough, since the value must also have the bits that [a forced backend](#choosing-the-backend) has to keep. A version or build that lays out the structure differently refuses a stored curve, and the calls that run routines refuse it if the curve names routines other than those that its `cpu` gives. Per-key tables and stored peer tables work with curves built with the same `bits` (384 or 521), `cpu` and [method](#other-methods-and-layouts). They are refused under a curve of another backend or comb layout: like the curve, they carry a *stamp*, a word that ties them to both.

### Further calls

These calls are for protocols that give the verifier more than ECDSA does, and for callers with several inputs at once ([chapter 8](../../writeup/08-verification.md)). [public.h](c/public.h), a part of curve.c, implements them as bytecode programs, which run on every backend, add no assembly and call no routine (except where they fall back to `fastp_verify`). `fastp_extend` writes those programs once into a second structure, which must be protected from modification like the curve and is refused under another backend or layout. `fastp_check_point` needs none. What is proved of them is listed [below](#proofs). In the table, a speed above 1 means that the further call is the faster.

| function | method | speed over the ordinary call |
|---|---|---|
| `fastp_multiply`, `fastp_check_point` | ECDH with both coordinates; the test that a point lies on the curve | 1.0 of ECDH; 0.76 to 1.0 where ECDH has a routine |
| `fastp_public_keys8`, `fastp_sign8` | eight calls that share their inversions; if one fails, all fail; all digests have the same length, of at most 65 bytes | 0.76 to 1.33 for keys, 0.82 to 1.27 for signatures |
| `fastp_decompress` | [square roots](../../writeup/08-verification.md#point-decompression), 1, 4, 8 or 16 side by side | one root takes 0.11 to 0.49 of the time of a verification; among 16, a root is 1.2 to 2.0 times quicker on Cascade Lake, Neoverse V1 and, for P-521, N1, and 3 to 11 times quicker on the other cores |
| `fastp_multiples`, `fastp_verify_multiples` | 2, 3 or 6 [stored multiples of the key](../../writeup/08-verification.md#a-precomputed-multiple-of-the-key) as teeth of the [comb](../../writeup/05-fixed-base.md#signed-combs), the points whose signed sums fill its tables | 0.64 to 1.11, 0.71 to 1.25 and 0.98 to 2.0 of verification |
| `fastp_check_claim` | a *claim* [s]G = R + [h]A, as in Schnorr signatures, using [half-size scalars](../../writeup/08-verification.md#half-size-scalars), with three teeth for A and three for R | 0.64 to 1.10 of verification, with R given in full |
| `fastp_verify_even` | [the same for ECDSA](../../writeup/08-verification.md#half-size-scalars-for-ecdsa), after a square root that recovers R = [k]G from r, if R has an even y; otherwise `fastp_verify` gives the result, and the call takes 1.5 to 2.0 times as long | 0.48 to 0.95 of verification: the root costs more than the shorter chain saves |
| `fastp_check_claims` | [a batch](../../writeup/08-verification.md#batch-verification), in groups of up to 83 claims: one comb whose teeth are G, the keys and the R, and whose rows are added as affine points, with one inversion for about 90 sums | 2.9 to 4.8 of verification at 64 claims, 0.9 to 1.8 at four claims |

The ratios are for back-to-back calls on the thirteen server cores of [the overview](README.md#speed) ([ranges](../../bench/ablations/verification/ranges.txt); [bench_public.c](tools/bench_public.c) times the calls on one's own machine). Apart from `fastp_verify_even`, the speeds below 1 are those of cores on which the ordinary call has a routine.

If the teeth of a comb are not multiples of one point, an addition can fail. The common denominator of the sum is then zero, and the outcome is determined by a complete path: ordinary verification, or single checks for a batch. A sender can force that path. The slowest inputs found take 2.25 to 2.4 times the ordinary time of `fastp_check_claim`, up to 3.5 times that of `fastp_verify_even`, up to 5.9 times that of `fastp_verify_multiples` and up to 12 times that of a batch of 64 (see [chapter 8](../../writeup/08-verification.md#worst-case-inputs) for the other calls).

The lattice reduction behind the half-size scalars is not trusted, since one multiplication checks its result. The three calls on secrets (`fastp_multiply`, `fastp_public_keys8` and `fastp_sign8`) work on them in a single run of the interpreter, as ECDH and signing do.

### Other methods and layouts

`fastp_init_with` takes a method as an additional argument, so that the doublings, additions and layouts of chapters 2 to 6 can be run and compared. Results do not depend on it. If the method is not 0, no routine runs. `make check-methods` tests the methods for ECDH, follows secrets through ECDH under each method, and runs the vectors under ten pairs of a method and a layout. `check-combs` tests results and memory under the other layouts, but does not follow secrets there. The timing tests and the probes of prefetchers concern the default, while [the proofs](#proofs) partly cover the methods and layouts.

The low byte of the method selects how ECDH multiplies. The ten methods run on every backend as bytecode, and are slower than the default on every backend and core that was timed. The default either runs its doublings as single instructions (on most backends also its column steps R ← 2R + T), or runs all of [k]P as a routine. A method runs a *chain* (its doubling and addition as a list of instructions) and incurs the cost of each sum and product.

The methods use three layouts of [k]P, distinct from the five layouts of combs below. They are in [windows.c](c/windows.c): [one table](../../writeup/04-variable-base.md#single-table-windowed-method), [paired windows](../../writeup/04-variable-base.md#paired-windows) and four parts, a [run-time comb](../../writeup/04-variable-base.md#run-time-comb) with four bases. The file also contains the argument that no addition fails, except in one case of the method SPLIT below, where a doubling is selected. Each chain is assembled in [chains.txt](gen/chains/chains.txt) from files of the [formula catalogue](../../formulas/catalogue/), and [chains.go](gen/chains.go) turns the chains into the lists of instructions that C and Rust share.

The table gives the speed of ECDH relative to the default, for P-384 / P-521 (words: P-384 only), on Emerald Rapids (the first four backends) and Neoverse V2 ([methods.txt](../../bench/results/methods.txt), medians of twelve runs of [methods.c](tools/methods.c)). The default has a routine on P-521 in the column ifma and on P-384 in the column sve. The backends mulx, avx2, neon and words were timed without routines, and neon was timed without `FASTP_PAIRS`.

| `FASTP_MUL_` | layout | main formulas | portable | mulx | avx2 | ifma | neon | sve | words |
|---|---|---|---|---|---|---|---|---|---|
| SEVEN | one table | dbl-tangent-uvf-4m3s, madd-tangent-neg-7m4s | 0.84 / 0.85 | 0.75 / 0.72 | 0.26 / 0.28 | 0.20 / 0.19 | 0.75 / 0.74 | 0.58 / 0.61 | 0.64 |
| SEVEN_FIRST | one table | dbl-tangent-4m3s, madd-tangent-10m3s | 0.85 / 0.85 | 0.77 / 0.72 | 0.27 / 0.28 | 0.21 / 0.20 | 0.64 / 0.73 | 0.53 / 0.56 | 0.63 |
| EIGHT | one table | dbl-tangent-4m4s, madd-tangent-10m3s | 0.86 / 0.84 | 0.76 / 0.71 | 0.26 / 0.28 | 0.22 / 0.21 | 0.66 / 0.77 | 0.55 / 0.58 | 0.64 |
| SLOPE | one table | dbl2-slope-5m9s, madd-slope-9m6s | 0.67 / 0.74 | 0.62 / 0.64 | 0.22 / 0.23 | 0.14 / 0.14 | 0.64 / 0.60 | 0.45 / 0.46 | 0.54 |
| SIX | one table | dbl-six-2m6s, madd-six-squares-9m3s | 0.62 / 0.64 | 0.56 / 0.60 | 0.25 / 0.26 | 0.16 / 0.16 | 0.61 / 0.54 | 0.43 / 0.44 | 0.48 |
| PAIRED | paired windows | as SEVEN | 0.79 / 0.75 | 0.67 / 0.73 | 0.38 / 0.37 | 0.27 / 0.25 | 0.70 / 0.63 | 0.55 / 0.57 | 0.57 |
| TRIPLED | paired windows | dbl-line3-5m3s, madd-line-tripled-8m3s | 0.73 / 0.70 | 0.63 / 0.69 | 0.37 / 0.36 | 0.28 / 0.26 | 0.60 / 0.61 | 0.49 / 0.51 | 0.58 |
| NINE | paired windows | dbl-ahead-squares-2m6s, seam-scaled-9r2 | 0.68 / 0.70 | 0.61 / 0.66 | 0.30 / 0.32 | 0.20 / 0.19 | 0.60 / 0.61 | 0.44 / 0.45 | 0.53 |
| SPLIT | four parts, result selected | dbl-line-neg-5m3s, madd-line-neg-8m3s | 0.88 / 0.85 | 0.79 / 0.81 | 0.66 / 0.66 | 0.57 / 0.52 | 0.80 / 0.75 | 0.67 / 0.73 | 0.79 |
| ROUNDS | four parts | win16-add-13r4-sq6 | 0.81 / 0.81 | 0.73 / 0.78 | 0.62 / 0.61 | 0.44 / 0.40 | 0.74 / 0.69 | 0.60 / 0.63 | 0.76 |

The next byte specifies how the combs for key generation, signing and stored peer tables are laid out and how their columns are joined. On P-521, START also lets verification with per-key tables begin at 2P. By default, [layouts.c](c/layouts.c) uses, for each backend, a single layout chosen by timing. The default is not the fastest on every core: on Zen 2 and Zen 3, TOP computes [k]G on P-384 1.07 times as fast as the default, back to back ([small.csv](../../bench/results/small.csv), run *combs*).

| `FASTP_COMB_` | columns are joined by |
|---|---|
| START | column steps that begin [at 2P](../../writeup/06-exceptions.md#starting-from-2p) |
| EIGHT, TOP | column steps that begin at the top column, separated from the next by [an offset or spare bit positions](../../writeup/06-exceptions.md#final-combination-of-eight-lanes); EIGHT has eight columns, TOP four on P-384 and ten on P-521 |
| SUMS, FOURS | [doubling as two sums](../../writeup/03-addition.md#doubling-as-two-sums), over many tables or over four |

## What the caller does

Besides [the duties of every caller](README.md#what-the-caller-does):

- Clear the entire `fastp_peer` after use. Inside are its seed and tables from which the seed can be worked out, and a refused call to `fastp_prepare_peer` wipes the seed but leaves the tables untouched.
- Never reuse a seed for a second call. When `fastp_ecdh` or `fastp_multiply` returns, tables at the random scale can be left in the work area, and the seed can be recovered from them.
- Block signals around calls that handle secrets if the program has an alternate signal stack, or clear that stack after them. In any program, disable speculative store bypass on Granite and Emerald Rapids and on any other processor for which [the table of processors](README.md#what-the-caller-does) requires it. sign.c blocks signals and, on x86-64, calls `fastp_store_bypass(0)`. The setting is per thread and is inherited by the threads and programs that the thread starts, so the best place to make it is the start of the process.
- For the further calls, compute stored multiples yourself and protect them as you protect the key, because wrong ones let false signatures pass. For each claim, give `fastp_check_claims` 16 random bytes that are fresh, independent of the bytes for the other claims and unknown to the senders. A false claim then passes with probability at most 2^−128.
- If a call [reads its public inputs more than once](../../writeup/13-constant-time.md#inputs-and-global-state), keep them fixed until it returns. `fastp_decompress`, `fastp_verify_even`, `fastp_check_claim` and `fastp_check_claims` read again what they have checked, and `fastp_multiples` reads the key from its output for each multiple. When verification falls back from routines, per-key tables or stored multiples, it reads and checks its inputs again.
- With `FASTP_LANES` (the routines for Neoverse V1 and V2) and SVE2, fastp.h asks calling threads to keep a vector length of 128 bits, the length at which the routine in SVE2 is tested and timed. Its proof holds for [any length](../../writeup/A-lifting.md#vector-length-of-sve).
- Run [the checks](#tests), `make check` among them, for each compiler, target and set of flags.

## Building

Building the C calls for gcc or clang, a 64-bit target and optimisation. The code's use of `__int128` and GNU attributes rules out MSVC. On POWER, clang's `-faltivec-src-compat=xl` makes it fail to compile. On AArch64, the assembler of clang 14 rejects the SVE2 text. Use clang 15 or later, `-fno-integrated-as` or `-DFASTP_NO_SVE`.

The assembly is written for x86-64 and little-endian AArch64, in ELF or Mach-O. Apple's M2 and M4 ran the Mach-O code, but for x86-64 Mach-O is only assembled. On Windows and on all other targets the portable code runs.

| build | rule |
|---|---|
| `-ftrapv` | leave it out: under it gcc makes the portable inversion branch on secrets. The Makefile drops it from `CFLAGS` |
| `-fsplit-stack`, `-fsanitize=safe-stack` | do not set them. In [our test](../../writeup/arguments/builds/out/clearing.txt), calls can crash under the first, and under the second the portable C leaves behind bytes that depend on the key. The Makefile removes the first from `CFLAGS`, and the C refuses to compile under the second |
| `-fno-jump-tables` | set it, as the Makefile does, so that the portable interpreter makes no indirect jump while the register of the first argument points to a key |
| dynamic linking | link the program that calls this code in a shared object with `-Wl,-z,now`. Under lazy binding the loader saves registers on the stack at the first call of each external function. What it saves within a call is cleared (`make check-memory` runs with every call bound anew, under glibc), but the caller's registers that it saves on the way into a shared object may stay |
| cores with SVE but without SVE2 | compile for a target without SVE (not `-march=native`); on these cores Arm's list for DIT does not cover SVE |
| AArch64 with the guarded control stack (GCS) | the assembly object is not marked for it, so by default a program that links it is not marked either |
| `-DFASTP_NO_ASM` | portable code only; on x86-64 calls then lack the [64 stores of zero](#constant-time), a defence against stale words in the store queue, with which calls on keys and nonces otherwise open |
| `-DFASTP_NO_IFMA`, `_AVX2`, `_MULX`, `_ASM384`, `_ASM521` (x86-64), `_SVE` (AArch64) | remove parts of the assembly; `_AVX2` and `_MULX` do not remove the routines for cores without IFMA. Such builds lie [outside most theorems](../../SOUNDNESS.md#limits-for-the-c-and-rust-implementations), and on x86-64 the remaining code moves, so [the probe on Granite and Emerald Rapids](README.md#data-dependent-prefetchers) does not cover them |

## Speed

With the assembly, the times are those of [the overview](README.md#speed).

Measured back to back, the portable C spends from 1.3 to 5.5 times as long as the assembly on key generation, ECDH, signing and verification, with and without per-key tables, and from 0.9 (P-384, Cascade Lake) to 5.7 times as long on building stored peer tables ([small.csv](../../bench/results/small.csv), runs *builds* and *mac*; run *alone* for the tables). The gcc build of the portable C is slower than AWS-LC's assembly in the following cases:

- P-384 ECDH on the Neoverse cores and, by 2 to 7%, on Cascade Lake and Zen 2 to Zen 4 (on Zen 5 the two are level);
- P-521 ECDH on Cascade Lake and Neoverse N1;
- P-384 verification on the Neoverse cores.

On Neoverse V1, V2 and N3, portable ECDH on P-384 built by clang 18 takes little more than half the time of gcc's build, and on N1 it takes 0.83 of that time.

`make build/bench` builds a benchmark of this code alone, with a given nonce, and `build/bench 24` (a mask that leaves only DIT and SB set) measures the portable code. `build/methods` and `build/bench_public` time the other methods and the further calls.

## Secrets

With the assembly in the build, compiled C writes the bytecode programs and deals with public points, points at the random scale and the seed; the assembly reads keys, nonces and the digest in signing (C shifts a digest longer than 65 bytes on P-521, which counts as public). When the portable backend is used, compiled C carries out all the work.

### Constant time

The source contains no secret-dependent branch or address in the cases that [the constant-time theorems](#proofs) cover, yet a compiler can introduce them. The tests cover optimised builds from gcc 13 and clang 18. [Stored runs](../../bench/ct/README.md#taint-tracking) that track secrets through all backends on x86-64, and that track them under valgrind through builds by gcc 9 to 14 and clang 14 to 20 (15 to 20 on AArch64), reveal no such branch or address. Other compilers, levels and targets may produce branches on carries: at `-Og`, gcc 14 and 15 do so in the portable field for P-384, so build with `-O1` or higher.

Compilers move secrets with instructions absent from [the vendors' lists](README.md#security-claims): fmov and flag reads and writes on AArch64, and on x86-64 bswap and moves, logic and shuffles like movaps, orps and shufps. On AArch64, operations on secrets run with DIT set when `cpu` has the bit, even in the portable code, with the exception of reading the ECDH seed and writing the peer's tables.

As compiled code does not respect [the rules on loads](../../writeup/A-lifting.md#rules-on-loads), use the assembly on Zen 3 to Zen 5 and on Ice Lake. In x86-64 builds that include the assembly, and in no others, calls on keys and nonces begin with 64 stores of zero, meant as a defence against [stale words in the store queue](../../writeup/13-constant-time.md#loaded-words-on-zen-3-and-zen-4). [Our series do not show](../../bench/ct/README.md#long-series) their effect.

### Timing tests

The results with the assembly are those of [the overview](README.md#timing-tests).

The [timing tests](../../bench/ct/README.md#the-c-and-rust-implementations) exercise the portable backend in builds that also contain the assembly, and no C compiled without the assembly is timed. They compare classes of special secrets with random ones, and a pass holds down to a *limit*, the smallest delay in cycles that the test would have detected. The tests detect [small differences](../../bench/ct/README.md#confirmed-differences) in code from gcc, and the table lists them. The [long series](../../bench/ct/README.md#long-series) of key generation and signing on Zen 3 to Zen 5 compare random inputs with one another. Portable code from gcc passes these series on Zen 5, at limits of 0.17 to 0.42 cycle; the series did not test portable code from clang.

| core | finding |
|---|---|
| Ice Lake | key generation, signing and ECDH with stored peer tables on P-384 differ by 2 to 7 cycles for classes of digits in two runs; these calls pass when store bypass is disabled (SSBD), at limits of 1.8 to 2.6 |
| Zen 3 | under SSBD, random inputs differ in one of two long series by 0.8 cycle in key generation on P-384 and by 1.4 in signing on P-521; without SSBD the series pass, at limits of 0.34 to 0.59, and a scatter of 5 cycles in one run of key generation on P-384 is neither confirmed nor cleared (a longer run passes at a limit of 2.5); 13 of 1,792 [single processes](../../bench/ct/README.md#single-processes) vary, by 5 to 30 cycles |
| Zen 4 | on P-384 under SSBD, key generation and signing differ by 2 to 11 cycles for about thirty classes in two runs and for fewer in a third, and random inputs differ by 1.8 to 3.6 cycles in these calls and in ECDH with stored peer tables; without SSBD, the classes pass at limits of 2.6 to 3.4, and random keys differ by 0.4 cycle in one of two long series of key generation; 26 of 2,016 single processes vary, by 5 to 29 cycles |

### Data-dependent prefetchers

Loops of eight-byte loads at a constant stride, on which the [apparent prefetcher](MACHINE.md#granite-and-emerald-rapids) of Granite and Emerald Rapids acts, appear in the portable C and in part of the code that moves points at the random scale into tables.

The finding in the table comes from a probe rather than from timing and draws solely on code by gcc.

| core | finding of the probe |
|---|---|
| Granite Rapids, Emerald Rapids | without SSBD, a probe ([Granite](../../bench/ct/README.md#granite-rapids), [Emerald](../../bench/ct/README.md#emerald-rapids)) sees the untrained prefetcher follow words of keys or nonces as addresses in 12 and 19 of 1,344 runs and in 11 of 42 sweeps of the stack on each core, and, once other code on the core has trained it, sees it follow them in all eight kinds of call on both cores; under SSBD, it sees the prefetcher do so in none of 365,568 and 21,504 trained runs |

On [Apple's M2](MACHINE.md#apple-m2), words that the compiler spills can resemble addresses by chance.

Code that runs after a mispredicted indirect jump could also load from a key. The portable interpreter calls and jumps directly, so that a mispredicted indirect jump has no key as its first argument; `make check-steps` fails on any indirect call or jump, returns apart, that has one. Other indirect jumps remain: the call of the interpreter, where other registers point to the key and nonce; calls of the functions that write tables and pick entries; calls of `memset` and `memcpy`; and returns.

### Clearing

At the end of a call on secrets the assembly clears keys, nonces, digests and seeds from the work area, and it clears the registers that it uses and 16 KiB of stack, below the frames of a routine if one has run; tables that `fastp_ecdh` and `fastp_multiply` build at the random scale are not cleared, and a routine writes none there. Compiled C attempts the same without guarantees, and it can clear registers only when built with gcc 11, clang 15 or newer. Although [fastp.h](c/fastp.h) allows for words at the random scale on the stack after a signal, [the tests with signals](MACHINE.md#signals) find no such words.

| target | registers cleared by the portable C |
|---|---|
| x86-64 | yes; the upper halves of vector registers are cleared only in builds for AVX, and registers 16 to 31 and the masks are cleared only in builds for AVX-512. Other builds leave them as they are, with whatever the C library's `memcpy` put there. Clearing the x87 registers raises any unmasked x87 exception that is pending, so the caller leaves none pending |
| AArch64 | yes |
| other targets, gcc | those that `zero_call_used_regs` reaches; on MIPS, and on POWER before gcc 12 or without VSX, only the general ones |
| other targets, clang | none |

Compiled code on AArch64 may leave a word of a table or a seed in x18. Unless a build reserves the register, the C sets it to zero before each run of the interpreter (`fastp_clear_x18`, with gcc 11 or later and clang 15 or later), so that a signal during the clearing cannot save such a word. What no call clears is given in [MACHINE.md](MACHINE.md#clearing).

## Proofs

The same claims for C, Rust and Go stand side by side in [the overview](README.md#proofs).

There are two kinds of theorems on C. Some are statements about its text, read in this note's model of C, [a semantics in Lean](../../proofs/NistP/Edge/README.md). Others concern [the LLVM IR](../../proofs/NistP/Small/README.md#assumptions-in-the-ir-model) that clang 18 emits at one address layout, before optimisation but after some inlining and a few simplifying passes. For the C code around the assembly, the second kind comprises the main theorems on `fastp_init`, those on the two `prepare` functions, on `fastp_extend` and on cpu.c, the refusal of stored curves, keys and peers that carry any wrong [stamp](#stored-curves-keys-and-peers) or a wrong choice of routines, and timing and clearing (except where the model of C is named below).

In the theorems, a call of the assembly is modelled either by a *stand-in*, which for results has the properties proved of the call, or by a run of the processor model. In a *listed case*, the digest length, `cpu`, the *position* of the work area (its offset within a cache line), the overlap of output and inputs, and the *switches* (predefined macros) of a compiler and target are all fixed. A list of the theorems is in [SOUNDNESS.md](../../SOUNDNESS.md#c-and-rust-implementations), and the cases are detailed in [their README](../../proofs/NistP/Small/README.md#state).

The theorems are checked by Lean's kernel. A claim for every `cpu`, length or position is a family of theorems, and commands check that none of them is missing, or else we rely on the generators for this. Some matches of stand-in and assembly are [found by reading](../../proofs/NistP/Small/README.md#calls-of-the-assembly-from-compiled-code). The compiled code is tested. The compiler, the parsers, the *drivers*, which wrap the C and act as its caller, and the dumps of programs and tables are assumed correct, and a call of the assembly from compiled code is [assumed](../../SOUNDNESS.md#t11-interfaces-in-the-c-and-rust-implementations) to act as its stand-in or as a run of the model. In the drivers, the machine code that is loaded ahead of a routine for [k]G appears as zeros. Separate theorems around stand-ins show that the C as text under gcc's switches does not read that code and that, in clang's IR, what the four calls on secrets show and leave in memory beyond their results does not depend on it.

### Results of the main calls

The *six functions* are the ones on keys, signatures and stored tables: `public_key`, `ecdh`, `sign`, `verify`, `ecdh_prepared` and `verify_prepared`. For the C code around the assembly, the following results are proved:

- With a stand-in and the output apart from the inputs: `fastp_init`, the two `prepare` functions and the six functions, each on its own, for every digest length, position and `cpu` that selects the backend, with or without routines. Those read as text are read under gcc's switches and, in listed cases, under clang's switches. `fastp_init` with `FASTP_TUNED` is proved at one position for each value of the bits that choose routines. All this is for the build with all backends, and builds without IFMA, AVX2 or SVE have a few listed cases. The results for every digest length assume that a digest shorter than n is stored in an array the size of n.
- In listed cases: these results joined to the tables that `fastp_init` and the `prepare` functions write.
- Over the processor model: listed cases. With `FASTP_TUNED`, these are the six functions at 23 values of `cpu`, 18 of which `fastp_cpu` can return and 20 of which choose a routine on at least one curve, and `fastp_init` and the two `prepare` functions at one such value for each of the ten backends with routines.
- For every `cpu`: the choice of backend and, in the build with all backends, the choice of the kind of core whose routines run.
- `fastp_cpu` in its build for Linux; on x86-64, eleven samples cover most bits that depend on the core's vendor or model.
- What `fastp_store_bypass` requests of Linux, on four arguments.
- For the most part at a single position: the refusal of a curve, key or peer with any wrong stamp (the rest of the curve being right), and the refusal, by `public_key`, `ecdh`, `sign` and `verify`, of a curve that names routines other than those that its `cpu` gives. On such a curve `verify_prepared` answers correctly or fails.

For the portable C:

- The six functions, including the portable interpreter that runs the programs: in the x86-64 build without assembly, under gcc's switches, for every `cpu`, position and digest of at least the size of n, with the output apart from the inputs, and otherwise in listed cases. In a build with assembly, results are proved only for the four functions on secrets and `cpu` 0.
- `fastp_init` on zeroed storage, in one listed case per curve.
- For the two `prepare` functions, the runs of their bytecode programs; the functions as a whole are tested.
- The refusal of listed wrong stamps.

### Timing and clearing of the main calls

| | C around the assembly | portable C |
|---|---|---|
| constant time | with a stand-in and the output apart from the inputs, `public_key`, `sign`, `ecdh` and `ecdh_prepared` for any `cpu` and position, with and without routines, and for digests of up to 72 bytes (on P-521, digests over 65 bytes are treated as public) | in listed cases, as parsed for x86-64 without assembly and, for `cpu` 0, for x86-64 and AArch64 with it: the runs on secrets, `public_key`, `sign` on a digest of the size of n (on P-521 also of 64 bytes), `ecdh_prepared` with the peer G, with the list of backends cut to one |
| clearing | in the same cases, no key, nonce, digest or seed in the work area or in local objects, given that the interpreter clears its own memory; values derived from the random scale may stay | in listed cases, in the same builds, no key, nonce or digest in the work area |
| tested only | registers and spills | the seed, registers and stack |

The statements on timing and clearing in the IR compare calls that terminate and that agree in status, in public output and, where the statements hold for any `cpu` or are about further calls, in the earlier content of the output. Some statements require only the same status; they are stated for one `cpu` per backend and choice of routines (cores that run the same routines share one). Termination itself is shown for some of these calls, with the assembly replaced by a trivial interpreter.

Two more statements are made in the model of C. With the C read as text under gcc's switches and with a stand-in, constant time also holds for digests of any length and for any choice of routines; this statement covers calls that return, without `fastp_ecdh`, with tables of zeros and with the list of backends cut to one. With the seed taken as public, the work area depends on key, nonce and digest only through the status. This holds outside the interpreter's memory for every length, position and `cpu` that selects the backend (with a stand-in and the output apart from the inputs). On the processor model, it holds for all of the work area, for one position, for one `cpu` per backend and, with `FASTP_TUNED`, for 23 values, and for one or two digest lengths, with the output apart from the inputs and with addresses assumed independent of secrets.

The statements on timing and clearing depend on [facts established by reading](../../proofs/NistP/Small/README.md#scope-of-the-statements-on-timing-and-residual-data-in-the-ir). While `fastp_sign` is between its two calls of the interpreter, the digest remains in the work area. The 64 stores and the clearing of x18 are checked for their placement, not for their effect. The order in which tables at a random scale are written is covered by a test. The timing of the runs that build a peer's tables at the random scale, whether the tables are built for storage or for one call, is not covered by any theorem in C.

### Further calls and other methods

The further calls have [their own theorems](../../proofs/NistP/Small/README.md#further-calls). Around a stand-in, and for many lengths and counts at only one or two positions, their results are proved as follows:

- `fastp_extend`, `fastp_multiply`, `fastp_check_point`, `fastp_public_keys8`, `fastp_sign8` (digests of 32, 48 and 64 bytes), `fastp_multiples`, `fastp_verify_multiples` (listed lengths, right multiples) and `fastp_check_claim`: for every value of `cpu` that selects the backend.
- `fastp_verify_even` (one digest length each): for every such value of `cpu` without `FASTP_TUNED`, and on ifma128 also with it; for the other words with that bit the call is not stated.
- `fastp_decompress`: for every count below 2^56, with listed values of `cpu`.
- `fastp_check_claims`: the loops around the groups, not the call. Its specification lets a false claim pass for at most one in 2^128 of the random strings.

No theorem on these calls replaces the stand-in by the processor model, and on mulx for P-521 the stand-in is not joined to the assembly. Other lengths, overlaps and the portable C (of `fastp_check_claims` only the step on one group of four claims) are proved in listed cases. So are the timing and clearing of the three calls on secrets, except for the timing of `fastp_multiply` in the portable C.

Under each of the ten other methods, `fastp_ecdh` is proved in listed cases on mulx (P-384), ifma and neon around a stand-in (result, timing, and what it leaves outside the interpreter's memory; joined to the assembly on neon only) and in the portable C (result and what it leaves). `fastp_init_with` is the only other function with theorems under these methods. It is proved on mulx (P-384), and for three methods on neon (P-521), that `fastp_init_with` makes the whole curve; on the other backends named, the proof covers only the words before the tables, from zeroed storage.

Under the other layouts, key generation, signing and ECDH with stored peer tables are proved in listed cases around a stand-in on ifma and neon (joined to the assembly on ifma only), and in the portable C, but without timing: the proofs cover their results and what they leave, over the assembly outside the interpreter's memory. `fastp_init_with` and `fastp_prepare_peer` are proved to write the tables on ifma for P-384 and, if the runs of the assembly build them, on neon for P-521; elsewhere this is assumed. The stamps of all backends and layouts are proved to differ ([cases](../../proofs/NistP/Small/README.md#other-methods-and-layouts)).

## Assembly

[MACHINE.md](MACHINE.md) describes the assembly and its interface, [gen/README.md](gen/README.md) the generator and the unusual instructions.

## Tests

Every build should pass `make check`, and you should run it with both gcc and clang. `make check-steps` traces secrets through each instruction of the build on every backend of the host. `make check-taint` runs under [a valgrind built to follow flags](CHECKS.md#valgrind-for-check-taint) and looks for branches and addresses that depend on secrets in the portable C, in neon, words, mulx and avx2, and in their routines. [CHECKS.md](CHECKS.md) describes these and the other checks.

[The overview](README.md#tests) lists the tests of C, Rust and Go by kind.

## Reading order

| part | files, with lines |
|---|---|
| interface, bytecode interpreter | [fastp.h](c/fastp.h) 153, [machine.h](c/machine.h) 219 |
| programs | [comb.h](c/comb.h) 146, [formulas.c](c/formulas.c) 276, [comb.c](c/comb.c) 403, [layouts.c](c/layouts.c) 131, [curve.c](c/curve.c) 992, [routines.h](c/routines.h) 39 |
| portable interpreter | [words.h](c/words.h) 142, [machine.c](c/machine.c) 105, [p521.c](c/p521.c) 143, [p384.c](c/p384.c) 155, [modulus.c](c/modulus.c) 160, [cpu.c](c/cpu.c) 77 |
| tables of the backends in assembly | [ifma.c](c/ifma.c) 59, [avx2.c](c/avx2.c) 54, [neon.c](c/neon.c) 62 |
| further calls | [public.h](c/public.h) 1,116 |
| other methods for ECDH | [windows.c](c/windows.c) 266, [chains.h](c/chains.h) 318 (generated) |

The formulas are defined in formulas.c. comb.c assembles them into scalar multiplications, and curve.c builds the operations from these. layouts.c holds the layouts of the combs that are read under secrets, and routines.h lists the routines; `sets` in curve.c assigns them to cores. For the mulx backend, the functions that write tables and pick entries come from p384.c and p521.c (with words.h). The sve backend uses the ones in neon.c, and the words backend uses neon.c to write tables and p384.c to pick entries. Comments in the code cite the note's [chapters](../../writeup/), with their terms defined in [MACHINE.md](MACHINE.md#terms-used-in-the-code).

### Taking parts

| part | what to take |
|---|---|
| everything | c/ and asm/ |
| everything, portable | c/ with `-DFASTP_NO_ASM` |
| formulas | formulas.c with comb.h and the two headers it includes, over your own field arithmetic, as in [direct.c](examples/direct.c) |
| field arithmetic | p521.c or p384.c as far as the last include, with u128, UNROLL and opaque from machine.h |
| inversion, arithmetic modulo n | modulus.c, with those three and SLOT, and the numbers of limbs and of passes (batches of divsteps in the inversion) from `fastp_init` |

You provide `fastp_mul_vec`, `fastp_linear`, `fastp_mov` and `fastp_take` for the formulas, together with a `fastp_chords` that returns 0 and an empty `fastp_chord`. `fastp_linear` handles the bytecode instructions for sums without a carry like the ordinary ones, so PLUS is treated as ADD, and both MINUS and LESS are treated as SUB. The field elements numbered 0 and 1 hold zero and one, and an operand may be a sum of as many as seven terms. Each modulus occupies four slots of ten words. The caller writes its value into the first nine words, and `fastp_new_modulus` fills the rest. The tables, digits and sums in comb.c are unusable without the interpreter. The checks that the adopter is then left to perform are listed in [the integration guide](../../writeup/A-lifting.md#taking-parts-of-the-c-and-rust-implementations).
