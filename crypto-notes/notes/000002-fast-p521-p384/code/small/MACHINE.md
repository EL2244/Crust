# The bytecode interpreter and the shared assembly

Our [C and Rust implementations](README.md) of ECDH and ECDSA on P-384 and P-521 compute on secrets by writing *bytecode programs* for a small *bytecode interpreter*, called `machine` in the code, with 33 instructions. One call of the assembly shared by C and Rust, the *shared assembly*, runs such a program from start to finish. Below is what they have in common: the programs, the backends (the arithmetic code for each kind of multiplier), the routines that run a whole scalar multiplication on some cores, the interface to the assembly, and how the assembly deals with timing and residual data. [The overview](README.md) sets out the claims and the caller's tasks, [C.md](C.md) and [rust/README.md](rust/README.md) present the C and Rust interfaces, and [gen/README.md](gen/README.md) explains the program that emits the assembly. The interpreter plays no part in this note's [Go implementation](../../go/README.md).

In summary:

- The group law is written once, as programs free of data-dependent branches. Outside the programs, formulas recur in a few instructions, above all TWICE, which repeats a doubling, and STEP, which repeats the [column step](../../writeup/04-variable-base.md#one-sign-per-base) R ← 2R + T of a comb. They also recur in the [routines](#routines). Tests compare both the instructions and the routines with the programs. No program differs from one key, point or signature to another.
- In the assembly backends, everything done with a key or nonce happens in one assembly call, which contains no compiled code. The same call sets the processor mode and clears its secrets, within [limits](#clearing).
- The same kinds of programs run on thirteen assembly backends (eight for x86-64 and five for AArch64) and on two portable ones, when the backends for each curve are counted separately.
- The programs, the routines and the calls of the assembly carry [proofs in Lean](#proofs) relative to [a model](../../proofs/README.md#the-processor-models) of both instruction sets. These proofs are for one build, the ELF build with all backends. The countermeasures to data-dependent loads and prefetchers are justified largely by [measurement](#rules-on-loads-and-prefetchers).

## Bytecode programs

[formulas.c](c/formulas.c) states the formulas, [comb.c](c/comb.c) and [layouts.c](c/layouts.c) put them together into scalar multiplications, and [curve.c](c/curve.c) constructs the operations out of those. [public.h](c/public.h) adds [the further calls](C.md#further-calls), and [windows.c](c/windows.c) adds [other methods for ECDH](C.md#other-methods-and-layouts). None of these files computes with keys or nonces. Their output is bytecode programs for the interpreter, which is specified in [machine.h](c/machine.h). The Rust implementation's crate reproduces these files, and a test compares the hashes of its programs and tables with the corresponding hashes from the C.

Most programs are written into the *curve structure* once per curve; this structure also holds the tables of G. A program that builds tables to be kept (for G, for a key, or for a stored peer, meaning an ECDH peer whose [tables are kept](../../writeup/04-variable-base.md#stored-peer-tables) for later calls) runs while it is still being written. Compiled code moves points between the tables and the interpreter: public points, and points at a [random scale](../../writeup/04-variable-base.md#random-scale), a common denominator of their coordinates derived from a caller-supplied *seed* of 32 random bytes. To see the stored programs of the portable interpreter, run `make listing`. For example, signing on P-521 reads its secrets as follows (the listing gives code, count and the operands in use, with annotations; T0, N and RR are slots for numbers, of which N holds n and RR starts as the square of 2^576 modulo n; WMUL is the Montgomery product, which divides by 2^576):

    LOAD    66 T0 0        d
    CHECK    0 T0 N        0 < d < n
    WMUL     9 RR T0 N     d·2^576 mod n
    LOAD    66 T0 1        k

The portable code runs the programs through the portable interpreter ([words.h](c/words.h)), whereas the shared assembly is a loop made of one *instruction handler* (`unit` in the code) per instruction. Two steps run in separate, earlier calls rather than in the call on the key or nonce. Signing opens with a short call that reads the digest through a program derived from the digest's length. ECDH sets up the table of the peer's point beforehand, with compiled code copying the seed and the table. Where a routine multiplies, the earlier call only tests that the point is on the curve.

Every backend has the first 21 instructions of [machine.h](c/machine.h). Seven more are quicker forms of what those can do, five support the [routines](#routines), and three codes are unused.

| instructions | work | backends |
|---|---|---|
| TWICE | doublings in the [slope plane](../../writeup/02-doubling.md#the-slope-plane), a representation where each doubling needs two rounds of four multiplications | all |
| STEP | the column step R ← 2R + T [through a parabola](../../writeup/03-addition.md#addition-through-a-parabola), applied to successive columns of a comb | all in assembly |
| CHORD, CHORDBY | the end of a [level](../../writeup/03-addition.md#levels-and-trees) of additions | ifma, ifma128 |
| PLUS, MINUS, LESS | sums without a carry, where a multiplication follows | neon, sve (LESS on P-384 only) |

If a backend lacks one of them, the same work is written out in the first 21 instructions from formulas.c, which is also their reference (tests/formula_test.c). tests/program_test.c checks where the results of PLUS, MINUS and LESS are read.

When no routine runs, key generation, signing and ECDH with stored peer tables join the columns of their comb in one of three ways ([timings](../../writeup/E-results.md#other-methods)):

- The column steps begin at the top column, which [spare bit positions or an offset](../../writeup/06-exceptions.md#final-combination-of-eight-lanes) separate from the next. layouts.c chooses this way for the backends in assembly.
- The [doubling is done as two sums](../../writeup/03-addition.md#doubling-as-two-sums). layouts.c chooses this way for the portable backends.
- The steps begin [at 2P](../../writeup/06-exceptions.md#starting-from-2p). These calls do so only under another layout.

The steps also begin at 2P for a point seen once and in most of verification. With per-key tables on P-521, they begin at the top column.

### Exceptional cases

Although the addition formulas are incomplete, they cannot fail for nonzero multiples of a single point in the comb layouts used here. The argument appears in the comments above `shapes` in curve.c and at the top of layouts.c and windows.c (where one method selects a doubling for the one pair of scalars at which its last addition fails). Its conditions are checked by tests/program_test.c. `make check-layouts` passes the layouts of layouts.c that start at the top column or double by sums to the untrusted [Python version](../../writeup/06-exceptions.md#layout-files) of the layout checker, and [chapter 6](../../writeup/06-exceptions.md#c-rust-and-go-implementations) links the proof. If such an addition were nonetheless to fail in a sum, the call would return an error.

During verification, a multiple of the key can collide with a multiple of G. In that case the two multiples are computed separately and then added, with distinct cases for equal points, opposite points and a digest that is zero modulo n. After a collision, verification with per-key tables falls back to verification without them. The further calls that check signatures and claims (equations [s]G = R + [h]A) use other points as teeth of their combs, so an addition can fail in these calls as well. The scale of the sum is then zero, and the result is determined by ordinary verification or by single checks.

## Backends

A *backend* (`field` in the code) is an interpreter together with its representation of field elements. The backend is chosen at curve creation from the *CPU feature word*, a word of feature bits (listed in [fastp.h](c/fastp.h)), which normally comes from detection. Detection returns 0 [where it does not ask](C.md#choosing-the-backend), and 0 selects the portable backend without [DIT](#processor-modes), Arm's mode for data-independent timing. Selection takes the first row that the bits permit and that supports the curve. None of the backends uses floating-point arithmetic, but two [routines for public numbers](#verification-in-floating-point) do.

| backend | selected on | P-384 | P-521 | layout |
|---|---|---|---|---|
| ifma128 | as ifma, if the caller sets `FASTP_NARROW` | as ifma | as ifma | two elements side by side, no instruction wider than 128 bits |
| ifma | x86-64 with AVX-512 F, DQ, BW, VL, IFMA and VBMI2, except under macOS | 8 limbs of up to 48 bits | 11 of up to 48 | four elements side by side, or eight on some cores when eight products are independent; on Zen 5, TWICE and long runs of STEP hold four elements (two on P-521) in 512-bit registers |
| avx2 | AMD cores without IFMA | 16 limbs of 24 bits | 18 of 29 | four elements side by side |
| mulx | other x86-64 cores | 6 words | 9 limbs of 58 bits | products in general registers; on P-384 no instruction wider than 128 bits, on P-521 additions in vector registers |
| sve | AArch64 with SVE2 | 8 limbs of 48 bits | 9 of 58 | two products in lanes beside one in general registers (beside two in TWICE) |
| words | AArch64 with DIT, without SVE2 | 6 words | not used | two products in NEON beside two in general registers; TWICE works in 8 limbs of 48 bits |
| neon | other cases on AArch64 | 8 limbs of 48 bits, in pieces of 24 | 18 of 29 | on P-384, two products in lanes beside one in general registers; on P-521, one element across the lanes, with part of the products in general registers (more of them with DIT) |
| portable | everything else | 6 words | 9 limbs of 58 bits | |

All x86-64 backends require BMI1, BMI2, ADX and AVX2. The sve backend and the [routine](#routines) in SVE2 work in the low 128 bits of a register, regardless of the vector length. The routine is tested and timed only with vectors of 128 bits, and detection selects it only for that length. ifma128 is meant for infrequent calls on Ice Lake, which [powers its wide units down](../../writeup/11-machine.md#power-down-and-warm-up-of-wide-units) between them, and for later Intel cores [under some loads that lower their clock](C.md#choosing-the-backend), such as TLS records. Only the caller knows its call rate and load, so detection never sets the bit.

### Settings by core

Cores that were not measured receive the backend and settings chosen for their type. The choice is keyed to the model reported by CPUID (on AArch64 under Linux, MIDR), which a hypervisor [may change](../../bench/results/SUMMARY.md#hosts-and-processes). In ifma, the settings determine three things: where runs of eight products use 512-bit registers, whether the two inversions of signing, which run jointly, use 256 bits (Intel) or 512 bits (AMD), and where fences space out the multiplications to stop the clock of Intel's cores from dropping. On Intel's cores other than Ice Lake servers, those fences are placed in TWICE, at every doubling on P-384 and at every second doubling on P-521. In some calls on Sapphire, Emerald and Granite Rapids, these fences are also placed between further multiplications; on Emerald Rapids, these calls include verification with per-key tables. On Zen 5, TWICE and STEP in 512 bits start with a single fence. The positions of the fences were determined empirically and have to be determined afresh whenever these handlers change. [Chapter 11](../../writeup/11-machine.md#implementation) reports the settings and timings for each core.

The fences, including those [in routines](#routines), are [not always beneficial](../../bench/clock/README.md#fences). Their saving becomes visible only when the fall of the clock is taken into account. The table gives the cost of ECDH as detected, routines included, without the fences divided by its cost with them, for P-384 / P-521. On Granite Rapids the routine for P-521 has no fences.

| calls | Sapphire Rapids | Emerald Rapids | Granite Rapids |
|---|---|---|---|
| back to back | 0.90 / 0.91 | 0.97 / 1.02 | 0.94 / 1.00 |
| 3 ms of other work between calls, sibling thread idle | 2.45 / 1.85 | 0.99 / 1.34 | 0.96 / 1.01 |
| the same, with a loop of bash on the sibling thread | 1.93 / 0.96 | 1.48 / 0.99 | 1.41 / 1.00 |

With such a loop running, [another run](../../writeup/E-results.md#cold-and-spaced-calls) finds that on Sapphire Rapids the routine for [k]P on P-384 lowers the clock in some processes despite its fences: at 3 ms ECDH costs 64 to 93 µs, and 64 to 66 µs in the programs ([loaded.csv](../../bench/results/loaded.csv), run *sibling*). With the same loop running in dash, the clock of Emerald Rapids falls with fences and without them (run *sibling-dash*). On Emerald Rapids, the fences in [k]G on P-521 increase the cost of that call by 14% back to back. They are there so that the [k]P that follows in a handshake does not lower the clock.

Some falls of the clock remain. With one call every 1.7 or 4 ms [among ordinary work](../../bench/clock/README.md#calls-among-other-loads) on both threads of a core, the clock falls by up to 5% on Emerald Rapids, by up to 3% on Sapphire Rapids (7.5% under one load on a busy host) and by up to 2% on Granite Rapids. Beside a loop of bash, ECDH on P-521 on Granite Rapids [costs](../../bench/clock/README.md#fences) 500 thousand cycles with pauses of 3 ms between calls, compared with 257 thousand back to back. On Emerald Rapids such a fall can cost more than the call itself. Among TLS records on the first of two hosts, ECDH costs the calling thread 128 to 212 µs on P-384 and 169 to 304 µs on P-521. In AWS-LC it costs 254 to 279 µs on P-384 and 322 to 332 µs on P-521, and in ifma128 it costs 72 to 77 µs on P-384 and 128 to 134 µs on P-521. A sibling thread that makes no calls loses up to about 120 µs more on P-384 and up to about 230 µs more on P-521, and at 4 ms between calls this loss cancels the lead over AWS-LC. On a busy host each, the same cancels the lead on P-384 on Granite Rapids and only shrinks it on Sapphire Rapids. On Sapphire Rapids, under the load with which the clock falls by 7.5%, ECDH on P-521 is level with AWS-LC. On Ice Lake, when both threads compress data and make calls, a call costs up to 85 µs more than its median time on P-384 and up to 164 µs more on P-521. On P-384 this excess occurs with the [stored orders](gen/README.md#orders), which all cores share; in the generator's order it is at most 9 µs.

## Routines

On some cores, each of two instructions runs a whole scalar multiplication: BASE computes [k]G and TIMES computes [k]P. Each calls a *routine* ([routines.h](c/routines.h)) with its own representation, tables and formulas, emitted by [the generator](gen/README.md#routines) like the rest of the assembly. Key generation and signing use BASE, ECDH uses TIMES, and verification uses them only where TIMES has a routine (see below). Calls that use stored tables and the further calls use neither instruction, unless they fall back to verification.

The table lists the cores that run a routine (`sets` in curve.c). Other Intel cores with IFMA follow the row of Ice Lake, and later AMD cores follow the row of Zen 3, Zen 4 or Zen 5, depending on their features. Neoverse V2 counts only with vectors of 128 bits. The remaining cores, and those with IFMA under OpenBSD, run no routine ([detection](C.md#choosing-the-backend)).

| core | backend | P-384 | P-521 |
|---|---|---|---|
| Ice Lake | ifma | [k]G | |
| Sapphire Rapids | ifma | [k]G, [k]P | [k]G, [k]P |
| Emerald Rapids | ifma | | [k]G, [k]P |
| Granite Rapids | ifma | [k]G | [k]P |
| Zen 4 | ifma | [k]G | |
| Zen 5 | ifma | | [k]G |
| Skylake and Cascade Lake servers | mulx | [k]G, [k]P | [k]P |
| Zen 2 | avx2 | [k]P, verification | [k]P |
| Zen 3 | avx2 | verification | [k]P |
| Neoverse V1 | words, neon | | [k]G |
| Neoverse V2 | sve | [k]G, [k]P | [k]G |
| Neoverse N3 | sve | [k]G | [k]G, [k]P |
| Apple before M4 | words, neon | [k]G | |
| Apple from M4 on | words, neon | [k]G, [k]P | [k]G |

Each routine is [faster than the programs](../../writeup/E-results.md#routines-against-programs) back to back on every server and performance core that was timed, with the smallest gain for [k]P on P-384 on Zen 2, but it is not always faster when it runs from main memory. For the rows that cover several cores, Cascade Lake, M2 and M4 were timed. The rows for Apple hold under Apple's systems on both performance and efficiency cores, but the gains given are for the performance cores: on the efficiency cores of the M4, ECDH on P-384 takes 124 µs with the routine and 106 µs without it, and key generation on P-521 takes 30.0 and 29.4 µs ([small.csv](../../bench/results/small.csv), run *mac*).

Fourteen routines operate on secrets, and some of them are used on several cores.

| | P-384 | P-521 |
|---|---|---|
| [k]G with IFMA | [comb in four lanes](gen/comb384.go) | [comb in four lanes](gen/comb521.go); on Zen 5, [comb in eight lanes](gen/wide521.go) |
| [k]G in general registers (on AArch64 with NEON beside them) | comb of four tables, doubling as two sums: [x86-64](gen/base384x.go), [AArch64](gen/a64comb384.go) | the same method: [AArch64](gen/a64comb521.go) |
| [k]P in lanes | IFMA: [run-time comb](gen/split384.go) with four bases; SVE2: [windows of six bits](gen/svetimes.go) | [paired windows](../../writeup/04-variable-base.md#paired-windows): [IFMA](gen/paired521.go), [AVX2](gen/times521.go) |
| [k]P in general registers (on P-521 with vector sums beside them) | windows of six bits over one table: [x86-64](gen/times384x.go), [AArch64](gen/times384.go) | the same method: [x86-64](gen/times521x.go), [AArch64](gen/a64times.go) |

A routine receives a scalar from 1 to n − 1 (the scalar is 1 after a failed check) and, for TIMES, also a point in Jacobian coordinates. Its working memory is up to 29 KiB of stack, and the handler that calls it first touches this memory page by page. The programs and the interpreter handle everything else: range checks, scalars, the random scale of the peer's point, output, the processor mode and clearing. With IFMA, the instruction DIVIDE then [divides](../../writeup/07-inversion.md#division) modulo p in ECDH, and in signing PAIR also [inverts modulo n beside it](../../writeup/07-inversion.md#paired-inversions). Both are forms of INVERT, the inversion instruction. ASK prefetches their code.

The generator file of each routine argues, or checks over all signs ([signs.go](gen/signs.go)), that no addition meets an exceptional case. The run-time comb on P-384 has one such case: for a pair of scalars, k and n − k, the last addition meets equal points, and a doubling is selected in its place. tests/routine_test.c compares the routines with the portable code.

Programs do not name routines. For any one method, every curve structure of a backend holds the same programs, both those with routines and those without them. Among the structure's constants, the word CHOICE names the routines and the pages of stack to clear, and curve.c uses it to pick the program. No routine runs in ifma128. No routine runs in mulx or avx2 when `FASTP_SPACED` (the bit for the fences in doublings on Intel cores) is set, or in neon when `FASTP_PAIRS` (the bit that moves products to general registers) is not set. No routine runs under [another method or layout](C.md#other-methods-and-layouts), or when `FASTP_TUNED`, the bit that lets routines run, is absent from the CPU feature word.

If TIMES has a routine, or if [the routines in floating point](#verification-in-floating-point) are chosen, verification computes the two multiples and adds them. It uses the comb for G when BASE is missing, and also with IFMA on P-521 when running the two routines in a row would lower the clock. If the multiples are equal or opposite, or if the digest is zero modulo n, it continues as it would without routines.

Some measures concern only speed. Handlers and routines prefetch code and stack ahead of use. Zen 4, Zen 5 and Neoverse V1, V2 and N3 appear to drop prefetches of code that come in a long run, so on these cores BASE loads the first 10 to 57 KiB of its own text; it receives the address of that text instead of the tables. With IFMA on P-521, the routine for [k]G in four lanes has a fence after every sixteenth [step](gen/README.md#routines) of its straight code. Each such step is a product, a sum or the like, not a column step. The word PACE, which sets fences and widths for a call, switches on more fences. On Sapphire Rapids it switches them on in that routine and in both routines for [k]P. On Emerald Rapids it switches them on in that routine and, in smaller number, in [k]P on P-521.

### Verification in floating point

On Zen 2 and Zen 3, verification on P-384 finds both multiples [in doubles](gen/doubles.go) using FMA instructions, whose timing can depend on the operands. A dedicated interpreter, `fastp_run_open384`, runs these [two routines](gen/open384.go) on public numbers. Their digits index tables directly, and their stack is not cleared. `make check-reach` follows every jump and call of the x86-64 text and shows that no other entry reaches floating-point arithmetic.

## Processor modes

To guard against [operand-dependent timing](../../writeup/13-constant-time.md#mxcsr-dependent-timing) of vector products, the x86-64 assembly runs between fences with MXCSR = 0x1fbf. Whenever the CPU feature word has the matching bit, all AArch64 code that handles secrets, including the portable code, runs with PSTATE.DIT set; the exceptions are reading the ECDH seed and writing the peer's tables. Each setting is restored afterwards. The assembly's entry points carry landing pads for IBT and BTI, and on AArch64 the entry points and the routines sign their return addresses.

## Rules on loads and prefetchers

On some cores, timing or cache effects depend on secret words even when no branch or address does ([chapter 13](../../writeup/13-constant-time.md)). The x86-64 assembly obeys rules aimed at these effects, stated at the top of [x86.go](gen/x86.go); [a64.go](gen/a64.go) states the coding rules of the AArch64 assembly. Compiled code does not observe them. `make check-steps` tests the rule on loaded words for Zen 3 and Zen 4 (below) and the AArch64 rules, along the paths that it runs. The generator ([gnu.go](gen/gnu.go)) rejects plain loads, one form of strided load, and conditional moves from memory, since a conditional move that is not taken may skip its load. The measures against data-dependent prefetchers are tested but not proved.

### Ice Lake, Zen 3 and Zen 4

On Ice Lake, how long a [plain load](../../writeup/13-constant-time.md#avoiding-plain-loads) takes can depend on the word it reads. Every load into a general register, except a load of a constant relative to the instruction pointer, therefore either uses an index or is folded into the instruction that consumes the value. The rule is based on test loops: [a build without it](../../bench/ct/README.md#plain-loads-on-ice-lake) shows no difference, at limits from 0.5 cycle.

On Zen 3 and Zen 4, and also on Zen 5 in a build without the rule on loaded words, time can depend on a secret word that is never used as an address. We infer that a load receives [a stale word from the store queue](../../writeup/13-constant-time.md#loaded-words-on-zen-3-and-zen-4), such as the caller's copy of a key. A second form of the effect, from the cache, is not tested on this code. There are two measures. First, on x86-64, calls that handle keys and nonces begin by storing zero 64 times (`drain`, which in C runs only in builds with the assembly). Second, under the rule on loaded words, the assembly holds addresses and counts in registers, loads them through vector registers, or puts a fence after the load. Return addresses and the caller's loads of the pointers it passes are outside this rule; only the timing tests cover them.

Two timing tests, each run with and without speculative store bypass disabled (SSBD), find no difference. The first compares random keys in [long series](../../bench/ct/README.md#loaded-words-as-addresses-zen-3-and-zen-4) of key generation and signing, from C and from Rust, in whatever code detection selects, and it detects differences of the size of its limits half of the time. The second looks for differences specific to [one process](../../bench/ct/README.md#single-processes).

| core | limits of the long series, cycles | single processes | their limits, cycles |
|---|---|---|---|
| Zen 5 | 0.05 to 0.08 | 2,534 | 0.6 to 1 |
| Zen 4 | 0.06 to 0.12 | 3,136 | 0.8 to 1.8 |
| Zen 3 | 0.20 to 0.38 | 4,032 | 2.9 to 5.5 |
| Zen 2 | 0.17 to 0.23 | 1,800 | 2.4 to 3 |

These tests give no evidence that the stores of zero matter. With them removed, [none of 16 series](../../bench/ct/README.md#long-series) on each of Zen 2, Zen 3 and Zen 4 differs, and none of 5,132 single processes varies (at limits of up to 4.9, except in three series on Zen 2).

### Granite and Emerald Rapids

There are indications of a [data-dependent prefetcher](../../writeup/13-constant-time.md#granite-and-emerald-rapids) on Granite and Emerald Rapids. Disable speculative store bypass (SSBD) on these cores with `fastp_store_bypass(0)` (`store_bypass(false)` in Rust; [Linux and Android, per thread](README.md#what-the-caller-does)), as [examples/sign.c](examples/sign.c) does. The rule below is no substitute for doing so.

The rule, stated with its exceptions in x86.go, is that no loop in a handler reads secrets into general registers through eight-byte loads at a constant stride. The portable C and Rust do contain loops of this kind, and so does part of the compiled code that moves points at the random scale into tables. The routines for cores without IFMA do not follow the rule. Detection chooses them on these two cores only if a hypervisor reports a Skylake or Cascade Lake server, or an AMD core from Zen 2 on, without IFMA, and in that case the caller clears `FASTP_TUNED`. With IFMA, words of numbers are mostly moved into general registers from vector registers.

The prefetcher distinguishes loads by the low bits of their instruction addresses, so how well the rule works depends on where the handlers are placed. [shift.py](tools/shift.py) moves the returns, which are loads too, off the places used by loads of numbers in ifma and mulx, and `make check-gen` pins the x86-64 text. The measurements must be repeated after any change to that text, to the programs, or to the fences and widths chosen for these cores.

The rule is tested with [a probe](../../bench/ct/README.md#granite-rapids) that sets words of keys and nonces to address-like values and looks for loads from those addresses. We say that a word is *followed* if, after the call, the line at the address stored in the word is found in the cache. The probe runs with the prefetcher untrained (in ordinary runs and with the stack swept over 1 MiB) and after code running on the same core has trained the prefetcher. These cores run mulx when AVX-512 is hidden from the program.

| backend | untrained: runs with such a load | untrained: sweeps with such a load | trained: kinds of call with words followed | the same in longer runs |
|---|---|---|---|---|
| ifma | none of 6,528 on either core | none, with and without routines | none of 72 on either core | none of 72 on either core |
| mulx | none of 6,528 on either core | none | 22 (Granite) and 30 (Emerald) of 36 | 22 and 21 of 24 |
| avx2 | none of 6,528 on either core | none | none of 36 on either core | 15 and 16 of 24 |

A trained run counts if the line shows after more than a quarter of its 16 calls, or, for a longer run, after more than 2% of its 128 calls. In mulx the line shows after up to all 16 calls, and in the longer runs of avx2 it shows after at most 5.5% of the calls. Under SSBD the trained probe scores none of 557,056 runs and none of 52,224 longer runs on each core.

Deeper sweeps on Granite Rapids make more calls at fewer places of the stack. Without training they find one exception, whose cause has not been traced. When mulx is called from Rust on P-521, a word of d/2 or k/2 (a comb of the programs takes half the scalar) is followed, at one place in each, in 5 of 240 processes that sweep a range of 5 KiB, and in none of 96 under SSBD. The other deeper sweeps score none of 464 processes with mulx, none of 48 with avx2 and none of 456 with ifma.

The probe does not target the product r·d in signing or words of field elements. Its results do not apply to builds that omit backends, because omitting backends moves the handlers.

### Apple M2

The prefetcher of Apple's M2 disregards DIT. A probe tested ECDH on that core without stored peer tables, and detection assigns the same routines to all of Apple's cores before M4. ECDH and `fastp_multiply` hold the peer's points at a [random scale](../../writeup/04-variable-base.md#random-scale) derived from the caller's seed. The AArch64 assembly and the portable code also put a tag in bit 15 of each digit of the programs (a table index with its sign, held in 16 bits), and their inversion writes its limbs with every other bit flipped. The routine for [k]G on P-384 stores its lanes at an offset of four bytes. The routine for [k]P in general registers, chosen on M4 and later cores, flips alternate bits in the top words of products that it keeps.

These measures have limits. They are [defeated](../../bench/ct/README.md#apple-m2-and-m4) by a peer able to predict the seed. After a return from `fastp_multiply`, or from an ECDH call without stored peer tables, the work area (the scratch memory provided by the caller) can still hold tables at the random scale, and the seed can be recovered from them, so no seed may be used for more than one call. The scale also leaves an x-coordinate of zero visible, and a peer can induce such a coordinate.

Even words that no peer can choose can resemble addresses by chance, as can the compiler's spills from portable code. [A test](tests/field_test.c) fails if multiplications or column steps in the backend words, or in neon on P-521, leave such a word at one place much more often than chance explains; how often whole calls store one is not counted. The 48-bit limbs of sve and neon on P-384 can be shaped like addresses. The same is true of those in TWICE of the backend words, which doubles public points only, before the random scale enters. Of the routines on P-521, Apple's cores get the one for [k]G on M4 and later, and the one for [k]P on none of them. On the M2, detection picks neither routine for P-521, and for P-384 it picks words rather than sve or neon. A caller that passes its own CPU feature word on an Apple core has to set `FASTP_PAIRS`, and on cores before M4 it also has to leave `FASTP_WIDE` and `FASTP_LANES`, which select the routines of other cores, clear: of the assembly, the probe on the M2 covers only what detection selects.

## Clearing

As a call on secrets ends, the assembly clears the secrets in the work area, along with the scratch registers ([which ones](#proofs)) and 16 KiB of stack, a size chosen to hold a signal frame. After a routine it clears the routine's stack and at least 16 KiB below it, in whole pages. Compiled code makes a best-effort attempt at the same ([C](C.md), [Rust](rust/README.md)). The code clears each copy of the seed made during a call as it would clear a copy of a key, but not the copy kept with stored peer tables; compiled code makes these copies, so [tests](../../bench/ct/scan/README.md#signals-in-c-and-rust) decide for each build.

The clearing does not reach alternate signal stacks, larger signal frames (Arm's SME, systems other than Linux), deep signal handlers, calls abandoned by a long jump, or state saved by the kernel.

### Signals

When a signal is handled on an alternate stack, the registers are left on that stack, at least until the next signal arrives. Programs with such a stack block signals around their calls on secrets, as [examples/sign.c](examples/sign.c) does, or else clear the stack once those calls return. In glibc, setuid and setgid reach other threads through a signal that cannot be blocked and that uses that stack. The registers depend on a secret at [94 to 100% of the instructions](../../bench/ct/scan/README.md#signals-in-c-and-rust) sampled in key generation, signing, the calls for eight keys or signatures and ECDH with stored peer tables. The share is 35 to 54% in `fastp_multiply` and in ECDH without stored peer tables, or up to 100% when a routine runs, and in calls that build such tables it is 8 to 84%.

[Tests on Linux](../../bench/ct/scan/README.md#signals-in-c-and-rust) at sampled instructions (SVE at 128 bits) show that, on the call's own stack, at least 7 KiB of the cleared region is below a signal handler's frame that depends on a secret (on x86-64 this was measured solely in signing on P-521). In threads that have used AMX the figure is 1.7 KiB, or 2.8 KiB with the assembly; in builds by rustc 1.89 the corresponding figures are 1.6 KiB and 2.6 KiB.

Except for public results, these tests find no word left on the stack that depends on a key, nonce, digest or seed. On AArch64, compiled code may leave a word of a table or of a seed in x18. The assembly does not touch x18, and a signal during the clearing would save it beneath the cleared region. In [most builds](#assembly-interface), C and Rust therefore zero x18 before each run.

## Proofs

The programs of key generation, ECDH, signing and verification are proved to satisfy the specification for all thirteen backends in assembly, with and without routines, and the calls of the assembly on them are all proved correct. The proofs include refusals and inconclusive cases, in which verification's joint sum gives no verdict and [the separate computation](#exceptional-cases) supplies one. Each [routine](../../proofs/NistP/Routines/README.md) has its own theorem, which is joined to these calls. [SOUNDNESS.md](../../SOUNDNESS.md#c-and-rust-implementations) states the claims in full.

The theorems ([NistP.Small](../../proofs/NistP/Small/README.md)) rely on Lean's three standard axioms, with every check evaluated by Lean's kernel. They hold in the model of x86-64 and AArch64 from [note 000015](../../../000015-processor-model/README.md), a model that covers the vector extensions and is trusted and tested. Results, accesses and most of the clearing are [carried over](../../proofs/sail/README.md) to the assembled bytes on two public Sail models, with patches applied and under [assumptions on the system](../../proofs/sail/README.md#what-is-trusted). Timing and [other listed points](../../proofs/sail/README.md#what-is-not-proved) are not carried over.

The theorems are about the ELF build that includes all backends, assembled with GNU as. Their scope is the programs and the tables of G as dumped after `fastp_init`, the dumped programs that write combs, and the short programs that read a digest or only clear, which are written out in Lean. Trusted programs produce those dumps and split them into words for Lean's kernel to read. A trusted script translates the assembly text into the model's input form and also compares the bytes.

| | x86-64 | AArch64 |
|---|---|---|
| result, memory, calling convention | each call; in ifma and ifma128 for listed values of PACE | each call; SVE2, including the routine, for any vector length (the model's bits above 128 are tested only at 256, and at 256 SVE2 is tested only under qemu; the routine runs in tests only at 128) |
| constant time | calls on secrets, for the same values of PACE in this row and the rows below; no conditional move reads memory, and no entry reaches an FMA instruction unless it is `fastp_run_open384` | calls on secrets |
| modes and rules | fences and the rule on loads, for addresses but not jumps, returns or prefetches, and only in the calls on keys and nonces, with and without routines; the caller is a stub (a short function that stands for it), the word CPU (which holds the CPU feature word) takes one value per backend and PACE takes listed values | the order of the DIT operations, with the output apart from the inputs, that is, not overlapping them; not BTI, pointer authentication or the effect of the barriers |
| clearing after calls on keys and nonces | what the call is given or writes in the interpreter's memory, 16 KiB of stack below the assembly's own stack frame, or below all that a routine uses, and the registers that a call need not keep (zmm16 to zmm31 and the mask registers in ifma and ifma128 only) | the same, not counting x18 and the predicate registers of SVE; with the output apart from the inputs, the frame is zero too, with the exception of the caller's saved registers |
| the call that reads the digest | leaves it in one slot (ten words of memory) only | leaves it only in one slot and in registers that a call need not keep, which the call after it clears in signing (the compiled code between the two is not covered) |
| the call in floating point | memory for any words; the result for a point on the curve and scalars from 1 to n − 1; only zeros and normal numbers occur; no statement concerns time or clearing | none |

The further calls and the other methods and layouts have fewer statements.

- *Further calls.* Their programs are dumped after `fastp_extend`, and their runs are [proved alike](../../proofs/NistP/Small/README.md#further-calls), except on mulx for P-521, where they are tested: results and memory, and constant time and clearing for the three on secrets (`fastp_multiply` and the calls for eight keys or signatures). The proofs do not extend to the fences, the rule on loads, what the run on eight digests (written out in Lean) leaves in registers and on the stack and, on AArch64, the frame and the return address.
- *Other methods.* With the same exceptions, the two programs that another method changes, dumped after `fastp_init_with`, are proved on the backends for AArch64. Constant time and clearing are proved for the program of ECDH but not for the program of its tables.
- *Other layouts.* With the same exceptions, the programs of key generation, signing and ECDH with stored peer tables are proved on ifma; on the other backends their results and memory are tested ([cases](../../proofs/NistP/Small/README.md#other-methods-and-layouts)).

For other methods on neon and words, clearing and the order of DIT are stated only for the text whose SVE instructions have been changed to traps.

Some properties are only tested or checked, or are proved in part.

- It has been [tested](#signals), without proof, that 16 KiB suffices for Linux's signal frame.
- On x86-64, in the further calls and under other layouts, the stack is proved clear to the depth that the program's last word names; that this depth is 16 KiB is read from the dumps.
- The model does not observe the operands of floating-point arithmetic. For FMA it is proved that no x86-64 entry for secrets reaches any such arithmetic. For a list of forms that includes all those in the text, `make check-reach` checks the same (the AArch64 text has none).
- The theorems, together with a lint on the C and the Rust, cover where the calls of `drain` and the clearing of x18 are placed. They do not cover the effect of either, except in [the Rust implementation's inline assembly](../../proofs/NistP/Small/A64/Inline.lean) that clears registers on AArch64. Tests check that x18 is zero when the assembly is entered and after a call.
- Tests cover the order in which tables at a random scale are written. For the runs that build a peer's tables at the random scale, the only timing proof is for ecdh in the portable Rust.

Any call into the assembly from compiled code is trusted to be [a run of the model](../../proofs/NistP/Small/Across/Fitting.lean) on memory holding the caller's objects, aligned and with space on the stack. Where [a stand-in](../../proofs/NistP/Small/README.md#what-is-trusted) (a function that has the properties proved for the call) is still in place, the call is also trusted to behave like the stand-in. For C that has no stand-in, it is further assumed that calls given the same words have the same addresses, that all calls have the same MXCSR and, for clearing, that the addresses of a call on secrets do not depend on them. The model separates code from memory, so it is trusted that BASE can read the text.

The model agrees with [Sapphire Rapids](../../proofs/NistP/Small/X86/model.txt) and [qemu](../../proofs/NistP/Small/A64/model.txt) on the instruction forms that this code uses, except where it faults more readily. The comparison excludes the traps `int3` and `ud2`, for which the model has no semantics. On AArch64 it also excludes bti, brk, sb, `adr` (run as `adrp` and `add`), the accesses to DIT, and `paciasp` and `autiasp`. [tools-linked](../../proofs/tools-linked/README.md) compares the model with more cores. This comparison includes step-by-step runs through every call of the assembly that [a test program](../../proofs/tools-linked/drive.c) makes from C, except that only one in 32 of the calls that build tables or prepare a test is followed.

Pointer authentication is not modelled. The theorems in this model treat `paciasp` and `autiasp` as `nop`. The theorems against Sail also cover, under premises, [the signed return addresses](../../proofs/sail/README.md#signed-return-addresses) of the interpreter and the routines, but not under other layouts. The step-by-step runs disable the keys of pointer authentication, or else let the processor determine x30 at these two instructions. The proofs establish, for each call except those of the further calls, other methods and layouts, that the call [reaches the place of the interpreter's `autiasp`](../../proofs/NistP/Small/A64/Cleared.lean) holding the return address and stack pointer it had on entry. The [same is proved](../../proofs/NistP/Small/RoutineA64/Returns.lean) of each routine and its own pair of instructions.

## Assembly interface

The shared assembly exposes a function for every backend and curve (`fastp_run_ifma384` and so on), and each of these functions takes the arguments `(program, memory, tables, in0, in1, out)`. The function `fastp_run_open384`, which is for public numbers, takes the same arguments. The symbols `fastp_text384` and `fastp_text521`, together with one symbol for the end of each, mark the text that BASE loads. The last column points to the [theorems](../../proofs/NistP/Small/README.md#state) `X86.secret_*`, `public_*`, `digests_*`, `writers_*`, `A64.runs*` and `written*`, and, with routines, to `X86.*.joined` and `A64.Routed.*.kept`.

| | assumption or guarantee | in the theorems |
|---|---|---|
| ABI | System V or AAPCS64 at entry and return; in between, rbp, and x29 within routines, hold data that includes secrets, so profilers and signal handlers must not walk frame pointers there; it calls nothing outside itself, keeps no pointer or state and does not unwind | Call.opens, Call.returns; no proof for unwinding |
| features | the processor supports the features in the CPU feature word; on x86-64, `FASTP_TUNED` needs FMA | Cpu.fields on x86-64 (PREFETCHW with IFMA is not detected), Cpu.cpu_fused; A64.runs384, runs521 and runs384w for neon and words on the program without SVE instructions; A64.machine_everywhere (no other extension, according to our list of forms); A64.offered\* for DIT and `sb` by the bits of MODE, a public word defined in [machine.h](c/machine.h) (output apart from the inputs) |
| registers | callee-saved registers, MXCSR and DIT are restored; x18 is left untouched (1) | Call.returns; A64 keeps, machine_spares |
| reads | the program as far as END, the tables and input bytes that it names, the memory, its constants and its stack; for BASE, the KiB of text that CHOICE names, starting at `tables` | Valid over Call.regions; the text that BASE loads is a region that may hold any words and is taken to be readable; its size by a script, on AArch64 also `loads_ahead` |
| writes | the memory, the output bytes named by the program, its stack; nothing else | the same |
| program | produced by curve.c with public.h, or by their counterparts in Rust, and not modified since; the interpreter does not check operands | a premise, each program a case (2) |
| words CPU, MODE, PACE, CHOICE ([machine.h](c/machine.h)) | public; on x86-64, PACE, which sets fences, widths and the code to prefetch, is below 512; curve creation derives CHOICE from the CPU feature word, the curve and the method; on AArch64, MODE has no bits other than DIT, SB and PAIRS (more products in general registers) | a premise; outside `strict*` and `alone*` (4), CPU may hold any value, PACE may hold any value except in ifma and ifma128 (listed values), and CHOICE may hold any value in programs that do not read it |
| aliasing | the memory is aligned on a cache line, overlaps no other argument and is shared with nothing outside the call; the output overlaps neither program nor tables (3) | a premise, except that on secrets the output may overlap the inputs (SecretOver, A64 Keeps) |
| stack | under 17 KiB, or the stack of the routine ([routines.h](c/routines.h)) and up to 21 KiB more (with the compiled code, under 56 KiB), touched from the top down with no page skipped; with IFMA, INVERT (the inversion instruction), DIVIDE and PAIR prefetch lines up to 21 KiB down | Call.regions, Call.wipes, with routines `room`; pages: `strict*`, `alone*` (4), and, ahead of routines on AArch64, `routines_probed` (a check on the text) |

1. If a build does not reserve x18, the caller zeroes it before each run. For C this holds with gcc 11 or later and with clang 15 or later. For Rust it holds on Linux (not Android or OpenHarmony), FreeBSD, NetBSD, OpenBSD and bare metal when the feature `fixed-x18` is not enabled.
2. It is proved that init writes the programs. In C, this is proved for the code after lowering by clang 18, around a stand-in (`Init.*.Any.init*` with `Init.heads` and `heads_tuned`), for every CPU feature word that selects the backend (with `FASTP_TUNED`, at one position of the work area within its cache line). In Rust, it is proved through Aeneas for every such word, if each call of the assembly is a run of the model (`crate_x86`, `crate_a64`), and in rustc's IR, around a stand-in and against a recorded copy, for every such word as well, at one position (`Rust.*.any_new*`).
3. C lets inputs overlap the output because inputs are read before the output is written; the exception is `fastp_decompress`. Where the addresses coincide, this is proved in the cases named, on the source text rather than the compiled code. A partial overlap is tested for signing and ECDH. Rust passes memory and output as `&mut` and every other argument as `&`.
4. For key generation, ECDH and signing on x86-64, under the default method and layout, with and without routines, with a stub as the caller, with one value of the CPU word per backend and listed values of PACE; in the remaining cases, by inspection.

## Terms used in the code

| term | meaning |
|---|---|
| comb, tooth, column | for k, a comb of the programs gives [2k]P: 2k − n is written as a sum of ±2^i and, in some layouts, a term for the start 2P or an offset; bit position i = columns·tooth + column. Routines give [k]P, mostly from whichever of k and n − k is odd |
| digit | the index of a table entry and its sign; in the programs a digit has 16 bits |
| table, shape | the signed sums of a group of teeth, with the top tooth positive; the layout of a comb, specified by its numbers of columns and tables |
| kept, once | a comb stored across calls (for G, a key or a peer); the run-time comb of a point used in one call |
| over F | at scale F, i.e. a point stored as (x·F², 2y·F³) |
| factor, blind | 2^256 plus the seed, if there is one, which makes the scale random; to put tables over it |
| level | additions, independent of one another, with one new scale for each group of them |
| step, join | the column step R ← 2R + T for a column T; the steps for all columns |
| chord | the addition of two points by the line through them |
| window | adjacent bits of a scalar |
| method, chain | another way to multiply in ECDH or to lay out a comb; its doubling and addition as a list of instructions (in gen/chain.go, chain384.go and chain521.go, a loop of TWICE or STEP in 512 bits) |
| routine, set | the code for a whole scalar multiplication; the routines for one kind of core, or, in the combs of gen/, a group of teeth with one table |
| open | for public numbers, in floating point (although gen/open521.go writes field arithmetic for secrets) |
| leaf | an entry of a comb in each lane; in the routines without IFMA, a small piece of code that a routine calls |
| line, turn, job | in routines without IFMA: one line of a formula; a call of a leaf, for a product with a sum beside it; a part of the work of a line |
| plane | the slope plane: the state in which points are doubled in two rounds of four multiplications |
| product, round | a multiplication, of elements or of limbs; mutually independent multiplications |
| slot, element, vec | ten words, for a number of nine and a spare one; a field element; consecutive elements |
| frame | allocates elements while a program is being written; in gen/, a stack frame |
| weight | how many uncarried terms an element holds |
| fresh, loose | the range of a limb as a multiplication or a sum leaves it; its range in any element |
| field, unit | a backend, that is, an interpreter together with its representation of elements; an instruction handler, the code for one instruction, or, for a limb of w bits, the value 2^w |
| planes, lanes | limb k of all elements, kept contiguous (in avx2, two limbs to a word); the places in a vector register, for elements side by side or, in neon and in mulx on P-521, for limbs of one element |
| row, pad | an element with its limbs across the lanes, or, in the combs of gen/, the entries looked up for a column; a lane without a limb |
| pass, group, veil | in an inversion: a batch of divsteps, an inner batch, the alternating-bit mask (also used on products that gen/full384.go keeps) |
| cut, raise | a level of Karatsuba, or the truncation of a sum to a limb; a bias on limbs, or in gen/twosums.go a left shift of a factor |
| pace | the fences and widths with which the IFMA handlers run; PACE also marks the first run of a call, which prefetches the x86-64 code, what it leaves out, and two inversions that run as one |
| pick, stamp | a variable-time table lookup for public digits; the word that ties a stored curve, key or peer to its backend and layout |
| extra, claim, room | the programs of the further calls; a statement [s]G = R + [h]A; the memory of a batch |
| piece, order | straight code between labels; the sequence of its instructions |
