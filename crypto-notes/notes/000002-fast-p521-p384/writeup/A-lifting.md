# A. Integration guide

This appendix is meant for readers who integrate the code or the techniques of [this note](../README.md), on fast constant-time P-384 and P-521, into another library. A library may link complete functions, take parts of the code, or adopt only formulas and digit recodings within the arithmetic that it implements. The less code it reuses, the more of the checking falls to it.

- The [C and Rust implementations](../code/small/README.md) process keys and nonces in assembly that they share, and the caller is responsible for random bytes, encodings and memory. The [Go implementation](../go/README.md) provides the same method in Go, as a replacement for calls to the standard library ([choosing an implementation](#choosing-an-implementation)).
- Each adopter has [duties](#caller-responsibilities), among them nonces (outside Go), the integrity of stored tables, tests of every compiled build, and [settings on some processors](#processors).
- The widest vector code need not be the cheapest once calls are spaced apart: on Ice Lake, 256-bit code then costs up to 2.3 times as much as 128-bit code. On that core, a caller of the C or Rust implementation whose calls are infrequent, or whose call rate is unknown, requests arithmetic that is restricted to 128-bit registers ([register width and call rate](#register-width-and-call-rate)).
- The [techniques](#techniques-and-their-assumptions) can be reimplemented individually. Most formulas, the recodings and the inversion also apply to [other curves of prime order](#another-curve-or-processor), once what depends on $a$, the order and the size is redone. The [rules on loads](#rules-on-loads) apply to other constant-time x86-64 assembly.

The theorems linked here are marked Lean, which means that Lean's kernel accepts them with no axioms beyond the standard ones. Theorems about code hold relative to the model of the processor ([note 000015](../../000015-processor-model/README.md)) and the model of the source text that [SOUNDNESS.md](../SOUNDNESS.md) describes. That page also states the limits for [the C and Rust implementations](../SOUNDNESS.md#limits-for-the-c-and-rust-implementations) and for [the Go implementation](../SOUNDNESS.md#limits-for-the-go-implementation).

The first two sections are relevant to every adopter. The remaining sections are reference material on [the C and Rust implementations](#the-c-and-rust-implementations), [the Go implementation](#the-go-implementation), the [techniques](#techniques-and-their-assumptions), the [designs](#designs-of-the-operations) of the operations and the checks to repeat after [changing a parameter](#changing-parameters). Terms are explained in the [glossary](F-glossary.md). Commands for the C and Rust implementations are run from `code/small/`.

## Choosing an implementation

The three implementations cover key generation, ECDH and ECDSA on both curves, which together form the *main calls*. They have one method in common, a [signed comb](#design-of-the-c-and-rust-implementations) (the *shared method*). All three can precompute per-key tables (multiples of a verification key that speed up later verifications under that key) and stored peer tables, which do the same for a recurring ECDH peer.

- *The C and Rust implementations* write the group law once, as programs for a small bytecode interpreter, and run those programs in the *shared assembly*. The shared assembly has a [*backend*](../code/small/MACHINE.md#backends) (arithmetic for one kind of multiplier) for IFMA (the 52-bit multiply-add of AVX-512), AVX2, `mulx`, NEON and SVE2; the text names backends in lower case, such as ifma, avx2, mulx, neon and sve. [*Routines*](#design-of-the-routines) in that assembly take over whole scalar multiplications on fourteen kinds of core. The C and Rust implementations also offer [*further calls*](../code/small/C.md#further-calls), including $[k]P$ with both coordinates, decompression and batch verification. For comparison, they provide [*other methods and layouts*](../code/small/C.md#other-methods-and-layouts).
- *The Go implementation* shares the formulas, the comb and most of the field arithmetic with them. Its group law is written in Go, and its assembly is split into parts that the Go code calls and tests against references.

Without stored tables and with calls back to back on thirteen server cores, the Go implementation takes 1.03 to 2.1 times as long as the C implementation ([by core](E-results.md#the-go-implementation)). [Appendix E](E-results.md#comparison-with-other-libraries) reports timings of all three.

| | [C and Rust implementations](../code/small/README.md) | [Go implementation](../go/README.md) |
|---|---|---|
| size | 5,000 lines of C, a port to Rust, and about 212,000 lines of assembly, counting the tables, emitted by a generator of 34,400 lines | 4,700 lines of Go, 21,300 lines of assembly, nearly all emitted by 6,150 lines of generators |
| per-key tables for verification | 96 to 220 KiB, in storage of 220 KiB | [192 to 440 KiB](arguments/small-comb/out/counts.txt) |
| stored peer tables for ECDH | 36 to 81 KiB, in storage of 81 KiB | 32 to 104 KiB |
| $[k]P$ with $y$, decompression, batches | further calls | no |
| tables of $G$ | built at start-up or compiled in; constants in the routines | built on the first call |
| nonces, seeds, encodings, memory | from the caller | handled by the package |

The choice can also turn on how the implementations behave.

- Where the assembly runs, C and Rust do all work on a key or nonce in one call of the assembly, and this call sets the processor mode and clears its secrets. In Go, keys, nonces and digits pass [through compiled code](#the-go-implementation).
- All three treat input points as public. A peer's point can steer a data-dependent prefetcher on [Apple's M2](#apple-m2) and in this way expose ECDH under a long-lived key; all three guard against this by blinding the peer's point.
- Calls spaced far apart make wide vector code more expensive. All three choose their arithmetic according to the processor. C and Rust also let the caller [ask for narrow registers](#register-width-and-call-rate).

For each technique, the text states where it runs, using [one of seven terms](01-problem.md#implementations): main calls, routine, further call, other method or layout, experiment (a program that runs a whole operation), test kernel (just one product, step or formula), or count only.

<details><summary>Techniques by layer, and where they run</summary>

The chapter linked in the first column of each row explains its entries. Unless a cell says otherwise, the main calls are those of C, Rust and Go.

| layer | main calls | routines | further calls, other methods and layouts | experiments, test kernels, counts |
|---|---|---|---|---|
| [doubling](02-doubling.md) | [slope plane](02-doubling.md#the-slope-plane), coordinates in which a doubling takes two rounds of four multiplications | tangent coordinates (Jacobian coordinates together with the numerator of the tangent slope), seven-multiplication forms, the 2M + 6S and 5M + 3S forms | the same forms, in the ten other methods | standard and modified Jacobian doublings |
| [addition](03-addition.md) | additions over common denominators, double-and-add through a parabola; doubling as two sums in the portable C and Rust | doubling as two sums, tables of odd multiples, additions that update the tangent-slope numerator $L$, $4R+T$ in seven or eight rounds | a window in thirteen rounds; rows of affine additions in batches | sequential additions, three-point addition |
| [$`[k]P`$](04-variable-base.md) | [run-time comb](04-variable-base.md#run-time-comb), a comb whose table is built in the call from a few multiples of $P$ (the bases), with one sign per base | six-bit windows, [paired windows](04-variable-base.md#paired-windows) that add the table points of two neighbouring digits in advance, run-time combs with wider digits | the same three layouts | ECDH from just $x$, $[a]G+[b]P$ on secrets, eight calls side by side |
| [$`[k]G`$](05-fixed-base.md) | one comb, with a layout for each backend | combs spread over four or eight lanes or made of four tables, entries stored with halved coordinates, table scans between multiplications | five other layouts; eight calls that share their inversions | other table sizes, sequential columns |
| [exceptions](06-exceptions.md) | a start at $2P$; in C and Rust also spare bit positions, an offset (a constant built into a table to keep the points of a step apart) or two sums | a lemma or the layout checker for each routine; five treatments of the exceptional scalar; a dummy scalar after a failed check | a complete path after a failed addition, as in verification | more layouts, certified by the layout checker |
| [inversion](07-inversion.md) | half-delta divsteps, with a counter that starts at $c=0$, or the period-three rule, whose signs are public and repeat every three steps; in the ifma backend of C and Rust, two inversions combined into one | after a routine with IFMA, a division, with or without an accompanying inversion | square roots | other step rules, the Legendre symbol, a checked inversion in variable time |
| [verification](08-verification.md) | two combs on one chain, with a complete path after a failed addition | two multiples computed independently; in floating point on P-384 for Zen 2 and Zen 3 | stored multiples of the key, half-size scalars, batches | variable-time chains with untrusted recoders, whose lists of digits are checked before use; square roots that leave rare carries out; an example Schnorr scheme |
| [scalar field](09-field-scalar.md) | mostly Toeplitz or Karatsuba forms for P-521, two folds for P-384 in six words (a fold replaces the high part of a value by a shorter multiple of it, congruent modulo $p$) | reductions shared by the multiplications of a sum | | Montgomery reduction modulo $p$, further splittings |
| [vector field](10-field-vector.md) | IFMA and AVX2 at 256 bits, 512 bits on some cores, NEON, SVE2; in C and Rust, IFMA at 128 bits on request | one element across x86 lanes, double-precision floating point for public data | | P-521 in ten full limbs of 52 bits, other formats for floating point and NEON |
| [instruction schedules](12-search-measure.md) | the generator's order, a list scheduler or, in C and Rust, an order found by timing; one schedule shared by all cores | the same | | searches on each core |

</details>

## Caller responsibilities

It falls to the caller to supply keys and nonces, to protect stored state, to configure some processors and to test each compiled build. The list below gathers those duties for callers of the C and Rust implementations; their pages have [a shorter list](../code/small/README.md#what-the-caller-does). The Go implementation draws nonces and seeds internally and has [a separate list](../go/README.md#what-the-caller-does).

The functions validate the points they are given ([exceptions](13-constant-time.md#point-validation)) and, at the end of a call on secrets, clear the state that call used, except as set out under [stored state](#stored-state), [signals](#signals) and [compiled code](#compiled-code). The assembly additionally sets [MXCSR](13-constant-time.md#mxcsr-dependent-timing), the floating-point control register of x86-64, on which the timing of vector integer multiplications can depend.

Buffers of bytes need no alignment and may overlap one another (except the input and output of decompression), but not the structures below or the [room for a batch](#build-and-memory-requirements). For what a failed call leaves in its outputs, see [fastp.h](../code/small/c/fastp.h).

### Keys, nonces and messages

The caller takes care of random bytes, hashing, encodings, low-$s$ normalization, blinding against power analysis, checks against faults and the clearing of copies it holds. A nonce has to be secret and uniform, or be generated as RFC 6979 specifies, and it must never be used for a second digest or under a second key. A verifier must obtain the digest by hashing the actual message, as anyone can produce a digest and a signature that verify under any key.

When generating or loading a private key, confirm that it is in $[1,n-1]$. Other keys, and nonces outside this range, are refused. A value drawn as the C implementation's [fastp.h](../code/small/c/fastp.h) describes is out of range less than once in $2^{190}$ draws, so a refusal is best treated as an error. Signing also fails if $r$ or $s$ is zero, and with a uniform nonce that case is rarer still.

ECDH, the further call `fastp_multiply` and the function that builds stored peer tables require a seed of 32 random bytes. The seed places the peer's point at [a random scale](04-variable-base.md#random-scale) to defend against the prefetcher of Apple's M2. Every call needs a fresh seed that is independent of the key. If the peer can predict the seed, the blinding is defeated.

[Batch verification](08-verification.md#batch-verification) (`fastp_check_claims`) takes 16 random bytes for each claim of the batch (a statement $[s]G=R+[h]A$, as in Schnorr signatures) and derives from them the weights, the random factors of the claims' equations. They have to be fresh, independent of each other and unknown to the senders.

The C and Rust code allocates nothing. A caller that keeps a private key or another secret in a block from `malloc` should leave the first 32 and the last 8 bytes of the block unused (the distances match glibc's layout), or give it memory of its own, because the time of a `free` can [follow the words at the ends of neighbouring live blocks](../../000004-fast-frodokem/writeup/5-constant-time.md#the-allocator).

### Stored state

Later calls trust precomputed state. Per-key tables are [not validated](08-verification.md#per-key-tables), and corrupted tables can cause false signatures to verify; their integrity must be protected as strongly as that of the key. The requirement also applies to [stored multiples](08-verification.md#a-precomputed-multiple-of-the-key) of a key, which are two, three or six points that save doublings in a verification. The verifier must compute them (`fastp_multiples`), and the code checks only that they lie on the curve.

The C and Rust implementations put their [bytecode programs](../code/small/MACHINE.md#bytecode-programs) (lists of instructions for their interpreter, with no data-dependent branch) and the tables of $G$ in a *curve structure*. `fastp_init` writes it for a *CPU feature word*, a word of feature bits that detection (`fastp_cpu`) normally supplies. `fastp_extend` puts the programs of the further calls in a second structure. These govern how secrets are handled and should be made read-only. A stored curve structure must not be used until the caller has confirmed that its feature bits are those that it would pass to `fastp_init` on this processor. Testing that the processor has the features is not enough, since a structure created with fewer bits passes such a test and may lack [`FASTP_DIT`](#dit), `FASTP_SB`, `FASTP_SPACED` (which bars the routines without IFMA) or, for the assembly on Apple's cores, [`FASTP_PAIRS`](#apple-m2). Neither `fastp_init` nor later calls check the structure's feature bits against the processor.

Stored peer tables hold their seed. They must be kept secret and, like the key, protected against modification. In C the caller [clears them](../code/small/C.md#what-the-caller-does) after use. Rust clears them on drop, but tables held in an array [leave copies when moved](../code/small/rust/README.md#what-the-caller-does), so pass a slice or a `Vec`. The *work area*, scratch memory used during a call, retains none of that seed after the tables are built. After `fastp_multiply`, or after ECDH with a new peer when no routine multiplies, the work area still contains the peer's table at the random scale. The seed can be recovered from that table, which is a further reason never to reuse a seed from one call to another.

### Signals

A call on secrets clears 16 KiB of stack, and after a routine it clears the routine's stack together with 16 KiB below it. This includes a margin for [one ordinary signal frame](13-constant-time.md#signal-frames) on the thread's own stack. That the margin suffices is not proved but is tested on Linux, including in threads that have used AMX (Intel's matrix registers), whose frames are larger; the test finds [nothing left](../code/small/MACHINE.md#signals) that depends on a secret, other than public results. The margin does not cover nested or deep handlers, handlers that leave by a jump, larger frames (Arm's SME, systems other than Linux) or copies made by the kernel. A call left by a jump also does not restore the caller's MXCSR or DIT.

A signal can save the caller's own registers to a part of the stack that the call does not clear. A caller that has handled secrets therefore clears its registers before it calls. The x86-64 assembly uses `rbp` and the AArch64 routines use `x29` for data, secrets included. A profiler or handler that walks frame pointers would mistake these words for addresses, so none may interrupt a call on secrets.

No call of the C and Rust implementations clears an alternate signal stack, on which a signal leaves the registers of the call it interrupts. A program that has one blocks signals around calls on secrets ([example](../code/small/examples/sign.c)) or clears that stack after them; blocking misses the signal by which glibc passes `setuid` and `setgid` to other threads.

### Adversarial inputs

The sender picks the inputs to verification and is able to [slow it down](08-verification.md#worst-case-inputs). When the [fast path](08-verification.md#fast-path-and-complete-path) is inconclusive, a complete path, correct on every input, takes over, and a verification that uses per-key tables, stored multiples or routines starts again without them. In the further calls with half-size scalars and with batches, a sender does not need a private key to force the complete path. On thirteen server cores, the slowest inputs we know of make an ECDSA verification in C take 1.6 to 3.9 times its usual time; the factor is up to 13 for such a verification with per-key tables and up to 12 for a batch of 64 ([ranges](../bench/ablations/verification/ranges.txt)). None of these figures is an upper bound. Chapter 8 covers the conditions and the Go implementation's fallback to `crypto/ecdsa`.

In [batch verification](08-verification.md#batch-verification), one bad signature fails the entire batch, which lets any single sender spoil a batch it shares with other senders.

Some public inputs are [read more than once](13-constant-time.md#inputs-and-global-state) and must not change during a call. They are the inputs of decompression, of `fastp_multiples`, of the checks by half-size scalars and of batches, and of a verification that falls back. Copy them out of memory that another party can write to. Per-key tables, stored peer tables and the work area are used in place, so nothing else may write to them during a call either.

### Processors

Branches and addresses never depend on secrets. Even so, timing or cache state on some cores does depend on data. The effects, their sizes and what the mitigations cost are set out in [Chapter 13](13-constant-time.md). In the table, SSBD is the per-thread setting that disables speculative store bypass, and DIT is the mode under which Arm lists instructions as taking data-independent time. "The assembly" means the shared assembly, and "compiled code" means the C and Rust code that surrounds the assembly or replaces it.

| processor | effect | mitigation |
|---|---|---|
| Ice Lake | the time of a [reload](13-constant-time.md#avoiding-plain-loads) from the stack depends on data | use the assembly; for compiled code and the Go implementation set SSBD, which removes the effect in our measurements |
| Ice Lake | the time of [vector integer multiplications](13-constant-time.md#mxcsr-dependent-timing) depends on data | use the assembly through the calls, which set MXCSR; routines that are reused in another library, and code that a compiler has vectorized, need [the same guard](#taking-parts-of-the-c-and-rust-implementations) |
| Zen 3, Zen 4, Zen 5 | timing depends on data after [a load of a secret word](13-constant-time.md#loaded-words-on-zen-3-and-zen-4) | use the assembly. On Zen 3 and Zen 4, SSBD does not remove the effect, and the portable C and Rust [differ more often under it](13-constant-time.md#differences-found) by class and in long series. Set SSBD only for [the Go implementation](#the-go-implementation) on Zen 3 and Zen 4 |
| Granite Rapids, Emerald Rapids | apparent [data-dependent prefetching](13-constant-time.md#data-dependent-prefetchers) | set SSBD |
| Apple M2 | data-dependent prefetcher, active even with DIT | give ECDH a seed that the peer cannot predict, and do not change the detected feature bits |
| Neoverse V1, V2, N3, Apple M2, M4 | any code running without [DIT](13-constant-time.md#dit-and-landing-pads-on-arm) | handle secrets with DIT set; the linked section gives the input classes and detection limits of our tests under the bit |

#### SSBD

Set SSBD on Granite and Emerald Rapids, and on the client cores for which Intel documents a data-dependent prefetcher (not measured here), wherever code handles secrets: in the C and Rust implementations and in [the Go implementation](../go/README.md#data-dependent-prefetchers). On Linux and Android, `fastp_store_bypass(0)` (in Rust, `store_bypass(false)`) sets it for the calling thread through `prctl` ([example](../code/small/examples/sign.c)). No other call touches the setting. It is best set for the whole process, at its start or by a launcher (the setting passes to new threads and survives `exec`), because loads made outside a call can access a key held in memory. In C, the setting slows the selected backend by at most 0.7% on Granite and Emerald Rapids, and the portable code by 4 to 15% ([by core](../bench/uarch/README.md#cost-of-ssbd)). Compiled code, Go included, also stores pointers into stack slots that held secret words and soon reloads them, and a load that passes the store uses the old word as an address, as [note 000001](../../000001-threshold-ml-dsa/proofs/machine-code.md) found in its binaries on cores that the table leaves without SSBD. For compiled code and the Go implementation, set SSBD also on Cascade Lake, Sapphire Rapids, Zen 2 and Neoverse V1 and V2, and on Zen 3 to Zen 5 weigh it against the differences named in the table.

Instead, a Go program may give `AroundSecrets` a function that sets SSBD around each call. That hook [covers less](../go/README.md#disabling-speculative-store-bypass), and resetting SSBD afterwards would undo a process-wide setting, so a program keeps to one of the two methods.

#### Apple M2

The M2 prefetches from stored words that look like addresses, and a peer can pick its point to make such words appear. This would expose ECDH under a long-lived key. The C, Rust and Go implementations [disguise such words](13-constant-time.md#data-dependent-prefetchers) so that the peer cannot give them the form of an address, though it can still make an $x$-coordinate zero. Words outside the peer's control, like a compiler's spills in portable code, can still have that form by chance.

On Apple cores before the M4, detection selects neither the backends that hold P-384 in 48-bit limbs, which can be shaped like addresses, nor any routine but the one for $[k]G$ on P-384. A caller that passes its own feature bits on such a core [must avoid them too](../code/small/MACHINE.md#apple-m2). To do so, it sets `FASTP_PAIRS`, which Rust's `Cpu::only` drops unless its mask has the bit, and does not set `FASTP_WIDE` or `FASTP_LANES`, which select the routines for the M4 and for Neoverse V1 and V2. DIT disables the prefetcher on the M4; the M1 and M3 have not been tested. The probes on the M2 are of C and Rust, and Go is probed on the M4 only.

#### DIT

The C and Rust implementations set DIT on secrets if the curve structure was created with the corresponding feature bit, except while they read the ECDH seed and copy the peer's tables. The bits for DIT and its barrier (`FASTP_DIT`, `FASTP_SB`) should therefore be left as `fastp_cpu` reports them. On [systems that it does not ask](#choice-of-backend-in-c-and-rust), the caller supplies whichever of these bits the core has. The Go implementation sets DIT for work on keys and nonces [where Go detects the bit](../go/README.md#constant-time).

#### Vector length of SVE

The sve backend works in the low 128 bits of a register at any vector length, and the routine for $[k]P$ in SVE2 does the same. That routine is tested and timed only with vectors of 128 bits. Detection chooses it on Neoverse V2 with vectors of that length, and fastp.h asks calling threads to keep that vector length.

#### Rules on loads

When it works on secrets, the shared assembly for x86-64 obeys three rules for loads, one for each group of cores.

- *Ice Lake.* No plain load (`pop`, or `mov` or a one-byte `movzx` from a base register plus a constant) reloads a secret. Indexed, folded and vector loads do not count as plain, nor do loads that extend a sign, swap bytes or fill a mask register.
- *Zen.* A fence lies between a word loaded into a general-purpose register or the flags and any address or conditional jump that it reaches. Pointers and counters stay in registers, or are reloaded through a vector register by loads of at most 64 bits. Our timing tests cover only reloads of 64 bits, so code reused in another library should not use wider loads for this. Return addresses and the caller's loads of the pointers it passes are [outside this rule](13-constant-time.md#loaded-words-on-zen-3-and-zen-4).
- *Granite and Emerald Rapids.* Loops do not read secrets into general registers by loads of eight bytes at a constant stride (the exceptions are in [x86.go](../code/small/gen/x86.go)). The routines for cores without IFMA do not follow this rule, and they are not chosen on these two cores.

None of these rules holds for the C and Rust implementations outside the shared assembly. Against the Zen effect, their calls on keys and nonces on x86-64 begin with 64 stores of zero (in C, only in builds with assembly), which are meant to push the caller's copy of a key out of the store queue; the time of the portable code [still varies](../code/small/README.md#timing-tests) among random keys. The rule for Granite and Emerald Rapids does not replace SSBD, since [a trained prefetcher](13-constant-time.md#granite-and-emerald-rapids) overcomes it in mulx and avx2, compiled code does not follow it, and [the probe](../code/small/MACHINE.md#granite-and-emerald-rapids) that tests it has limits.

#### Landing pads

Under enforced branch target identification (BTI), an indirect branch to an unmarked instruction ends the program. To reach a function more than 128 MiB away, linkers branch through a register, and older ones add no landing pad for that branch. A function that the linker may reach in this way needs its own pad, even if it is local. Each entry point of the shared assembly begins with `bti c` on AArch64 and with `endbr64` on x86-64. Its instruction handlers (the code of each bytecode instruction) and routines need none: they share a section with the code that calls them, and no jump or call within the assembly is indirect. On ELF, [abi.h](../code/small/asm/abi.h) marks the object as compatible with landing pads and with shadow stacks or signed return addresses, because a single unmarked object removes the protection from the whole program. An object that also contains compiled code without pads must not carry the mark. The Rust crate assembles the text together with its compiled code and therefore does not emit the mark.

Compiled C and Rust code has landing pads only when it is built with branch protection, and on ELF a compiler may omit the pad from a local function whose address is not taken. Code that a compiler outlines from the caller (`-mno-outline` turns this off in clang) and the precompiled code that comes with rustc may have no landing pads.

The processor model does not check branch targets ([limits](../SOUNDNESS.md#limitations)), so tests cover the landing pads. Theorems [on Sail's model](../proofs/sail/README.md#signed-return-addresses) also show, for the shared assembly on AArch64, that the `bti c` at each entry point accepts the call. `make check-bti` and `check-rust-bti` run the assembly under an emulator that enforces BTI, each with a control that must crash. On x86-64 a test and a theorem on the bytes of one build show only that the interpreter's entry points begin with `endbr64`.

### Compiled code

A compiler can undo both constant time and clearing, which makes them properties of a particular build. The timing theorems for compiled code concern the source text or, in the case of the Rust implementation and part of the C implementation, the LLVM IR, and some of them are limited to [listed cases](../SOUNDNESS.md#limits-for-the-c-and-rust-implementations). Repeat [the checks](../code/small/CHECKS.md) for each compiler, target and set of flags.

Compiled code attempts to clear secrets from registers and the stack without guaranteeing it. On x86-64 the portable C also clears the x87 registers, so no unmasked x87 exception may be pending when it is called. Which instructions a compiler may apply to secrets varies with the target. The build rules are on the page for each interface, and the table below lists the main ones.

| code | rules |
|---|---|
| [C implementation](../code/small/C.md#building) | optimize; no `-ftrapv`; no `-fsplit-stack`, under which calls can crash, and no `-fsanitize=safe-stack`, under which the portable C leaves key-dependent bytes ([test](arguments/builds/out/clearing.txt)); `-fno-jump-tables`; `-Wl,-z,now` for a program that links it dynamically; gcc 11, clang 15 or newer [to clear registers](../code/small/C.md#clearing) |
| [Rust implementation](../code/small/rust/README.md#building) | optimize the crate and its caller, without overflow checks; no SafeStack; set `fixed-x18` in AArch64 builds where an option reserves x18 |
| both | for Arm cores with SVE but without SVE2, build with SVE disabled: Arm's list for DIT does not cover these instructions there |

Nothing in the source keeps a compiler from using wide instructions. For some targets, clang 16 to 19 emit [gathers](arguments/builds/out/gathers.txt) in the portable C, and `-mno-gather` removes them starting with clang 17; other builds contain [masked accesses](13-constant-time.md#build-settings).

## The C and Rust implementations

The C and Rust implementations provide key generation, ECDH, and ECDSA signing and verification, with or without per-key and stored peer tables, and the further calls. The [C](../code/small/C.md) and the [Rust](../code/small/rust/README.md) are built over the same assembly. Speeds, security claims and checks are in [their overview](../code/small/README.md). The running time may depend on data treated as public: points, signatures, the length of a digest, every digest in verification, and a signed digest of over 65 bytes on P-521 ([full list](../code/small/README.md#security-claims)).

The code is built around [a bytecode interpreter](../code/small/MACHINE.md#bytecode-programs) with 33 instructions, implemented in C, in Rust and in assembly. An implementation for one kind of multiplier, for example IFMA or `mulx`, is a *backend*, called `field` in the code. The code translates [the formulas](../code/small/c/formulas.c) into *bytecode programs*, which are lists of these instructions with no data-dependent branch, and most programs are translated once per curve, in `fastp_init`. Some instructions do much more than one field operation. `TWICE` is an entire loop of doublings, and `STEP` is a loop of [column steps](#design-of-the-c-and-rust-implementations), each of which doubles the accumulator and adds a column sum through a parabola. `BASE` and `TIMES` call a [routine](#design-of-the-routines) for all of $[k]G$ or $[k]P$.

A call does all its work on a key or nonce within a single run of one program. The digest in signing and the peer's point in ECDH are handled in earlier runs, with compiled code in between (Figure A.1).

<img src="../figures/A-call.png" width="540" alt="Two columns of boxes, read downward: ECDH with the comb of the programs and ECDH with a routine. In both, compiled code first chooses the program and copies constants, point and seed. In the column with the comb, runs of the interpreter check the point, double it with TWICE and build a table at a random scale, and compiled code moves the entries. In the column with a routine, one run checks the point. One frame then holds the single run on the key. That run sets the processor mode and reads and checks the key. Next it either makes digits, scans the table and runs the column steps with STEP, or brings the point to a random scale and runs TIMES. It then inverts or divides by the scale, writes x and clears memory, registers and stack.">

*Figure A.1. One ECDH call in C and Rust, with the comb of the programs and with a routine.*

### Taking parts of the C and Rust implementations

The field arithmetic, the inversion and the formulas can be taken alone; tables, digits and sums ([comb.c](../code/small/c/comb.c)) need the interpreter. [The page on C](../code/small/C.md#taking-parts) names the headers and definitions on which each part depends. The deeper a library cuts into the code, the more responsibilities fall to it.

| part | files | left to the adopter |
|---|---|---|
| everything | `c/` and `asm/`, or the Rust implementation's crate; [example](../code/small/examples/sign.c) | [the caller responsibilities](#caller-responsibilities) |
| everything, portable | `c/` with `-DFASTP_NO_ASM`, or the Rust implementation's crate without the feature `asm` | also the tests of each build |
| formulas | [formulas.c](../code/small/c/formulas.c), which runs on the adopter's arithmetic through four small functions and two stubs; [example](../code/small/examples/direct.c) | point validation, tables, digits, the argument excluding exceptional additions, headroom for sums of at most seven terms ahead of a multiplication or a subtraction, constant time, clearing |
| field; inversion, arithmetic modulo $n$ | [p521.c](../code/small/c/p521.c), [p384.c](../code/small/c/p384.c); [modulus.c](../code/small/c/modulus.c) | the bounds documented in their comments, the numbers of limbs and divsteps (set in `fastp_init`), the tests of each build, DIT, clearing |

Whoever takes the assembly should take all of `c/` with it, or the Rust implementation's crate. The assembly exposes one function per backend and curve, and on x86-64 it exposes an additional function for public numbers on P-384. Each runs a bytecode program and [leaves its operands unchecked](../code/small/MACHINE.md#assembly-interface). The scope of the theorems is limited to programs that `c/` and its Rust port write. Switches like `-DFASTP_NO_IFMA` or `-DFASTP_NO_SVE` drop backends from a C build, which then lies [outside most of the theorems](../SOUNDNESS.md#limits-for-the-c-and-rust-implementations). On x86-64 they also move the remaining code, and the [probe on Granite and Emerald Rapids](../code/small/MACHINE.md#granite-and-emerald-rapids) covers only the ELF build with all backends.

#### Under a library's own curve methods

A library that has its own Jacobian points can build its methods on `fastp_public_key` for $[k]G$ and on `fastp_multiply`, a further call, for $[k]P$. Both check their inputs, refuse a scalar outside $[1,n-1]$, clear their secrets and return an affine point as bytes; `fastp_multiply` treats its point as public, needs a seed and the programs of `fastp_extend`, and runs no routine. In addition, the library should take the inversion modulo $n$ in its portable form ([modulus.c](../code/small/c/modulus.c)), because signing and verification benefit from it. The input point is affine with fully reduced coordinates, so a Jacobian input must be inverted first; skipping the inversion when $Z=1$ reveals that $Z=1$. Conversion into or out of Montgomery form at the boundary costs one multiplication per coordinate.

#### Routines outside the interpreter

The routines are local to the assembly files and are reached through the handlers of `BASE` and `TIMES` ([x86-64](../code/small/gen/routines.go), [AArch64](../code/small/gen/a64routines.go)). A routine for secret scalars follows the calling convention of C. Three of them, with IFMA, are also given, in the mask register k0, the setting of the fences that space out their multiplications ([values](../proofs/NistP/Routines/README.md)). Such a routine takes a scalar with $1\le k\le n-1$ in 64-bit words and, for $[k]P$, a point of the curve in fully reduced Jacobian coordinates, given as six words on P-384 and as nine limbs of 58 bits on P-521. Its result is therefore never the point at infinity. The result lies apart from the inputs, is returned in a projective form that is not fully reduced (the form is specified in [routines.h](../code/small/c/routines.h)), and is as secret as the scalar until it is made affine. This contract and a single trace are proved for each of the fourteen, on x86-64 with MXCSR at the value below ([Lean](../proofs/NistP/Small/Routine/Stated.lean)). The two routines in floating point take an affine point and follow their own convention.

A routine neither checks nor clears anything. A library that lifts one out, or that writes its own scalar multiplication from the formulas, takes over four obligations of the interpreter.

To begin with, secret inputs must be made valid without branching. The handler replaces a scalar that has failed its range check by 1 under a mask, and the output is masked at the end. The calls treat points as public and branch to refuse an invalid one, but a library whose points are secret replaces an invalid point by $G$, again under a mask. The 1 and $G$ are called *dummy values*. A peer's point is first brought to [a random scale](04-variable-base.md#random-scale).

Next, the processor mode has to be set. All x86-64 code that multiplies in vector registers must be enclosed in the following wrapper.

```
save MXCSR;  load 0x1fbf;  lfence
the routine
lfence;  restore MXCSR
```

The value 0x1fbf selects rounding to nearest, masks the exceptions and sets all flags. This setting affects the [timing](13-constant-time.md#mxcsr-dependent-timing) of vector integer multipliers and the results of verification in floating point. It applies equally to inversions, which update their long numbers in vector lanes. On AArch64 the setting to reproduce is the DIT bit, set together with its barrier around the code that handles secrets ([cores](#processors), [a64.go](../code/small/gen/a64.go)).

Third, the frame of a routine, which is under 29 KiB, can skip a guard page, so the stack must be probed page by page. The last obligation is to clear, at the end, first the registers and then the stack, including [space for the frame of a signal](13-constant-time.md#clearing-secrets) that may have arrived during the call, and to issue `vzeroupper` after wide vector code.

A routine shares products, constants and tables with its neighbours in the file, so parts must come from one run of the generator. The theorems concern the two files in `asm/` and, for the routines taken separately, [the texts that a script cuts from them](../proofs/NistP/Routines/README.md#what-the-theorems-rest-on). The prefetcher probe concerns the file for x86-64. Neither the theorems nor the probe applies to another extract. The starting point for a port to another language or assembler is [the generator](../code/small/gen/README.md#routines), which writes each routine from formulas on named values, in [one small language](../code/small/gen/formula.go). The [orders](../code/small/gen/README.md#orders) that were found by timing are saved as data, because a new search finds different ones.

### Build and memory requirements

The C calls for an optimizing gcc or clang and a 64-bit target ([rules](../code/small/C.md#building)); the Rust implementation's crate calls for Rust 1.89 or later ([rules](../code/small/rust/README.md#building)). The assembly is written for x86-64 and little-endian AArch64, as ELF or Mach-O; Windows and other targets fall back to the portable code, as does the crate on targets other than Unix.

The code does no allocation and holds no global state. All [memory](../code/small/C.md#memory) comes from the caller:

- a curve structure of 321 KiB (320 KiB in the Rust implementation), which the C implementation can compile in and otherwise builds in 0.2 to 6.3 ms on the server cores ([times](E-results.md#building-tables));
- a work area of 70 KiB, usable by one call at a time;
- less than 21 KiB of stack (26 for a batch), or up to 56 KiB where a routine runs;
- storage for tables, if any;
- for the further calls, 68 KiB for their programs and 282 KiB of room for a batch (65 and 264 KiB in the Rust implementation).

The stack can exceed what a kernel, a coroutine or a small thread provides. The Rust implementation relies on the stack probes of rustc, which some targets lack.

All of the assembly for a target is linked, and a call runs a small part of it. The table gives the sizes in KiB of the assembled files, as reported by `size -A`.

| build | code | constants and tables |
|---|--:|--:|
| x86-64 | 626 | 220 |
| with `-DFASTP_NO_IFMA` | 229 | 116 |
| P-384 alone (`-DFASTP_NO_ASM521`) | 269 | 140 |
| P-521 alone (`-DFASTP_NO_ASM384`) | 399 | 132 |
| AArch64 | 334 | 160 |
| with `-DFASTP_NO_SVE` | 237 | 156 |

x86-64 and AArch64 are the only targets on which constant time and clearing are tested; elsewhere only C built by gcc clears registers, [on some targets only a part of them](../code/small/C.md#clearing). For two 32-bit targets, [a count of conditional branches](arguments/compiled-carries/out/rust.csv) covers the Rust implementation's products and squares in both fields, its sums and differences of words and its range check. On RV32, rustc turns carries into branches, which makes time depend on secrets on that target. On Armv6-M these functions have no branch on a carry. The one branch in the functions for P-384 ends a loop of fixed length, and the range check branches on zero, a case that the call reports in its error code.

### Choice of backend in C and Rust

[`fastp_cpu`](../code/small/c/cpu.c) returns the features of the processor as bits. On x86-64 it returns only those whose registers the operating system saves (XCR0), and a replacement for it must also test this. It should be called once, because `cpuid` is slow in a virtual machine. `fastp_init` chooses the first backend in [the table of backends](../code/small/MACHINE.md#backends) that the bits permit and that supports the curve. On x86-64 with BMI1, BMI2, ADX and AVX2, this is ifma if the core has AVX-512 IFMA and VBMI2, avx2 on AMD's other cores, and mulx on the remaining cores. On AArch64 it is sve, words (P-384 only, in 64-bit words) or neon. Elsewhere it is portable. A caller can force a later row of the table by clearing a bit. None of the backends uses floating point. Two routines do use it: on Zen 2 and Zen 3, verification on P-384 multiplies in floating point, and it may do so because everything it handles is public.

On AArch64, `fastp_cpu` treats DIT as indicating a fast scalar multiplier and then sets an extra bit, `FASTP_PAIRS`, which selects the words backend for P-384. When forcing a row, a caller should not clear the bits [`FASTP_DIT` and `FASTP_SB`](#dit).

Four kinds of system need care.

- On AArch64, under any system other than Linux, Android and Apple's systems, `fastp_cpu` [returns 0](../code/small/C.md#choosing-the-backend), which selects the portable code without DIT. The caller may provide the bits itself.
- Under NetBSD on x86-64 it also returns 0. Providing the bits does not help on that system, because signals under NetBSD can corrupt the AVX registers that the assembly uses.
- macOS 10.15.6 to 12.1 [can corrupt the mask registers of AVX-512](https://go.dev/issue/49233) when a signal arrives. Detection therefore reports no IFMA under macOS, and on these versions a caller does not add the bit.
- With routines, key generation and signing on Zen 4, Zen 5 and Neoverse V1, V2 and N3, and verification on V2 (P-384) and N3 (P-521), [load part of their own text](../code/small/MACHINE.md#routines) as data, which fails where code is execute-only. Detection under OpenBSD therefore leaves `FASTP_TUNED` clear on cores with IFMA. On such a system a caller that provides the bits itself leaves it clear for all these cores.

The bit `FASTP_TUNED` lets routines run, and the other bits determine which routines run ([table by core](../code/small/MACHINE.md#routines)). A caller that forces another backend clears this bit, since if the bit stays set the caller can get the routines for another kind of core.

Further bits tailor the ifma backend to a family of cores. They determine which calls execute groups of eight multiplications in 512-bit registers (every call on Zen 5 and later cores and some calls on Emerald and Granite Rapids, and also the two inversions of signing on AMD's cores), and where fences are inserted between multiplications to keep the frequency of Intel's cores from dropping, which is not always a net gain. [Chapter 11](11-machine.md#implementation) gives both settings for each core. The choices are based on measurements of the named cores and on the model that the processor reports, which a hypervisor may change. For other cores they are extrapolated. The setting for Zen 5 applies to the whole of AMD's family 26, including its cores with narrower vector units, whose width is reported by CPUID leaf 0x8000001a. Back to back, using the settings of another core with IFMA changes the time of key generation and ECDH by a factor of 0.91 to 1.8 ([experiment](../bench/ablations/orders/README.md#settings-of-other-cores)).

### Register width and call rate

The widest code need not be the fastest, since wide registers have costs that arise outside the call itself. The wide units may be powered down between calls, and wide vector code may slow the clock for whatever work comes next ([chapter 11](11-machine.md)). The best choice varies with the processor and with the *pause*, the time the program spends on other work between calls. For calls with pauses, the measure is the [server cost](01-problem.md#timing-settings), which includes the slowdown that a call causes in the scalar work around it. A general-purpose library seldom knows its call rate, so its default should be a width whose loss is bounded at every pause, and it should offer other widths to callers who know their load.

Detection takes no account of the call rate. On cores with IFMA it chooses 256 bits, with fences on Intel's cores except Ice Lake servers, where fences do not help, and it chooses 512 bits only where measurements showed a gain. The only bit for the call rate is meant mainly for Ice Lake, which [powers its wide units down](11-machine.md#power-down-and-warm-up-of-wide-units) after pauses of about 0.7 ms. This bit, `FASTP_NARROW`, is never detected. It selects the backend ifma128, which runs no routine and no instruction wider than 128 bits. It is also the cheaper choice for ECDH and verification under [some loads](../bench/clock/README.md#calls-among-other-loads) that share the core, such as compression on Ice Lake and TLS records on Emerald Rapids.

For each choice, the table gives the largest ratio of its cost to the cost of the cheapest backend or setting at the same pause, taken over back-to-back calls and over pauses of 0.03 to 3 ms; entries are for P-384 / P-521. The table uses measurements from [one host per core](../bench/clock/README.md#calls-with-pauses), and its first column links to the data.

| | ECDH: as detected | ifma128 | key generation: as detected | ifma128 |
|---|---|---|---|---|
| [Cascade Lake](../bench/clock/results/cascade-lake/pauses.csv) | 1.0 / 1.1 | | 1.0 / 1.1 | |
| [Ice Lake](../bench/clock/results/ice-lake-8375c/pauses.csv) | 2.3 / 2.3 | 1.65 / 1.6 | 1.8 / 2.1 | 1.9 / 1.7 |
| [Sapphire Rapids](../bench/clock/results/sapphire-rapids/pauses.csv) | 1.1 / 1.1 | 1.65 / 1.7 | 1.2 / 1.1 | 1.9 / 1.7 |
| [Emerald Rapids](../bench/clock/results/emerald-rapids/pauses.csv) | 1.05 / 1.0 | 1.65 / 1.7 | 1.0 / 1.2 | 1.8 / 1.9 |
| [Granite Rapids](../bench/clock/results/granite-rapids-counted/pauses.csv) | 1.1 / 1.0 | 1.7 / 1.7 | 1.0 / 1.2 | 1.9 / 1.9 |

So, with an idle sibling thread, ifma128 gives a gain only on Ice Lake. On that core it is the cheapest backend when pauses last 0.7 ms or more, and it has the better worst case for ECDH when the call rate is unknown. Forcing 512 bits there makes ECDH cost up to 5.5 times as much as the cheapest backend (4.6 times with the loops kept at 256 bits). The next table gives the cost of ECDH on Ice Lake in thousand cycles, for P-384 / P-521.

| ECDH on Ice Lake | ifma | ifma128 |
|---|---|---|
| back to back | 121 / 201 | 199 / 324 |
| pauses of 0.7 ms | 460 / 759 | 202 / 326 |

On [Zen 5](../bench/clock/results/zen-5/pauses.csv), ifma stays ahead in ECDH at every pause, and on [Zen 4](../bench/clock/results/zen-4/pauses.csv) it does so as far as can be seen on a busy host. On [Zen 3](../bench/clock/results/zen-3/pauses.csv), ECDH on P-384 costs 278 thousand cycles back to back but rises to 346 thousand at pauses of 3 ms, and at those pauses the routine in general registers, reached by clearing `FASTP_AVX2` alone, costs 306 thousand. [Figure 11.1](11-machine.md#server-cost-by-backend) shows the curves. To decide for another processor or a particular load, run [pauses.sh](../bench/clock/pauses.sh).

Four conditions shift the balance.

- *Short calls.* Width helps them less. With pauses of 3 ms on Ice Lake, key generation on P-384 costs 44 thousand cycles in ifma128, 66 in mulx and 80 in ifma. On P-521, where ifma lowers the clock of this core, ifma128 is cheaper for pauses of 0.3 ms and longer.
- *Other 256-bit code* [keeps the wide units active](11-machine.md#avoiding-the-warm-up). On Ice Lake, while glibc's `memcpy` copies 1 KiB every 0.4 ms, ECDH on P-384 in ifma stays near 123 thousand cycles, but on P-521 ECDH in ifma128 still costs 0.5 to 0.6 times as much as ECDH in ifma at pauses of 0.7 and 1 ms. Measurement is the only way to tell whether a program issues such instructions regularly enough.
- *A busy sibling thread.* Its work counts towards the threshold of the clock, and a fall of the clock affects both threads. For a program that calls ECDH or verification milliseconds apart on Emerald, Sapphire or Granite Rapids, `FASTP_NARROW` is a trade to be measured under the program's own load. On Emerald Rapids it gains under the four of six loads at which the clock falls, and it loses under those at which the clock holds. On Emerald Rapids beside TLS records, at 4 ms between calls, an ECDH costs the two threads together about 300 / 530 µs in ifma, 71 / 130 µs in ifma128 and 271 / 315 µs in AWS-LC; where the clock holds, ifma128 costs the calling thread about 20 / 50 µs more than ifma. `FASTP_NARROW` also gains on Sapphire and Granite Rapids among TLS records at 4 ms between calls. At 1.7 ms between calls, ifma128 costs the calling thread 0.94 to 1.2 times as much as ifma on P-521 there, although the clock falls, and under some loads beside a loop of dash it loses ([data](../bench/clock/README.md#calls-among-other-loads)).
- *Stray 512-bit instructions.* On Ice Lake and Cascade Lake, a single one lowers the clock frequency, even when it is on [a mispredicted path](11-machine.md#unintended-512-bit-instructions). Code with such instructions should be placed so that no branch in narrower code can lead to it. Portable code should be compiled for a target without AVX-512, but such a build of the C leaves [registers 16 to 31](13-constant-time.md#vector-registers-and-remaining-data) uncleared.

On P-384 the mulx backend has no instruction wider than 128 bits. On P-521 it adds in 256-bit registers, so on Ice Lake it is subject to the warm-up.

### Proof coverage

Lean theorems cover three layers, and [the table of claims](../code/small/README.md#proofs) lists the parts that are proved and those that are tested.

- *Programs and assembly.* The theorems apply to the programs and to every execution of the assembly on them, routines included, in one build (ELF, GNU as, all backends; with IFMA, listed settings of widths and fences). The two routines in floating point have theorems on their results but none on timing.
- *C.* Most of the C is covered, as source text or LLVM IR.
- *Rust.* Its results are covered after its translation into Lean, and its results, timing and clearing are covered at the LLVM IR stage.

One group of theorems on the C and Rust around the assembly replaces each call of the assembly by a function, a *stand-in*, and assumes that the output does not overlap the inputs. Under these conditions, the results of the C are proved in the main calls, under the switches of one compiler, for every CPU feature word (the bits passed to `fastp_init`) that selects the backend, for every digest length and for every offset of the work area (`fastp_init` with routines at one offset). Under the same conditions, timing and clearing of the C and Rust are proved for those main calls on secrets that return, for digests of up to 72 bytes and for any values of the words in the curve structure that tune the backend, on one curve structure for each backend and set of routines. Most other theorems on text or IR, among them those that take each call from C as a run of the processor model, hold in [listed cases](../SOUNDNESS.md#limits-for-the-c-and-rust-implementations).

The further calls and the other methods and layouts are proved [in part](../SOUNDNESS.md#limits-for-the-c-and-rust-implementations). The machine code that the compilers emit, the effect of `fastp_store_bypass`, the experiments and the test kernels are tested.

## The Go implementation

[go/](../go/) replaces calls to `crypto/ecdsa` and `crypto/ecdh`. It needs Go 1.26 or later and `golang.org/x/sys`. [Its README](../go/README.md) deals with use, speed and limits, and [ASSEMBLY.md](../go/ASSEMBLY.md) with the assembly and the generators that produce it.

The formulas and [the comb](#design-of-the-c-and-rust-implementations) are the same as in the C and Rust implementations. The tables are sized differently, every comb starts at $2P$, and there is neither an interpreter nor a routine for a whole scalar multiplication. The group law is Go code ([comb.go](../go/comb.go)) that calls on a backend (`field` in the code) for multiplications, sums, moves and table scans over runs of elements. A backend is written either in portable Go or as a set of Go's assembly routines, and a backend written in assembly also supplies the two loops of doublings and column steps. The package [picks its backend by processor](../go/README.md#use) from ifma, avx2, sve2, neon, words and go. Their limbs are those of [the C and Rust backends](../code/small/MACHINE.md#backends) ifma, avx2, sve, words and portable, except that avx2 has twenty limbs of 26 bits on P-521 and neon has the limbs of sve2. There is no backend for `mulx`; Intel's cores without IFMA run avx2 if they have AVX2, BMI1 and BMI2.

[Its proofs](../proofs/NistP/GoSmall/README.md) cover the default build for Linux on amd64 and arm64: most of the Go code at the source level, and the assembly as Go 1.27.5 links it without cgo, except for the two of Go's assembly routines that identify the core. They are made in layers: the exported functions, the code on words and the assembly. For results, and for the zeros left in the elements of the workspace (the scratch memory that a call draws from a pool), the layers are joined, in the sense that the statements also hold when each call of code on words or of assembly is an actual run of that code on memory ([Lean](../proofs/NistP/GoSmall/Seam/All.lean)); a few stand-ins are excepted, and the standard library's part is assumed. Parts of the [interface between the layers](../SOUNDNESS.md#t12-interface-between-layers-in-the-go-implementation) remain trusted, among them that real calls lie in memory as the definitions admit and, for timing, a table that links the layers.

The proof of `GenerateKey` covers calls that find a key within [three draws](../SOUNDNESS.md#t8-step-bounds-fuel). `Sign` is tested but has no theorem when its options name a hash function other than SHA-384 on P-384 or SHA-512 on P-521, or when it gets neither options nor a random source.

These limits matter for the choice; the README has [the full list](../go/README.md#secrets).

- Keys, nonces and digits pass through compiled Go, which cannot be held to the [rules on loads](#rules-on-loads). The package [partly guards](../go/README.md#constant-time) against the Zen effect, and a program that holds private keys sets [SSBD](#ssbd) on [the cores that the README lists](../go/README.md#what-the-caller-does). On Zen 3 and Zen 4 it signs with a random source.
- Between the first use of a key and the point where everything is cleared, the goroutine stays [pinned to its thread](../go/README.md#pinning-the-goroutine), and a panic ends the program. Drawing random bytes, building a peer's tables and reading the key in `NewPrivateKey` happen outside that period, and work on secrets left to the standard library is not pinned.
- [Clearing](../go/README.md#clearing) varies with the build. The signal stack is cleared on Linux (amd64, arm64) unless cgo is linked; `net` and `crypto/tls` link it by default when a C compiler is available. The `purego` tag drops the assembly and the stores of zero that guard against [the Zen effect](#rules-on-loads); registers are then cleared on amd64 only, and there only in part.
- `NewPrivateKey` reads the key through `math/big`, whose timing depends on the length of the scalar; `ParsePrivateKey` does not. Signatures delegated to `crypto/ecdsa` are outside the claims on constant time.
- Go's assembly routines that multiply with IFMA or AVX2 set the flags in MXCSR but do not reset them.

The standard library takes over two kinds of work: deterministic signatures under a hash other than SHA-384 on P-384 or SHA-512 on P-521, and the verification of a signature on which an addition fails, a signature that only the holder of the private key can produce. If `Implementation` [returns `standard`](../go/README.md#fallback-to-the-standard-library), which happens in FIPS 140-3 mode, with BoringCrypto and if a later Go saves the state of SHA-512 in another form, the standard library generates keys, signs, verifies and computes ECDH: nothing said here about proofs, guards against timing effects, blinding, pinning and clearing applies to that work.

## Techniques and their assumptions

A library that does not use our code can still take up the techniques individually. The tables below state, technique by technique, the benefit in counted operations and the conditions under which it is correct or worth using, and [chapter 15](15-worth.md#measured-gains) adds measurements. Squarings are counted as multiplications, and M and S appear where the two are kept apart.

The column "runs in" says where a technique [runs](#choosing-an-implementation) and points to code; the other methods are named as they are on [the page on C](../code/small/C.md#other-methods-and-layouts). The last column points to the formula of the technique and to the general theorem in Lean. The theorems about code are listed [with the proofs](../proofs/NistP/Small/README.md#state).

### Techniques for any field arithmetic

All of these techniques can be written without assembly. A library based on Jacobian formulas and Fermat inversion would take them up in approximately the order listed here, the inversion first. In Fermat inversion every bit of $p$ calls for a dependent squaring. Bernstein and Yang's constant-time gcd works on a pair $(f,g)$ with [divsteps](07-inversion.md#divsteps), and reaches an inverse after around a thousand short steps on single words. The divsteps presuppose an input below the modulus and a fixed number of steps. That number is a proved bound, and it depends on the step rule.

| rule | divsteps to $f={\pm1}$, P-384 | P-521 | runs in | theorem |
|---|---|---|---|---|
| [half-delta start](07-inversion.md#divsteps) | 883 | 1,199 | main calls: [modulus.c](../code/small/c/modulus.c), [words_x86.go](../code/small/gen/words_x86.go) | count [Lean](../proofs/NistP/Inversion/Count.lean) |
| [period-three rule](07-inversion.md#divsteps-with-public-signs) | 1,014 | 1,377 | main calls: [invert52.go](../code/small/gen/invert52.go), [a64invert.go](../code/small/gen/a64invert.go) | count [Lean](../proofs/NistP/Inversion/CountThree.lean) |

To invert, it is enough to reach $f={\pm1}$; [chapter 7](07-inversion.md#step-bounds) counts the steps to $g=0$. The second rule runs more steps, but shorter ones. It is used by the shared assembly with IFMA and on AArch64, and by the amd64 assembly of the Go implementation ([by backend](07-inversion.md#implementation)). A model of the inversion that uses the step of the portable code and an update of the multi-precision values that lags by one batch of divsteps is proved correct ([Lean](../proofs/NistP/Inversion/InverseWord.lean)); in this model the steps are operations on 64-bit words and the multi-precision values are integers.

Recoding comes next. Complete formulas cost more than incomplete ones, and in a windowed $[k]P$ odd digits keep the incomplete formulas out of their exceptional cases for all odd scalars save at most one, called the exceptional scalar. A comb writes $[k]G$ as columns of table entries to add up.

| technique | benefit | assumptions | runs in | formula; theorem |
|---|---|---|---|---|
| [odd digits](06-exceptions.md#the-odd-digit-lemma), incomplete additions | 59 multiplications per six-bit window, compared to 91 with complete formulas (affine table) | prime order, a validated point, $k\ne0$, windows that meet [a size condition](06-exceptions.md#the-odd-digit-lemma), the exceptional scalar removed | main calls, with digits ±1 and [no exceptional scalar](06-exceptions.md#starting-from-2p): [curve.c](../code/small/c/curve.c); routines, with windows: [times384x.go](../code/small/gen/times384x.go); other methods: [windows.c](../code/small/c/windows.c) | exceptions [Lean](../proofs/NistP/Scalar/WindowOdd.lean), result [Lean](../proofs/NistP/Scalar/WindowSchemes.lean) |
| [signed comb](05-fixed-base.md#signed-combs) | $[k]G$ as a sum of 48 to 90 table entries, from tables of 24 to 101 KiB (in the C and Rust implementations) | full table scans | main calls: [comb.c](../code/small/c/comb.c); routines for $[k]G$ | for layouts accepted by [the layout checker](06-exceptions.md#the-layout-checker), [Lean](../proofs/NistP/Scalar/CombThm.lean) |

Points over a common denominator can be read as affine points of an isomorphic curve; adding them is cheap and involves no inversion. A comb may also merge its doublings into additions: $(R+A)+(R+B)$ equals $2R+A+B$; a parabola yields $2R+T$ in a single step.

| technique | benefit | assumptions | runs in | formula; theorem |
|---|---|---|---|---|
| [trees over common denominators](03-addition.md#levels-and-trees) | 112 multiplications for sixteen points (160 with mixed additions) | no two points that are added, partial sums included, are equal or opposite, a property the layout is checked for | main calls: [formulas.c](../code/small/c/formulas.c), [comb.c](../code/small/c/comb.c); routines: [tree.go](../code/small/gen/tree.go) | formulas for [eight](../formulas/catalogue/common/tree-8.formula) and [sixteen](../formulas/catalogue/common/tree-16.formula) points; [Lean](../proofs/NistP/Formulas/Levels/Tree.lean) |
| [doubling as two sums](03-addition.md#doubling-as-two-sums) | 39 multiplications for a column of four entries; [a tree with a doubling](05-fixed-base.md#summing-a-column) costs 40 or 41, a doubling and four sequential additions 46 | as with trees; it matters which tables are paired | main calls in the portable C and Rust, other layouts: [layouts.c](../code/small/c/layouts.c); routines with four tables: [base384x.go](../code/small/gen/base384x.go), [a64comb521.go](../code/small/gen/a64comb521.go) | [formula](../formulas/catalogue/common/column-4-prepared-31m8s.formula); [Lean](../proofs/NistP/Formulas/Common/Column4Prepared31m8s.lean) |
| [double-and-add through a parabola](03-addition.md#addition-through-a-parabola) | $2R+T$ for an affine $T$ in 17 multiplications, which fit five rounds of four; 18 with two chords | finite points with $T\ne R$ and, inside a chain, $2R+T\ne O$; $T={-R}$ is no exception | main calls: [formulas.c](../code/small/c/formulas.c), [rounds.go](../code/small/gen/rounds.go) | [formula](../formulas/catalogue/lanes/step-5r4.formula); [Lean](../proofs/NistP/Formulas/Lanes/Step5r4.lean) |
| [table without inversion](04-variable-base.md#single-table-windowed-method), six-bit digits | mixed additions; building the table involves no inversion | a doubling independent of $a$; stack space for 32 points | routines: [times384x.go](../code/small/gen/times384x.go), [times521x.go](../code/small/gen/times521x.go); other methods; main calls, for the table of a run-time comb: [comb.c](../code/small/c/comb.c) | plans of odd multiples are free of exceptions, [Lean](../proofs/NistP/Scalar/TablePlans.lean); table of the comb, [Lean](../proofs/NistP/SmallBase/Math/Plan.lean) |

In tangent coordinates the numerator of the tangent slope is carried as a fourth coordinate, and a doubling need not compute it again. The gain [depends on the curve](02-doubling.md#comparison-and-measurements). Scalar test kernels on Ice Lake, Granite Rapids and Zen 4 show the eight-multiplication form (4M + 4S) to be faster on P-384, a curve with costly reductions: the best of the standard and modified Jacobian doublings runs 1.09 to 1.12 times as long as that form. The ratio on P-521 is only 1.01 to 1.06, and the first seven-multiplication form runs in 0.93 to 0.99 of the eight-multiplication form's time.

| technique | benefit | assumptions | runs in | formula; theorem |
|---|---|---|---|---|
| [tangent coordinates](02-doubling.md#tangent-coordinates) | six reductions per doubling, down from seven, and no curve coefficient | field code that computes $ab+cd$ with one reduction | routines for $[k]P$ on P-384 in general registers: [times384x.go](../code/small/gen/times384x.go), [times384.go](../code/small/gen/times384.go); other method EIGHT | [formula](../formulas/catalogue/doubling/dbl-tangent-4m4s.formula); [Lean](../proofs/NistP/Formulas/Doubling/DblTangent4m4s.lean) |
| [seven-multiplication doubling](02-doubling.md#seven-multiplications) | 4M + 3S instead of 4M + 4S; quicker on P-521 where multiplications run one at a time, and on P-384 [in 48-bit limbs on Arm](09-field-scalar.md#64-bit-arm) (test kernel) | inexpensive additions | routines for $[k]P$ on P-521: [rows521.go](../code/small/gen/rows521.go), [a64times.go](../code/small/gen/a64times.go); other methods SEVEN, SEVEN_FIRST | [formula](../formulas/catalogue/doubling/dbl-tangent-4m3s.formula); [Lean](../proofs/NistP/Formulas/Doubling/DblTangent4m3s.lean); the [second form](02-doubling.md#other-seven-multiplication-forms), cut to fit the next row: [formula](../formulas/catalogue/doubling/dbl-tangent-uvf-4m3s.formula); [Lean](../proofs/NistP/Formulas/Doubling/DblTangentUvf4m3s.lean) |
| [addition that updates $`L`$](03-addition.md#mixed-addition-with-the-tangent-update) | $7m+11$ multiplications for a window of $m$ doublings and an addition, where standard formulas need $8m+11$; a plainer update gives $7m+12$ in nearly the same time | tangent coordinates; for the count, the second seven-multiplication doubling | the same two routines; other methods SEVEN, PAIRED | [formula](../formulas/catalogue/addition/madd-tangent-7m4s.formula); [Lean](../proofs/NistP/Formulas/Addition/MaddTangent7m4s.lean) |

The field arithmetic contributes one technique per prime.

| technique | benefit | assumptions | runs in | formula; theorem |
|---|---|---|---|---|
| [Toeplitz matrix-vector product](09-field-scalar.md#toeplitz-multiplication-for-p-521), P-521 | 54 word products instead of 81, including the reduction | 58-bit limbs, 128-bit sums | main calls: [p521.c](../code/small/c/p521.c) | identity [Lean](../proofs/NistP/Field/Products.lean), count [Lean](../proofs/NistP/Field/Counts.lean) |
| [two folds](09-field-scalar.md#reduction-for-p-384), P-384 | a reduction without multiplications or conversions | ordinary (non-Montgomery) residues | main calls: [p384.c](../code/small/c/p384.c) | [Lean](../proofs/NistP/Field/Reduce384.lean) |

The final group draws on properties of the protocol, and most of its techniques shorten the chain of doublings that has to run sequentially. A comb keeps its column steps when doublings are saved, so [it gains less](08-verification.md#a-precomputed-multiple-of-the-key) than a chain of windows from halving alone: one stored multiple makes verification 1.07 to 1.12 times as fast in the comb but 1.41 to 1.55 times as fast on a chain ([measurements](../bench/ablations/verification/README.md), without routines).

| technique | benefit | assumptions | runs in | formula; theorem |
|---|---|---|---|---|
| [ECDH from *x* alone](04-variable-base.md#ecdh-from-the-x-coordinate) | ECDH with no prior decompression | rejection of points of the twist | test kernels: [catalogue](../bench/ablations/catalogue/) | [formula](../formulas/catalogue/public/lift-from-x.formula); [Lean](../proofs/NistP/Formulas/PublicInput/XOnly.lean) |
| [half-size scalars](08-verification.md#half-size-scalars) | a chain of half the length | the point $R$ is part of the signature, as in a Schnorr signature; inputs all public | further call `fastp_check_claim`: [public.h](../code/small/c/public.h); experiment, on a chain: [chain.h](../bench/ablations/verification/chain.h) | [Lean](../proofs/NistP/Protocol/HalfSize.lean) |
| [precomputed multiple of the key](08-verification.md#a-precomputed-multiple-of-the-key) | ECDSA with its chain halved; in a comb, six multiples remove the doublings that make its bases | a reused key, whose multiples the verifier computes itself | further call `fastp_verify_multiples`; experiment, on a chain: chain.h | |
| [per-key tables](08-verification.md#per-key-tables) | a chain that nearly disappears | many uses of the key; tables built and protected by the verifier (96 to 220 KiB in C and Rust) | main calls: [curve.c](../code/small/c/curve.c) | on the code, [Lean](../proofs/NistP/Small/README.md#state) |
| [batch verification](08-verification.md#batch-verification) | a chain shared by many signatures | $R$ present in the signatures; independent weights, unpredictable to any signer; 282 KiB of space in C | further call `fastp_check_claims` | [Lean](../proofs/NistP/Protocol/Batch.lean) |

### Techniques for vector code

Unless there is independent work to fill them, vector lanes do not help. On the chain of $[k]P$ such work can be obtained by moving additions out of the chain or by scheduling a doubling in fewer and fuller rounds. Merged digits do the former by precomputing the sum of the table points of neighbouring digits, and paired windows are the case of two digits. A run-time comb does it by performing the doublings first and then summing the digits of several bases $2^{wj}P$ in lanes.

| technique | benefit | assumptions | runs in | formula; theorem |
|---|---|---|---|---|
| [paired windows](04-variable-base.md#paired-windows) | on the chain, half as many additions as with five-bit windows; on P-384 with IFMA a single six-bit table takes [3 to 5% longer](04-variable-base.md#paired-windows) than four merged digits (experiment) | two or more lanes (scalar code is slower with them); 28 and 21 KiB of stack in the two routines | routines for $[k]P$ on P-521: [paired521.go](../code/small/gen/paired521.go), [times521.go](../code/small/gen/times521.go); other methods PAIRED, TRIPLED, NINE | [Lean](../proofs/NistP/Scalar/Merge.lean) |
| [slope plane](02-doubling.md#the-slope-plane) and [run-time comb](04-variable-base.md#run-time-comb) | each doubling in two full rounds; without these it needs two and a half or three | four parallel multiplications, where they [fill the registers best](04-variable-base.md#comparison-of-the-layouts) (for P-521, paired windows are chosen on Sapphire, Emerald and Granite Rapids and on Zen 2 and Zen 3) | main calls, in every backend: [formulas.c](../code/small/c/formulas.c), [comb.c](../code/small/c/comb.c); routine with four bases: [split384.go](../code/small/gen/split384.go); other methods SPLIT, ROUNDS | doubling, [Lean](../proofs/NistP/Formulas/Doubling/PlaneDblW4m4s.lean); layouts of two to eight bases with wider digits and their exceptional scalars, [Lean](../proofs/NistP/Scalar/SplitPlans.lean); six bases with digits ±1, [Lean](../proofs/NistP/SmallBase/Math/Rows.lean) |
| [the 2M + 6S form](02-doubling.md#doubling-in-vector-lanes) | four rounds of two multiplications, without a curve coefficient; [0.98 to 1.07 times](02-doubling.md#comparison-and-measurements) the time of the better of modified Jacobian coordinates and the slope plane (test kernels on Ice Lake, Granite Rapids, Zen 4) | two parallel multiplications | routine for $[k]P$ in SVE2, in three rounds beside two products in general registers: [svetimes.go](../code/small/gen/svetimes.go); other methods SIX, NINE | [formula](../formulas/catalogue/doubling/dbl-pairs-2m6s.formula); [Lean](../proofs/NistP/Formulas/Doubling/DblPairs2m6s.lean) |
| [windows in rounds of four](03-addition.md#windows-in-rounds-of-four) | thirteen rounds for four doublings and an addition (twelve are known for an affine entry), where the shortest formulas take fifteen | four parallel multiplications | other method ROUNDS; routines, for $4R+T$: [comb384.go](../code/small/gen/comb384.go), [open384.go](../code/small/gen/open384.go) | [schedules](../formulas/catalogue/lanes/); results [Lean](../proofs/NistP/Formulas/Lanes/), rounds [Lean](../proofs/NistP/Formulas/Schedules.lean) |

The columns of a comb for $[k]G$ can be summed independently. Each lane can take a separate group of columns, and a final combination adds the results of all the lanes. A constant-time lookup scans the entire table, and several lanes can share one scan. An inversion alternates between divsteps on single words and an update of its multi-precision values, and vector lanes can carry out that update concurrently.

| technique | benefit | assumptions | runs in | formula; theorem |
|---|---|---|---|---|
| [one column per lane](05-fixed-base.md#one-column-per-lane), [final combination through parabolas](03-addition.md#addition-through-a-parabola) | tables shared among the lanes | an offset, spare bit positions, [the starting point](06-exceptions.md#starting-from-2p) or a check over all signs, ensuring that the final combination never adds equal points | main calls: [comb.c](../code/small/c/comb.c), [layouts.c](../code/small/c/layouts.c); routines with IFMA: [comb384.go](../code/small/gen/comb384.go), [comb521.go](../code/small/gen/comb521.go), [wide521.go](../code/small/gen/wide521.go) | parabola [Lean](../proofs/NistP/Formulas/MultiAdd.lean), starting point [Lean](../proofs/NistP/SmallBase/Math/Rows.lean), lanes [Lean](../proofs/NistP/Scalar/CombSteps.lean) |
| [batched table scans](05-fixed-base.md#batched-table-scans) | many lookups answered in one pass over a table | byte or word shuffles; digits known before the scan | main calls, mostly four digits per pass: [ifma.go](../code/small/gen/ifma.go), [avx2.go](../code/small/gen/avx2.go), [mulx.go](../code/small/gen/mulx.go), [a64field.go](../code/small/gen/a64field.go); routines, up to sixteen digits per pass: [a64comb.go](../code/small/gen/a64comb.go) | for byte planes (the same byte of every entry, stored together) of up to 128 entries under x86 byte shuffles, the byte that each lookup receives [Lean](../proofs/NistP/Scalar/TableLookup.lean) |
| [update overlapped with divsteps](07-inversion.md#interleaving-the-update), [ten-instruction divstep](07-inversion.md#a-ten-instruction-divstep) | short divsteps hide the multi-precision update | BMI2 for the step; any vector multiplier | main calls (the ten-instruction step in C and Rust): [words_x86.go](../code/small/gen/words_x86.go), with period-three steps [invert52.go](../code/small/gen/invert52.go) | ten-instruction step [Lean](../proofs/NistP/Inversion/PackedSteps.lean), period-three steps [Lean](../proofs/NistP/Inversion/PackedPublic.lean) |

The field arithmetic aims to issue fewer instructions on the busiest execution port. The P-521 baseline in IFMA has eleven limbs and so needs 121 limb products, or 242 multiply-adds.

| technique | benefit | assumptions | runs in | formula; theorem |
|---|---|---|---|---|
| [vector additions alongside `mulx`](09-field-scalar.md#vector-assisted-multiplication-for-p-521), P-521 | additions and carries moved off the scalar ports | limbs with spare bits; an order found by timing for the full gain | main calls in C and Rust: [mulx521.go](../code/small/gen/mulx521.go); routines: [open521.go](../code/small/gen/open521.go), [hybrid521.go](../code/small/gen/hybrid521.go) | |
| [Karatsuba-type splitting in lanes](10-field-vector.md#karatsuba-multiplication) | 96 or 75 limb products instead of 121 (P-521, IFMA) | a port that multiplications leave free | main calls: [ifma521.go](../code/small/gen/ifma521.go), [avx2521.go](../code/small/gen/avx2521.go); for P-384, [ifma384.go](../code/small/gen/ifma384.go), [avx2384.go](../code/small/gen/avx2384.go) | identity [Lean](../proofs/NistP/Field/Products.lean), count [Lean](../proofs/NistP/Field/Counts.lean) |
| [ten full limbs](10-field-vector.md#p-521-in-ten-52-bit-limbs), P-521 | 200 multiply-adds instead of 242 | other work that can run during the full carry chain | test kernel: [ten521.py](../bench/ablations/vector/ten521.py) | [Lean](../proofs/NistP/Field/TenLimbs.lean) |
| [columns summed twice](10-field-vector.md#neon-and-sve2) | products of 48- or 58-bit limbs in 64-bit SVE2 lanes, without carry flags | a rounding multiply-high; a remainder that fits a word | main calls: [twosums.go](../code/small/gen/twosums.go) | [Lean](../proofs/NistP/Field/Lanes.lean) |
| [exact products in double precision](10-field-vector.md#double-precision-floating-point) | a wide multiplier without IFMA | the rounding mode set; a range proof; not for secrets | routines for verification on P-384: [doubles.go](../code/small/gen/doubles.go) | exact splits [Lean](../proofs/NistP/Field/Fma.lean), the two routines [Lean](../proofs/NistP/Routines/Doubles/Main.lean) |
| [orders found by timing](12-search-measure.md) | on x86-64, calls without them take [up to 1.09 times](../bench/ablations/orders/README.md#orders) as long | a core like the one on which the order was found | main calls in C and Rust, and routines: [orders.txt](../code/small/gen/orders.txt) | |

### Techniques outside the calls

Some techniques have formulas and proofs but run in none of the calls. Experiments carry out [sequential additions and three-point addition](../bench/ablations/programs/README.md) in key generation, [a constant-time sum of two multiples](../bench/ablations/double-base/README.md) with a complete addition, [eight ECDH calls side by side](../bench/ablations/eight/README.md), verification on [chains with a checked recoder](../bench/ablations/verification/), square roots that [leave rare carries out](../bench/ablations/verification/roots.c), [a checked inversion in variable time](../bench/ablations/divsteps/README.md) and [an example Schnorr scheme](../examples/schnorr/). Test kernels run the formulas of [ECDH from *x* alone](04-variable-base.md#ecdh-from-the-x-coordinate), whose [Legendre symbol](07-inversion.md#legendre-symbol) is counted only. [One program](../bench/ablations/catalogue/) runs the files of the formula catalogue on the interpreter, and runs the layout files of [chapter 6](06-exceptions.md#layout-files) as whole scalar multiplications. For uses in which code size or stack usage matters more than a few percent of speed, Hamburg's ladder in four lanes is a simpler design ([chapter 4](04-variable-base.md#alternatives)); its step runs as a test kernel, and the whole ladder is counted. [Appendix C](C-dead-ends.md) lists what the main calls and the routines do not use, with the reason and the place where each runs.

## Designs of the operations

The C, Rust and Go implementations share one method for their scalar multiplications: a signed comb. On some cores, the C and Rust implementations run $[k]G$, $[k]P$ or both as routines of other designs. These routines are tested against the comb.

### Design of the C and Rust implementations

The main calls compute with a signed comb ([comb.c](../code/small/c/comb.c)) except where a routine runs. The scalar takes digits ±1, and its bit positions are laid out as a grid. Rows are grouped, with one table to a group. In any column, the positions of a group's rows, the teeth, together give an index into that table and a sign. A column therefore selects one entry from each table. On P-384, for instance, $[k]G$ in the portable backend arranges its 384 digits as 96 rows of four columns, with six rows to each of the 16 tables.

The entries of each column are summed as a tree over common denominators, for all columns in parallel. The column sums are then joined from the top column down: each step sends the accumulator $R$ to $2R+T$, where $T$ is the next column sum. A *column step* does this by the [double-and-add through a parabola](03-addition.md#addition-through-a-parabola), on sums that the final level of the trees has put at one scale, and there is no separate doubling between columns. Columns are joined in one of three ways. For each way there is an argument that, for the multiples of one point, no non-zero scalar is exceptional.

- *Start at $`2P`$.* The initial value of the accumulator is $2P$, where $P$ is the point of the comb, and the digits take [this starting value](06-exceptions.md#starting-from-2p) into account.
- *Top column.* The accumulator starts at the top column, which is kept separate from the later columns by [spare bit positions (P-521) or an offset (P-384)](06-exceptions.md#final-combination-of-eight-lanes). This saves a step.
- *Two sums.* The trees stop at four points, which give $A$ and $B$, and $(R+A)+(R+B)$ replaces the column step.

The operations differ in their numbers of tables and columns and in how entries are read ([curve.c](../code/small/c/curve.c), [layouts.c](../code/small/c/layouts.c)). The table gives columns × tables.

| operation | backend | P-384 | P-521 | join |
|---|---|---|---|---|
| $[k]G$, signing, ECDH with stored peer tables | portable | 4 × 16 | 6 × 15 | two sums |
| | mulx, words | 4 × 14 | 8 × 10 (mulx) | top column |
| | ifma, ifma128 | 8 × 8 | 8 × 11 | top column |
| | avx2 | 8 × 8 | 8 × 10 | top column |
| | neon, sve | 4 × 16 | 10 × 8 | top column |
| ECDH; the key in verification | all | 64 × 1 | 87 × 1 | start at $2P$ |
| $G$ in verification; per-key tables | ifma, ifma128, avx2 | 8 × 6 | 8 × 8 | start at $2P$; with per-key tables on P-521, top column |
| | others | 6 × 8 | 8 × 8 | the same |

In $[k]G$, and in ECDH with stored peer tables, every table is scanned from end to end (those of the peer are at a [random scale](#keys-nonces-and-messages)), and just one inversion is performed. ECDH with a new peer first runs 320 or 435 doublings in the [slope plane](02-doubling.md#the-slope-plane), which give the starting point $2P$ and, with $P$ itself, the base points of six teeth. Their table of 32 points is computed over one common denominator, which includes the random scale. A column is then one entry, read by a full scan of the table, and the call ends with the chain of 64 or 87 column steps and one inversion. Signing computes $[k]G$ and then performs a second inversion, modulo $n$; the ifma backend runs the two [as one](07-inversion.md#paired-inversions).

Verification builds the same table for the key, with no random scale, and accesses the entries of the tables of $G$ by index. The few column sums for $G$ are added to the lowest columns for the key so that one chain covers both multiples. The comparison involves no inversion modulo $p$: it tests $X=rZ^2$ and, if $`r+n<p`$, also $X=(r+n)Z^2$. Should an addition fail, each multiple is computed separately, and the results are merged by one addition that tests for its exceptional cases. With per-key tables, the tree of each column runs across both combs, and the call falls back to ordinary verification if an addition fails. The further calls with stored multiples, half-size scalars and batches use other points as teeth of such combs ([public.h](../code/small/c/public.h)).

The inversions modulo $p$ and modulo $n$ are built from [divsteps](#techniques-for-any-field-arithmetic). The steps run in general registers, and the multi-precision update uses a representation that varies with the backend.

| backends | rule | update in |
|---|---|---|
| portable | half-delta | 60-bit limbs |
| mulx, avx2 | half-delta | 30-bit limbs in vector lanes |
| ifma, ifma128 | period-three | 52-bit limbs in lanes |
| neon, words, sve | period-three | 30-bit limbs in NEON lanes |

### Design of the routines

Choosing limbs, a doubling formula, digits and a table layout defines a routine. There are sixteen: fourteen for secret scalars, and two in floating point for verification on P-384. [MACHINE.md](../code/small/MACHINE.md#routines) shows which cores run which routines; replacing the routine by the programs makes calls that run a routine take [1.04 to 1.7 times](E-results.md#routines-against-programs) as long on the server cores.

Key generation and signing use the core's routine for $[k]G$ if it has one, and ECDH uses its routine for $[k]P$. After a routine that uses IFMA, ECDH and signing compute the $x$-coordinate by a [division](07-inversion.md#division), and in signing the inversion modulo $n$ runs beside it. If a routine computes $[k]P$, or if the two routines in floating point run, verification computes its two multiples separately and adds them. It takes the multiple of $G$ from the comb if there is no routine for that multiple, and it also takes it from the comb on P-521 with IFMA. If the addition fails or the digest is zero modulo $n$, it continues as it would without routines.

A routine for $[k]P$ is built on one of [three layouts](04-variable-base.md): a single table of multiples of $P$ with six-bit digits, [paired windows](#techniques-for-vector-code), or a run-time comb with four or eight bases. The paired windows and the comb take additions out of the chain and put them in lanes. Figure A.2 compares the five routines for secret scalars on x86-64 with the shared method. In its lanes column, a cell represents a lane, and a block represents one of the elements or multiplications processed in parallel; a ring marks the lowest cost.

<img src="../figures/00-design.png" width="540" alt="A table of the designs for [k]P on x86-64, for each curve: limbs, lane assignment, doubling and layout, with a logarithmic chart of the server cost of one ECDH on an Ice Lake core when 0.03 ms and when 3 ms of other work separate calls. The shared method (doublings in the slope plane, a comb over six bases with one sign per base) runs on portable, mulx, ifma128, avx2 and ifma. Routines: on P-384, mulx uses the 4M + 4S tangent doubling and a single table, and ifma uses a run-time comb of four bases and the 5M + 3S doubling; on P-521, all with seven multiplications, mulx uses a single table, and avx2 and ifma use paired windows. Thousand cycles, the routine for mulx after the semicolon: P-384: portable 508 and 515, mulx 329 and 332, ifma128 200 and 204, avx2 302 and 807, ifma 122 and 432; mulx 277 and 281, AWS-LC 530 and 530. P-521: portable 747 and 753, mulx 488 and 842, ifma128 325 and 331, avx2 413 and 766, ifma 205 and 680; mulx 424 and 764, AWS-LC 772 and 776. The routines for avx2 and ifma are not timed on this core. On both curves, ifma is cheapest at 0.03 ms and ifma128 is cheapest at 3 ms.">

*Figure A.2. Designs for $`[k]P`$ on x86-64, and the server cost of one ECDH on Ice Lake, in cycles at the scalar clock, counted as time multiplied by the frequency of scalar code ([data](../bench/clock/results/ice-lake-8375c/pauses.csv)).*

The two folded tables below spell out every design. Each link leads to the generator's file for its routine, and the head of that file gives the digits, the argument that no addition is exceptional, and the formulas or the file that contains them.

<details><summary>Routines for [k]P</summary>

The limbs are written count × bits on the chain of doublings, and "pairs" indicates two elements processed in parallel. "Plane" refers to an opening chain of doublings in the slope plane that makes the bases, such as $`2^{96j}P`$; the part of the entry after the semicolon is the short chain that follows it. A "paired" digit consists of two five-bit digits. "By byte planes" indicates that the table is kept as byte planes, with each plane holding the same byte of every entry, so that a single shuffle can handle many lookups. The 5M + 3S form stores the slope of the previous line and two differences of $x$-coordinates in place of $L$. 2.5M + 4.5S names the seven-multiplication doubling that computes $LN'$ from squarings and updates $Z$ on alternate doublings, and 3M + 4S names the same state with $Z$ updated in every doubling. [Chapter 2](02-doubling.md#comparison-and-measurements) compares both with 4M + 3S. Tables of $P$ are built over a common denominator throughout, and building them involves no inversion.

The last column records the treatment of [the exceptional scalar](06-exceptions.md#removing-the-exceptional-scalar):

- *$n+z$*: $n-z$ is handled as the scalar $-(n+z)$;
- *combined*: a combined double-and-add formula, free of the exception, performs the last step;
- *selected*: each call computes a doubling and selects it under a mask;
- *short*: of $k$ and $n-k$, the one below $`2^{520}`$ serves as the scalar, and if it is even, $P$ is subtracted under a mask at the end;
- *none*: the layout is free of exceptional scalars.

| | limbs on the chain | doubling | digits | exceptional scalar |
|---|---|---|---|---|
| P-384, [general registers, x86-64](../code/small/gen/times384x.go) | 6 × 64 | tangent, 4M + 4S | 64 of six bits, by byte planes | $n+z$, every even $z$ below 256 |
| P-384, [general registers, AArch64](../code/small/gen/times384.go) | 6 × 64 | the same | the same | $n+102$ |
| P-384, [SVE2](../code/small/gen/svetimes.go) | 8 × 48, pairs | 2M + 6S | the same | $n+102$ |
| P-384, [IFMA](../code/small/gen/split384.go) | 8 × 48; one element in two registers | plane; 5M + 3S | 4 bases, four bits, 24 columns | selected |
| P-384, [floating point](../code/small/gen/open384.go), public data | 8 × 48 | plane; $(2R+B)+2R$ in eight rounds | 8 bases, two bits, 24 columns | combined |
| P-521, [general registers, x86-64](../code/small/gen/times521x.go) | 9 × 58, vector additions | 3M + 4S | 87 of six bits | none |
| P-521, [general registers, AArch64](../code/small/gen/a64times.go) | 9 × 58, vector additions | tangent, 4M + 3S | the same, by byte planes | none |
| P-521, [AVX2](../code/small/gen/times521.go) | 9 × 58 in halves; 18 × 29 in lanes | 2.5M + 4.5S | 52 paired | short |
| P-521, [IFMA](../code/small/gen/paired521.go) | 11, of 48 and 47 bits; one element in three registers | tangent, 4M + 3S | 52 paired, and the lowest ±1 added last | none |

</details>

<details><summary>Routines for [k]G</summary>

The teeth of a table are the bit positions indexing it, and where there is a list, its entries are the numbers of teeth of the tables, in order. An "extra set" is an eighth group of teeth with small dedicated tables, for the 19 highest bit positions, which each lane reads in one column only. The final combination adds the result $A$ of every lane to the accumulator $R$. The last column has the size of the tables in bytes.

| | tables × teeth | layout | final combination | bytes |
|---|---|---|---|---|
| P-384, [general registers, x86-64](../code/small/gen/base384x.go) | 7, 8, 7, 7 | one entry, then 13 columns of four | none | 30,720 |
| P-384, [general registers and NEON](../code/small/gen/a64comb384.go) | 4 × 8 | 12 columns of four | none | 49,152 |
| P-384, [IFMA](../code/small/gen/comb384.go) | 8 × 6 | 4 lanes × 2 columns | $4R+A$, seven rounds | 24,576 |
| P-384, [floating point](../code/small/gen/open384.go), public data | 8 × 6 | 4 lanes × 2 columns | $(2R+A)+2R$, eight rounds | 32,768 |
| P-521, [general registers and NEON](../code/small/gen/a64comb521.go) | 9, 8, 8, 9 | a pair, then 15 columns of four | none | 103,680 |
| P-521, [IFMA, four lanes](../code/small/gen/comb521.go) | 7 × 6, extra set | 4 lanes × 3 columns | $8R+A$ | 34,816 |
| P-521, [IFMA, eight lanes](../code/small/gen/wide521.go) | 11 × 6 | 8 lanes of eleven | parabolas | 47,872 |

If a row has no final combination, the doubling between columns is done as two sums, $(R+A)+(R+B)$, just as between the two columns of a lane on P-384. No scalar from 1 to $n-1$ is exceptional in these combs. The limbs in lanes follow [chapter 10](10-field-vector.md#implementation).

</details>

The ten [other methods](../code/small/C.md#other-methods-and-layouts) for ECDH use the same three layouts and run as bytecode programs on both curves and every backend: five use one table of six-bit digits, three use paired windows and two use four bases. Nine of them end with the combined step through a parabola, and SPLIT selects its result. They are meant for comparison: each sum and product is an instruction of the interpreter, so they are slower than the default on [the cores timed](../bench/results/methods.txt). For the other layouts, no check follows secrets, and the timing tests and prefetcher probes cover only the default.

## Changing parameters

A change can break properties that test vectors leave unexercised, such as an addition failing for rare scalars, an overflowing limb, or an inversion stopping one step short. That is why each kind of change comes with particular checks to be repeated.

### Changes to the C, Rust and Go implementations

After any change to the C and Rust implementations, run [`make check`](../code/small/CHECKS.md) with gcc and with clang; covering all backends needs both a core with IFMA and `make check-arm`, and `make check-all` adds the other methods and layouts, the generator and the Rust. `go run ./gen` regenerates the assembly. [program_test.c](../code/small/tests/program_test.c) checks the conditions under which [the arguments in curve.c, layouts.c and windows.c](06-exceptions.md#c-rust-and-go-implementations) exclude exceptional additions, and that each sum does not exceed the number of terms the limbs allow. Calls in C use a hash for each backend in curve.c, the backend's *stamp*, to reject a curve structure, key or peer that another version laid out differently. If the programs or tables of a backend have changed, other than those that `fastp_extend` writes, program_test.c also fails and prints the new stamp, which [stamps.sh](../code/small/tools/stamps.sh) enters.

A change of digits, tables or formulas means redoing the argument that no addition is exceptional, and any change to the code means redoing the proofs on it.

| change | to be redone |
|---|---|
| window width, range of the scalar | [the exceptional scalar](06-exceptions.md#the-last-addition), in closed form; the edge cases of [routine_test.c](../code/small/tests/routine_test.c) and program_test.c |
| comb layout, pairing, order of additions | [the layout check](../proofs/tools-schedule/SCHEDULE.md) (`make check-layouts`; [signs.go](../code/small/gen/signs.go) for the routines with IFMA, the argument at the head of the file for the others, program_test.c for the start at $2P$); in one four-table comb for P-521, [a wrong pairing](06-exceptions.md#steps-that-add-the-accumulator-twice) fails for one scalar in 4,096 |
| formula | its exceptional cases, the sign of its output, limb bounds at every use |
| limb format, a dropped carry | the [ranges of limbs](../code/small/gen/README.md#ranges-of-limbs); random tests can miss a fault, so the [certificates](14-assurance.md#verified-checkers) of the proofs must be rebuilt |
| rule or number of divsteps | [the bound](07-inversion.md#step-bounds); no test can reveal a violation |
| order of instructions | `make check-gen` (the generator refuses an order that breaks a dependence it sees) and `check-steps`; the proofs on the text; on x86-64, the probe below |

A change to a formula must be mirrored in the Rust port, in the generator's instructions `TWICE`, `STEP` and `CHORD` (the end of a [level](03-addition.md#levels-and-trees) of additions), and in the instruction `TWICE` of the portable interpreters. [formula_test.c](../code/small/tests/formula_test.c) compares the loops of the C build with formulas.c, and `make check-rust` compares the Rust implementation's programs and tables with those of the C. The routines' formulas are a separate set, in the generator's files; the generator's tests check each routine against plain arithmetic, and routine_test.c compares it with the portable code. Comments in the backend files document the limb bounds, and for the assembly the generator or its tests check most of them (`make check-gen`). After any change [the proofs](../proofs/NistP/Small/README.md) must be run again, and after a change to the Rust implementation's crate they need a new [translation](../proofs/tools-aeneas/README.md), which `make check-cosim` checks.

Changes to the x86-64 code, to the interpreter's programs or to the settings for Granite or Emerald Rapids must be [measured again on these cores](../code/small/MACHINE.md#granite-and-emerald-rapids): the placement of the code is part of the countermeasure against the [prefetcher](#processors) that they show. `check-gen` and `check-bytes` pin the x86-64 text and its bytes as a reminder. The fences that space out the multiplications of the ifma backend were placed by timing and must be timed anew when its instruction handlers change.

In the Go implementation, `go generate -C _asm` and `go generate -C _asm/arm64` regenerate the assembly, apart from two files written by hand for arm64, and [modes.sh](../go/testdata/modes.sh) runs the tests under the build modes that exercise other paths. After a change [its proofs](../proofs/NistP/GoSmall/README.md#the-check) must be run again, and compiled code has to be tested again with each version of Go.

### Another curve or processor

Another curve must have prime order, and its exceptional scalars and tables all have to be computed again. The places that use $a={-3}$ all need review: the initial tangents, point validation, decompression, complete addition and the conversions out of the slope plane. The [formula catalogue](../formulas/) flags this formula by formula.

Porting to another processor requires [the comparison of the processor model](../proofs/tools-linked/README.md) with the hardware, [the probes](../bench/uarch/README.md) that the rules of chapter 13 are based on, and the timing tests. Next comes the choice of vector width, followed by a review of the trade-offs of [chapter 15](15-worth.md).
