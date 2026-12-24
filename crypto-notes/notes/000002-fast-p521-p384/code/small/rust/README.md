# P-384 and P-521 in Rust

The crate `fastp` is the Rust implementation of [this note](../../../README.md) on fast constant-time scalar multiplication. It provides key generation, ECDH, and ECDSA signing and verification on P-384 and P-521, optionally with per-key tables for verification and with stored peer tables for ECDH, and [further calls](#further-calls) for batches and related protocols. It mirrors our [C implementation](../C.md). It runs the same [bytecode programs](../MACHINE.md) (lists of instructions without data-dependent branches for a bytecode interpreter) and the assembly that it shares with C. It also calls the assembly's [routines](../MACHINE.md#routines), each of which is a whole scalar multiplication, on the same cores as C does. A test matches the hashes of its programs and tables against those of the C implementation.

`fastp` is a `no_std` crate for Rust 1.89 or later, with no dependencies and no build script. It never allocates memory and has no global state. What its main calls (key generation, ECDH, signing and verification, with or without stored tables) compute, with and without routines, is [proved in Lean](#proofs) for all inputs, on stated premises, through the crate's translation by Charon and Aeneas. Tests of the compiled Rust check constant time and clearing build by build, and run only on x86-64 and AArch64.

[The overview](../README.md) covers the method, the security claims and [the caller's tasks](../README.md#what-the-caller-does), which apply unchanged here. It also covers the speeds, which were timed from the C implementation ([Speed](#speed) compares the two). What follows is particular to Rust.

## Use

The crate's root is [code/small](../Cargo.toml), which gives the dependency `fastp = { path = "…/code/small" }`. The following example, which also appears in [lib.rs](src/lib.rs), uses `random` as a placeholder for the system's generator:

```rust
use fastp::*;
fn draw(x: &mut Secret<66>) {
    random(&mut x.0);
    x.0[0] &= 1;
}
let w = &mut Box::new(Work::new());
let curve = P521::new(vec![0; CURVE_WORDS].leak(), w, Cpu::detect())?;
let (mut d, mut k, mut shared) = (Secret::zero(), Secret::zero(), Secret::zero());
draw(&mut d);
let point = curve.public_key(w, &d)?;
draw(&mut k); // anew for each signature
let signature = curve.sign(w, &d, &k, &[7; 64])?; // a digest of SHA-512
curve.verify(w, &point, &[7; 64], &signature)?;
draw(&mut k); // an ephemeral key
let mut seed = Seed::zero();
random(&mut seed.0);
curve.ecdh(w, &mut shared, &k, &point, &seed)?;
```

Integers are big-endian byte strings of 48 or 66 bytes. A `Point` is the pair x, y and a `Signature` the pair r, s. Keys and nonces outside [1, n − 1] are refused. A value drawn as above (on P-384 without the mask on the first byte) is outside that range with probability less than 1 in 2^190, so it is best to treat a refusal as an error.

| method of `Curve` (`P384`, `P521`) | result |
|---|---|
| `new` | writes the programs and the tables of G |
| `with` | the same with [another method or layout](#other-methods-and-layouts), for comparison |
| `public_key`, `sign`, `ecdh` | calls on a key; `sign` takes the nonce, `ecdh` a fresh `Seed` of 32 random bytes, from which it derives the [random scale](../../../writeup/04-variable-base.md#random-scale) (a random common denominator) of the tables of the peer's point |
| `verify` | checks a signature on a digest |
| `prepare_key`, `verify_prepared` | per-key tables, and verification with them |
| `prepare_peer`, `ecdh_prepared` | stored peer tables, and ECDH with them |
| `check_point`, `extend` | the test that a point lies on the curve; an `Extra`, which has [the further calls](#further-calls) |

The function `store_bypass(false)` disables speculative store bypass (SSBD) for the calling thread on Linux and Android, and fails elsewhere. No other call touches the setting.

### Choosing the backend

A *backend* (`field` in the code) is the arithmetic code for one kind of multiplier. `Curve::new` bases its choice of [the backend](../README.md#backends) on a `Cpu`, a set of features and preferences ([system.rs](src/system.rs)).

| | |
|---|---|
| `Cpu::detect` | asks the processor on x86-64 (not under NetBSD or SGX) and on AArch64 under Linux, Android and Apple's systems; elsewhere it detects nothing, and the portable code runs, without DIT on AArch64. It follows [C](../C.md#choosing-the-backend) in reporting no IFMA on Apple's systems and, under OpenBSD, no `TUNED` (the bit for routines, below) on cores with IFMA |
| `only(mask)` | drops the features and preferences outside `mask`, to force another backend. It keeps DIT, SB, AVX512 and SPACED, which govern how secrets are handled, but it does not keep `PAIRS` (more products in general registers). On Apple's cores, a mask that has `A64` (AArch64 assembly) also needs `PAIRS` ([the rule for the M2](../MACHINE.md#apple-m2)). `only(0)` gives the portable code, and `only(!Cpu::TUNED)` gives the same backend without routines |
| `prefer(bits)` | adds preferences, such as `SHORT` (the IFMA settings for Granite Rapids, where a hypervisor hides the model of the core) or `NARROW` (IFMA on 128 bits, for infrequent calls on Ice Lake and [some loads that lower the clock of later Intel cores](../C.md#choosing-the-backend), which is never detected). On AArch64 it adds only `PAIRS` |
| `from_bits` (unsafe) | for a caller that knows the features. Nothing is checked, and `TUNED` needs code that [can be read](../C.md#choosing-the-backend). The crate sets DIT only if the bit DIT is set, and the portable code clears the registers of AVX-512 only if the bit AVX512 is set |

The bit `TUNED` turns the routines on, and the other bits select [their set](../MACHINE.md#routines) ([field.rs](src/field.rs)). `Cpu::detect` sets it on cores with IFMA, on AMD cores of Zen 2 or later and on Skylake and Cascade Lake servers, in each of these cases if the core has FMA. It also sets it on Neoverse V1, V2 and N3, and, under Apple's systems, on cores with DIT. `LANES` marks Neoverse V1 and V2. On V2, detection sets both bits only if the thread's SVE vectors have 128 bits, which is the length at which the routine in SVE2 is tested and timed. The crate's documentation asks calling threads to keep this length.

`prefer` cannot set `TUNED`. Where it is set, preferences choose the set of routines. If `only` forces another backend while `TUNED` is still set, that backend runs the routines of the cores that use it. The exception is the bit `SPACED`: it bars the routines without IFMA, as they do not follow [the rule on strided loads](../MACHINE.md#granite-and-emerald-rapids).

### Further calls

`Curve::extend` writes the programs of the further calls and returns an `Extra`, which is made once and then only read. The calls are the same as in the C implementation, where [their methods and speeds](../C.md#further-calls) are given. The calls run a routine only when one of them falls back to `verify`. Their results are [proved](#proofs) for all inputs, on curves that `new` makes or `with` under a method; with assembly, its contract for their programs is a premise.

| method of `Extra` | result |
|---|---|
| `multiply` | as `ecdh`, with both coordinates |
| `public_keys8`, `sign8` | eight calls of `public_key` or `sign` that share their inversions and all fail if one fails; digests of equal length, at most 65 bytes |
| `decompress` | points from the compressed form of SEC 1 |
| `multiples`, `verify_multiples` | 2, 3 or 6 multiples of a verification key, to be kept from change; verification that uses these multiples |
| `verify_even` | the result of `verify`, computed with [half-size scalars](../../../writeup/08-verification.md#half-size-scalars-for-ecdsa) if [k]G has an even y-coordinate |
| `check_claim`, `check_claims` | whether a `Claim` (the equation [s]G = R + [h]A of a Schnorr-type signature) holds; whether every claim of a batch holds, given, for each claim, 16 random bytes that are fresh, unknown to the senders and independent of those for the other claims |

The calls `multiply`, `public_keys8` and `sign8` operate on secrets, and several of these secrets in a row are passed as `Secrets`, which is overwritten when dropped. All data in the other calls is considered public, but the senders must not know the random bytes of `check_claims` in advance.

### Other methods and layouts

`Curve::with` takes one of the ten constants of `method` for the multiplication in `ecdh`, one of `COMB_START` to `COMB_FOURS` for the layout of the stored combs, or the sum of a method and a layout. Results are independent of the choice, and under any such choice no routine runs. [The C page](../C.md#other-methods-and-layouts) describes them. Results are [proved](#proofs), with one more premise under a method on x86-64 and under a layout on every backend in assembly. Clearing is tested under methods and layouts. Nothing is proved under the sum of a method and a layout, and only `check-cosim` runs two of them. The timing of the Rust code is neither proved nor tested under any method or layout.

### Memory

All memory comes from the caller. Threads may share one curve and one key, given a separate `Work` (the work area, a call's scratch memory) per thread; the documentation of `prepare_key` in [curve.rs](src/curve.rs) explains how. A curve refuses a `Key` or `Peer` whenever its `Cpu` selects a different backend or its layout of combs is different.

| memory | KiB | |
|---|--:|---|
| curve, `CURVE_WORDS` | 320 | written once by `new`, then only read |
| `Work` | 70 | one call at a time; large for a stack |
| `Key`, `KEY_WORDS` | 220 | public; to be kept from change |
| `Peer`, `PEER_WORDS` | 81 | holds its seed: secret, and to be kept from change |
| `Extra`, `EXTRA_WORDS` | 65 | written once by `extend`, then only read |
| room of `check_claims`, `ROOM_WORDS` | 264 | one call at a time |
| stack of a call | under 21 (`check_claims` 26), with routines up to 56 | `new` takes 40 unoptimised; calls rely on the compiler's stack probes |

## What the caller does

Besides [the duties of every caller](../README.md#what-the-caller-does):

*Copies.* Dropping a `Secret`, `Seed` included, or a `Secrets` overwrites it, but a move leaves the old location unchanged. Fill secrets in place, where they will stay. A `Peer` clears its tables and seed when dropped. Pass it a slice or a `Vec`, since moving an array leaves copies behind. After `ecdh` or `multiply` has finished, values at the random scale can still be in the `Work`, from which the seed can be recovered, and this rules out ever using a seed for a second call.

*Inputs.* They are passed by shared reference and may be [read more than once](../../../writeup/13-constant-time.md#inputs-and-global-state): by `decompress`, `multiples`, `verify_even`, `check_claim` and `check_claims`, by verification that falls back, and when tables are written. Copy them out of memory that another party can write.

*Signals.* None of the calls clears an alternate signal stack. A program that uses one blocks signals around calls that handle secrets, in the way the documentation in [lib.rs](src/lib.rs) illustrates, or else clears that stack afterwards ([limits](../README.md#clearing)).

*Store bypass.* If [the table of processors](../README.md#what-the-caller-does) asks for SSBD, call `store_bypass(false)`, preferably at the start of the process, because the threads and programs that the process starts inherit the setting.

## Building

On AArch64, run `sh ../parts/join.sh` in `code/small` once first: it [joins the assembly](../../parts/join.sh).

Constant-time execution and clearing both depend on the build, which makes the settings below mandatory wherever the crate handles secrets.

- *Optimisation on, overflow checks off.* An unoptimised build leaves secrets behind on the stack, and overflow checks branch on values derived from them. Development profiles need the same settings, `opt-level = 3` and `overflow-checks = false`, in `[profile.dev.package.fastp]`.
- *Optimise the calling crate.* `Curve`'s methods are generic, which means they pick up the optimisation level of whichever crate calls them.
- *x18 on AArch64.* Any build that reserves x18 with an option (`-Zfixed-x18`, shadow call stacks) must turn on the `fixed-x18` feature.
- *SVE without SVE2.* Build for such cores with SVE turned off, as Arm's list for DIT does not cover SVE on them.
- *One stack.* Under SafeStack (`-Zsanitizer=safestack`), the portable code can leave secrets on the second stack, as [the portable C does](../../../writeup/arguments/builds/out/clearing.txt), and the crate cannot detect whether the option is set.
- *Per-build testing.* Rerun [the checks](#tests) for each combination of compiler, target and flags.

The feature `asm`, enabled by default, brings in the assembly on 64-bit Unix targets for x86-64 (not Cygwin) and little-endian AArch64, with SSE2 or NEON enabled. Builds without the feature, and all other targets including Windows, fall back to the portable code. Linking two versions of the crate with fat LTO fails when the assembly is included.

On targets other than x86-64 and AArch64, the barrier that hides values from the optimiser is merely a hint (`black_box`), registers are left uncleared and nothing was timed. On RV32, [carries compile to branches](../../../writeup/A-lifting.md#build-and-memory-requirements).

## Speed

Back to back, with the assembly, the crate's running time on the server cores of [the overview](../README.md#speed) is 0.91 to 1.06 times that of the C implementation in verification with per-key tables and 0.99 to 1.02 times in the other main calls (run *beside* of [small.csv](../../../bench/results/small.csv)). `cargo run --release --example bench` measures the time of back-to-back calls.

## Secrets

[The claims of the overview](../README.md#security-claims) apply, with the limits below. Constant time and clearing in compiled Rust depend on [the build](#building).

### Constant time

Taint tracking flags no secret-dependent branch or address except the branch on the status that the call returns ([results](../../../bench/ct/README.md#taint-tracking)). Compiled code has two remaining gaps. To move secrets, rustc emits instructions absent from the vendors' lists of constant-time instructions, and compiled code, unlike the assembly, does not respect [the rules on loads](../../../writeup/A-lifting.md#rules-on-loads). Use the assembly on Zen 3 to Zen 5 and on Ice Lake. On x86-64, every build of the crate starts calls on keys and nonces with 64 stores of zero, which are [intended](../../../writeup/13-constant-time.md#the-rule-on-loaded-words) to push the caller's copy of the key out of the store queue.

### Timing tests

The tests compare classes of special keys and nonces with random ones, and random inputs among themselves. The crate's results with the assembly are the ones in [the overview](../README.md#timing-tests). The portable Rust, built by rustc 1.99.0-nightly, gives the following results:

- *Classes.* Two classes, the values 2 and −2 modulo n, differ by 3 to 5 cycles in key generation and signing on P-384 on Zen 3 under SSBD, in one run. Two more rows there are undecided.
- *[Long series](../../../bench/ct/README.md#long-series) of key generation and signing.* Under SSBD, random inputs differ among themselves by 1.2 to 3.4 cycles on Zen 3 on both curves and on Zen 4 on P-521. None differs without SSBD, at limits (sizes flagged half of the time) of 0.3 to 1.6 cycles, and none differs on Zen 5 (0.2 to 0.7).
- *[Single processes](../../../bench/ct/README.md#single-processes).* Ten of 2,240 vary on Zen 3, by 6 to 57 cycles, and half of them are under SSBD. Four of 2,016 vary on Zen 4, by 4 to 12 cycles, and all of them are without SSBD.

### Data-dependent prefetchers

Enable SSBD on Granite and Emerald Rapids [whether or not the assembly is used](../README.md#data-dependent-prefetchers). The prefetcher of these cores acts on loops of eight-byte loads at a constant stride, and such loops occur in the portable Rust and in part of the code that moves points at the [random scale](../../../writeup/04-variable-base.md#random-scale) into tables. The table shows where [the probe](../../../bench/ct/README.md#granite-rapids) observes loads from address-like words of keys and nonces in the portable Rust. A trained run is scored if the line at such an address is found in the cache after more than a quarter of its 16 calls.

| prefetcher | Granite Rapids | Emerald Rapids |
|---|---|---|
| untrained | none of 1,344 runs | none of 1,344 runs |
| untrained, with the stack moved through 1 MiB | one of 42 | none of 42 |
| trained by other code on the core | all eight kinds of call | all eight kinds of call |
| trained, under SSBD | none of 365,568 runs is scored (a few show a line after one of their 16 calls) | none of 21,504 runs is scored |

With the assembly, the untrained probe finds one case. It is in the backend mulx on P-521 on Granite Rapids and appears in 5 of 240 processes of a deeper sweep over 5 KiB of the stack. We have not traced its cause. After training, the probe also finds such loads in mulx and avx2 ([overview](../README.md#data-dependent-prefetchers)).

Code that runs after a mispredicted indirect branch could also load from a key. The portable interpreter makes its calls and jumps directly, so that no such branch has a key at hand. To that end, the interpreter is compiled inside the crate, because rustc calls exported functions through a table, and it selects instructions without a table of jumps ([words.rs](src/words.rs)). The call of the assembly, the calls of `memset` and `memcpy`, and returns are still jumps by address. `make check-rust-steps` fails if a jump by address has a key or nonce as its first argument.

### Clearing

At the end of a call on secrets, the assembly clears the secrets in the `Work`, the registers that it uses and 16 KiB of stack, below the frames of a routine if one has run ([details](../MACHINE.md#clearing)). Clearing in compiled Rust is best effort. If its `Cpu` has the AVX512 bit, which `Cpu::detect` sets on cores with AVX-512 (not under NetBSD or SGX), the portable code on x86-64 clears vector registers 16 to 31 and the mask registers. On AArch64 the crate zeroes x18 before each assembly call, so that a signal during the clearing cannot save a word of a table from it, and when the portable code clears registers. It does so on Linux (but not on Android or OpenHarmony), FreeBSD, NetBSD, OpenBSD and bare metal, unless `fixed-x18` is set.

[The tests with signals](../../../bench/ct/scan/README.md#signals-in-c-and-rust) find no word left on the call's stack, other than public results, that depends on a secret.

## Proofs

The same claims for C, Rust and Go stand side by side in [the overview](../README.md#proofs).

Two sets of Lean theorems cover the crate, one about its translation by Charon and Aeneas and one about its LLVM IR. Lean's kernel checks both from the three standard axioms. The machine code rustc emits has tests but no proof. In what follows, a *stand-in* for the assembly is a function that replaces each call into the assembly and has the properties proved for that call.

| | read from | statement |
|---|---|---|
| results | the crate as [Charon and Aeneas](../../../proofs/NistP/Small/Aeneas/README.md) translate it | `new`, the main calls (with every set of routines), `with` under the ten methods and the five layouts, `extend` with the further calls and the small functions on points, signatures, secrets and `Cpu` return the result of their specification in Lean for all inputs, without panic or overflow. The specification of the main calls is tied to the standards. The definitions of results (except `multiples`; keys and nonces in range), valid signatures and true claims that the further calls share with C are also tied to the standards. Not covered: detection, `fmt`, `store_bypass`, `with` under the sum of a method and a layout, and further calls under another layout |
| results again, and detection | LLVM IR | `new`, the main calls and the small functions other than `clone`, `eq`, `bits`, `from_bits` and the drop of `Secrets`, in [listed cases](../../../SOUNDNESS.md#c-and-rust-as-text-or-ir) (`new` with the assembly for every `Cpu`), with a stand-in for the assembly. With routines, under the premise that they multiply; this is proved for the same programs, and the premise is matched with those theorems by reading. Detection in its Linux build. On x86-64 cores with the features of mulx, the value is 0 or in a range listed for the vendor and model; that the bits which depend on these are in fact set is covered on eleven samples |
| constant time | LLVM IR | `public_key`, `sign`, `ecdh` and `ecdh_prepared`. With a stand-in for the assembly or for the portable interpreter (the bytecode interpreter written in Rust): on one curve for each backend and set of routines, with any values of [the public words](../MACHINE.md#assembly-interface) CPU, MODE and PACE that it passes to the interpreter, for digests of up to 72 bytes, and with the curve's storage at one position per backend. With the stand-in for the portable interpreter, digests over 65 bytes on P-521 count as public. With the portable interpreter itself: in listed cases |
| clearing | LLVM IR | no key, nonce, digest or seed in the work area or in local objects (in the portable code, those outside the interpreter), in the same cases with a stand-in and in listed cases with the portable interpreter itself (without `asm`, and limited to `ecdh` and `ecdh_prepared`), with a P-521 digest of over 65 bytes counted as public; with a stand-in, given that the interpreter clears its own memory. Values derived from the random scale may stay; registers, spills and stack are tested |

*Premises of the first row.* Curve, key and peer come from calls that the row covers (under a layout, key and peer from the curve that uses them) and are not modified. `as_mut` and `as_ref` see the same words in their storage, which is shown for arrays and for models of `Vec` and `Box`, but not for `&mut [u64]`. If the assembly is used, the loaded code is the assembled text, each call into it is a run of the processor model in Lean, and, in the further calls, under another layout or under another method on x86-64, the assembly obeys the contract of its programs. `make check-bytes` finds the crate's assembly byte-identical to the C implementation's in release builds for ELF. For `verify_multiples`, the points are the multiples of the key, as `multiples` is proved to write them. The row trusts Lean, the specification, rustc, Charon, Aeneas, their models of core and [a few models of ours](../../../proofs/NistP/Small/Aeneas/README.md#what-is-trusted), and, if the assembly is used, the processor model. `check_claims` accepts true claims; otherwise it accepts a group (up to 83 claims of the batch) only if the group meets a weighted equation, and a group with a false claim meets that equation for at most one in 2^128 of the random strings; no single theorem states the bound for a whole call.

*The IR.* The last three rows are about the IR that rustc 1.89 emits before optimisation, with some inlining and a few simplifying passes already applied. It comes from cargo's release build for Linux without overflow checks or `fixed-x18`, and for the build without `asm` only x86-64 is read. The rows read it in our model of LLVM IR at one address layout ([assumptions](../../../proofs/NistP/Small/README.md#assumptions-in-the-ir-model), [scope](../../../proofs/NistP/Small/README.md#scope-of-the-statements-on-timing-and-residual-data-in-the-ir)). They [trust](../../../proofs/NistP/Small/README.md#what-is-trusted) rustc, the scripts and parser that bring the IR into Lean and the drivers around it, which stand for callers, and, where a stand-in takes the place of the interpreter, that a call acts as the stand-in does. The text that a routine for [k]G loads ahead of use is modelled as zeros on both curves. For the four calls on secrets, separate theorems treat its words as secret. A listed case of the second row fixes the compiler switches, the target, the digest length, the bits of the `Cpu` (with a detected value for each set of routines, and for Apple's a value found by reading), and the offsets within a cache line at which curve, key or peer is stored; the work area, the `Work`, is always aligned. Among the further calls, the IR is read for `extend`, `multiply`, `public_keys8` and `sign8` in listed cases, in which the words CPU and CHOICE are free but PACE with IFMA and MODE on AArch64 take listed values; on mulx for P-521, the properties of their stand-in are a premise. For the timing of these calls the IR is read only with a stand-in for either interpreter.

*Statements on timing and clearing.* Most compare two terminating calls that have the same status and the same public output and, if the statement holds for any feature word or is about further calls, also the same prior contents of the output. Some statements, which hold for one feature word per backend and set of routines, require only that the calls have the same status. These statements assume [facts established by reading](../../../proofs/NistP/Small/README.md#scope-of-the-statements-on-timing-and-residual-data-in-the-ir), including that the interpreter writes only to its memory and its output. For runs that build a peer's tables at the random scale, the timing proof is limited to `ecdh` in the portable code. For the calls that store the 64 zeros and the call that clears x18, the statements establish that the stores precede the run on secrets, also after the run that reads the digest, and that x18 is cleared at some point between a run of the assembly and the one before, in the calls on secrets and `prepare_peer`; they do not establish what the calls do. [A separate theorem](../../../proofs/NistP/Small/A64/Inline.lean) shows that the inline assembly which clears registers on AArch64, including x18, leaves zeros in builds with NEON where the crate clears x18.

The theorems, their trusted base and [their limits](../../../SOUNDNESS.md#limits-for-the-c-and-rust-implementations) are given in [SOUNDNESS.md](../../../SOUNDNESS.md#c-and-rust-implementations).

## Assembly

The crate includes the files in [asm/](../asm/). [MACHINE.md](../MACHINE.md) describes the assembly and its interface, [gen/README.md](../gen/README.md) the generator and the unusual instructions.

## Tests

From code/small, `make check-rust` runs the crate's tests. The tests silently skip a backend that the host cannot run, unless `FASTP_REQUIRE` names it. Additional targets:

- `check-rust-combs` and `check-methods` repeat the tests under the other layouts and methods, without tracing secrets.
- `check-rust-steps` and `check-rust-taint` trace secrets through the compiled code. `check-rust-steps` follows every backend and set of routines that the host can run, as in C. `check-rust-taint` runs only on the portable code and the neon backend, under [a patched valgrind](../CHECKS.md#valgrind-for-check-taint).
- `check-cosim` runs the Lean translation alongside the code that rustc emits and compares the two. For the other methods and layouts it compares their programs and a round of main calls on the portable interpreter.

[CHECKS.md](../CHECKS.md) documents these, along with the targets for coverage, Miri, Kani and other processors. Miri leaves out the further calls and the other methods.

[The overview](../README.md#tests) lists the tests of C, Rust and Go by kind.

## Reading order

| files in src/ | |
|---|---|
| [lib.rs](src/lib.rs), [curve.rs](src/curve.rs), [public.rs](src/public.rs) | the interface, the operations and the further calls |
| [machine.rs](src/machine.rs), [formulas.rs](src/formulas.rs), [comb.rs](src/comb.rs), [layouts.rs](src/layouts.rs) | the bytecode interpreter (called `machine` in the code), the group law, tables and sums, the layouts of combs |
| [windows.rs](src/windows.rs), [chains.rs](src/chains.rs) | the other methods for ECDH; chains.rs is written by [the generator](../gen/README.md) |
| [words.rs](src/words.rs), [p384.rs](src/p384.rs), [p521.rs](src/p521.rs), [modulus.rs](src/modulus.rs) | the portable interpreter and its arithmetic |
| [field.rs](src/field.rs), [ifma.rs](src/ifma.rs), [avx2.rs](src/avx2.rs), [mulx.rs](src/mulx.rs), [neon.rs](src/neon.rs), [routines.rs](src/routines.rs) | the choice of backend and of routines, and the layouts of the backends in assembly; routines.rs is written from the C by [routines-rust.py](../tools/routines-rust.py) |
| [system.rs](src/system.rs), [x86_64.rs](src/x86_64.rs), [aarch64.rs](src/aarch64.rs), [other.rs](src/other.rs) | the unsafe code: the call of the assembly with what it assumes, barriers, clearing, detection |

The other files in src/ are tests, as are those in [tests/](tests/).
