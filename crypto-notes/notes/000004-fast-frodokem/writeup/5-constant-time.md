# 5. Constant time

This chapter sets out the evidence that the running time of an operation of our Rust crate is independent of secrets ([terms](names.md)). The argument comes in three parts. Lean proves that the branches and addresses of the assembly routines do not depend on the data. We test the same for the compiled Rust around those routines. That leaves an assumption which vendors guarantee only in part, namely that the processor executes a given sequence of instructions in a fixed time for any operand values. This is why we compare the instructions in use with the vendors' lists, time the multiplications and unlisted instructions in the routines, and time the routines and complete operations on twelve processors. Down to the test's limits, complete operations show no dependence on their inputs.

Some processors have data-dependent behaviour that escapes every rule on branches and addresses. The table lists five such effects on the cores we measure, most of them a matter of a few cycles, and one that is not tested here.

| Processor | Effect | Treatment |
|---|---|---|
| Ice Lake | [vector multiplications](#multiplications-and-mxcsr) depend on their operands | removed by setting MXCSR as Intel recommends |
| Zen 3, Zen 4 | [a load can transiently return another word](#loads-on-zen-3-and-zen-4) | avoided in the routines and in the long loops of the compiled Rust |
| Ice Lake | [the time of a reload](#reloads-on-ice-lake) depends on whether the stored words repeat | not avoided; not seen in a decapsulation at limits of 8 to 19 cycles |
| Granite and Emerald Rapids | signs of a [data-dependent prefetcher](#data-dependent-prefetchers) | left to the application, which can disable speculative store bypass (SSBD), best for the whole process |
| not tested here | a load can [pass an earlier store](#store-bypass) and return an older, secret word | left to the application, which can set SSBD |
| ten of the twelve | the C library's [allocator](#the-allocator) transiently follows words at the ends of a live block | the ends of the crate's blocks of secrets stay unused |

The last section describes how secrets are cleared after a call. The claims do not extend to faults, power, electromagnetic emanation, clock frequency, data-dependent prefetchers or other forms of speculative execution.

## Secret and public values

Expanding A accounts for a large share of every operation, and no secret enters it. The matrix A, its seed seedA, the [tables F and G](../README.md#sharing-the-first-two-aes-rounds) for the first two AES rounds, the public key, its hash pkh, the ciphertext, and the salt are all public.

Key generation's secrets are S and E, the seeds seedSE and z, and s, the value substituted for the derived key when a ciphertext is rejected. Those of an encapsulation are the message, the keys derived from it, and the noise S′, E′ and E″. To these, a decapsulation adds the re-encryption and the result of comparing it against the ciphertext. These values pass through the noise streams, the sampler, the multiply-adds, the hashes, the message encoding and decoding, and the comparison.

## Branches and addresses

Sampling, multiplication by secrets and the Keccak rounds take place entirely inside the assembly routines. For each of the 40 routines a Lean theorem states that, under the [conditions on sizes and buffers](../SOUNDNESS.md#assembly-routines), the sequence of instructions that the routine executes and of addresses that it accesses is determined by the arguments, the code address, the stack pointer and the return address alone. Two calls that differ only in the data in memory therefore make the same accesses and jumps, at the same addresses and in the same order. These are claims C2, C4 and C5 of [SOUNDNESS.md](../SOUNDNESS.md), and [lean/README.md](../lean/README.md) explains the form of the theorems.

Apart from the [declassified values](#declassified-values) below, the Rust source never branches on a secret. It copies, adds, masks and shifts by public counts. It chooses between two values under a mask that passes through an empty assembly block, which hides the mask's range from the optimizer. The formulas for the masks are those of AWS-LC. Decapsulation compares the ciphertext with its re-encryption one word at a time, collects the differences in a single word, and turns that word into a mask that picks either the derived key or s. Every ciphertext of the right length produces a shared secret, and the code path is the same whether it is accepted or rejected.

Because a compiler might still emit a branch for such a selection, we test the binaries (claim C12) in two ways.

The [branch and address check](../tools/ct/README.md) runs 138 cases, which span all twelve parameter sets, in eleven processor configurations and four builds, examining each case in three ways. Valgrind executes the linked library with all inputs marked secret and reports any branch or address that depends on them. A tracer steps through the library under different secrets, tracking the branches taken and the addresses accessed; the traces must agree. A second run of the tracer compares values. Outside the routines, any instruction that computes on a value differing between secrets must be one of those allowed in [expected.toml](../tools/ct/expected.toml); no shift count may differ; and MXCSR and DIT must be set as [described below](#instruction-timing). Every case [passes](../results/taint-compiled.txt), and each of the 342 planted faults is reported. Valgrind does not execute AVX-512, VAES or SHA-3 instructions: under it, other routines or stubs stand in for those that use AVX-512 or SHA-3, and the configuration with VAES alone is left out; the tracer runs every routine. The result holds, within the tools' [limits](../tools/ct/README.md#limitations), for this compiler and these builds. A [search](../../../tools/ct/cmov/README.md) of the library's x86-64 release builds, which lack the generic `_with` methods, also finds no conditional move from memory, whose load a processor may skip.

[Taint tracking](../bench/ct/README.md#taint-tracking) covers the x86-64 code that Valgrind cannot run. It tracks each secret byte through the release build with no routine substituted, single-stepping the seven x86-64 configurations on a processor with AVX-512. Across all twelve parameter sets, the only secret values that reach a branch or an address are the declassified ones, and every vector multiplication on a secret runs with the MXCSR setting. A branch planted at the entry of each of the 24 x86-64 routines is reported.

### Declassified values

Three values derived from secrets do influence branches or addresses.

- seedA, a hash of z. It begins the public key and, in the AES parameter sets, indexes a table in the key schedule.
- Whether a read from the random source failed. A read for key generation or encapsulation that is all zero, or that contains 16 aligned zero bytes, is rejected, and the caller receives the error.
- Whether a private key loads. The caller learns the outcome; a rejection's timing also reveals which check failed.

A stored private key must be authenticated, and the check must pass before the key is loaded. Loading a key in the draft's encoding verifies its length and its pkh, and checks that all entries of Sᵀ lie in [−d, d], where d is 12 for n = 640, 10 for n = 976 and 6 for n = 1344. It does not check that Sᵀ belongs to the public key. An attacker who can modify the stored bytes, and observes only whether the modified key works, can recover Sᵀ one entry at a time by either of two methods.

- Flipping bits, as permitted by an unauthenticated stream cipher. Applying a mask m to an entry v yields a key that loads if and only if v ⊕ m is in range. For any other value w, some mask accepts one of v and w and rejects the other. Were there no such mask, x ↦ x ⊕ v ⊕ w would map the range to itself and split its elements into pairs, yet the range contains 2d + 1 of them. Recovering an entry needs about 5, 4.6 and 3 loads at the three sizes, never more than 9. The attack relies on the range check. Decapsulation needs a check of this kind, because the [contracts of the Arm products](../SOUNDNESS.md#assembly-routines) require entries of absolute value at most 12.
- Overwriting an entry with a guess. If the guess is wrong, eight entries of C − B′S move by a multiple of eight entries of B′. Because the B′ entries look uniform, a valid ciphertext keeps decoding correctly with a probability of only about 2⁻¹⁶, 2⁻²⁴ or 2⁻³² at the three sizes. About 5, 4.2 and 2.8 guesses are needed per entry. The attack requires nothing beyond a decapsulation's outcome.

The test [stored_key.rs](../code/tests/stored_key.rs), run with `--ignored --nocapture`, recovers the entire matrix by both methods at each of the three sizes and prints these counts.

The six salted sets also allow a generated key to be saved in seed form: s, seedSE and z, followed by pkh. Loading reruns key generation and compares the hash, which rejects an altered seedSE or z. S and E depend on seedSE alone, so an altered z gives matrices A₁ and B₁ with B₁ − B = (A₁ − A)·S, an equation without noise. The recomputed public key, apart from seedA, is therefore treated as secret until its hash matches, and wiped otherwise. In the AES sets a rejected seed leaks seedA, a hash of its z, because seedA is computed before the outcome is known. Neither form detects a change to s.

## Instruction timing

The theorems concern addresses and branches, and exclude secrets from [a few named operands](../lean/README.md#form-of-the-theorems), divisors for instance. They make no claim about cycles. Constant time follows from them on a processor on which every instruction takes the same time whatever its operands.

### Vendor guarantees

Intel publishes a [list of such instructions](https://www.intel.com/content/www/us/en/developer/articles/technical/software-security-guidance/resources/data-operand-independent-timing-instructions.html); we use the version dated 10 May 2022. From Ice Lake on, the list applies under a mode, DOITM, that the operating system sets and a library cannot. `VPDPWSSD`, the multiply-add of the matrix products on AVX-512 VNNI, is not on the list. We know of no equivalent list from AMD.

Arm's list holds in DIT mode, which a library can switch on. On cores reported to have DIT, key generation, private-key loading, encapsulation and decapsulation set it if it is clear, wait at the barrier `dsb nsh; isb`, and restore the original setting when they finish. The sequence costs 8 to 19 ns, as timed in [note 000002](../../000002-fast-p521-p384/writeup/13-constant-time.md#dit-and-landing-pads-on-arm). A closure supplied by the caller does not run under DIT. The crate learns of DIT from Linux's `AT_HWCAP`, or from the word passed to `init_from_hwcap`. Where that word omits DIT, the operations run without the mode and report nothing, unless the build enables the target feature `dit`, in which case the crate refuses the processor. Neoverse N1 lacks the mode, so none of its instructions is covered.

### Multiplications and MXCSR

The multiplications matter most, since the secret matrices are among their operands. Intel [documents](https://www.intel.com/content/www/us/en/developer/articles/technical/software-security-guidance/best-practices/mxcsr-configuration-dependent-timing.html) that on some processors the timing of a vector multiplication varies with its operands unless the control register MXCSR contains 0x1FBF, its default value with all six status flags set. A library can set this value. Key generation, encapsulation and decapsulation load it before their products on every x86-64 processor, fenced as Intel prescribes, and restore the register before returning. Code that calls the routines from outside this crate must do the same, and must also set DIT on Arm.

[tools/optime](../tools/optime/README.md) times short loops that repeat one instruction, over 120 operand patterns, on the benchmarks' eleven processors. For each loop it reports the spread between the fastest and the slowest pattern, and whether the differences recur across the two halves of the samples. With MXCSR at its default value, `VPMULLW`, `VPMADDWD` and `VPDPWSSD` have operand-dependent timing on Ice Lake in loops that end with a fence. The table gives the [largest spreads](../tools/optime/RESULTS.md#multiplications-on-ice-lake) in cycles.

| Ice Lake | one instruction | eight instructions |
|---|---|---|
| `VPMULLW` | 1.5 | 3.1 |
| `VPMADDWD` | 1.5 | 3.8 |
| `VPDPWSSD` | 1.7 | 4.4 (4.8 in a [second run](../tools/optime/raw/reruns/ice-lake.txt)) |
| all three, MXCSR set to 0x1FBF | 0.02 | 0.24 |

On operands like those of a product, random words against noise samples, `VPMULLW` and `VPMADDWD` keep their full spread, and the largest spread that recurs for `VPDPWSSD` is 0.16 cycles. No difference recurs when MXCSR is set. [Note 000002](../../000002-fast-p521-p384/writeup/13-constant-time.md#mxcsr-dependent-timing) reports the same effect for other multiplications.

On the other seven x86-64 processors these loops show no operand dependence under either value of MXCSR. Even so, the crate sets it on every processor, because Intel's document covers more than these loops do. A difference between patterns adds to the spread, so the spread bounds it, up to the noise. [With MXCSR set](../tools/optime/RESULTS.md#spreads-under-the-guard), 98% of the loops with one multiplication spread by 0.03 cycles or less and the noisiest by 0.3; loops with eight spread by up to 0.4 cycles on Intel and 1.4 on Zen 5. As a control, a delay of 0.025 cycles planted in an addition loop is detected on all eleven processors.

### A variant without `VPDPWSSD`

If every `VPDPWSSD` is replaced by `VPMADDWD` and `VPADDD`, all the multiplications that remain are on Intel's list. [bench/alt](../bench/alt/README.md) builds a copy of the crate with this substitution. The copy passes liboqs's known answers and the crate's tests, apart from two that compare the routines' bytes and text with the crate's. Its routines are not proved. The [slowdown](../bench/RESULTS.md#without-vpdpwssd--more-cycles) is greatest on Intel, where the extra additions compete for ports that AES and the multiplications already occupy.

| Operation | Additional cycles |
|---|---|
| 976-AES on Granite, Emerald and Sapphire Rapids | 25 to 32% |
| 976-AES on Ice Lake | 10 to 20% |
| 976-AES on Zen 4 and Zen 5 | 6 to 12% |
| 976-SHAKE, where Keccak dominates | 1 to 6% |

### Other unlisted instructions

A few more x86-64 instructions that are [not on Intel's list](../bench/ct/results/taint-forms.txt) act on secrets or on values derived from them, namely byte swaps, moves, broadcasts, an exclusive or and rotations by constants. The table lists those in the release build, except the C library's `memcpy`. Apart from these and `VPDPWSSD`, the file names the branches on declassified values, the copy inside the test adapter (`MOVSB`), and `VMOVAPS` and `VPBROADCASTQ` from a register, which handle seedA where an operation derives it from z.

| Where | Instructions |
|---|---|
| routines | `RORX`, and the loads `VPBROADCASTD` and `VPBROADCASTQ` |
| Rust, as Rust 1.99 compiles it | `MOVBE`, `VMOVUPS`, `VXORPS`, the load `VPBROADCASTQ`, and `VPBROADCASTD` from a register |

On Arm, the `dot` variants of the products multiply secrets with `SDOT`, marked as data-independent in the 2026-03 release of Arm's instruction pages but not in the 2024-03 release. The crate uses these variants only on N1, which has no DIT mode in any case. The compiled Rust moves some secrets between register files with `FMOV`, for which [note 000002](../../000002-fast-p521-p384/writeup/13-constant-time.md#dit-and-landing-pads-on-arm) finds no guarantee.

tools/optime times `RORX` and these broadcast loads on the eight x86-64 processors, together with `MLA` and `SDOT` on the three Arm processors, and finds no dependence on their operands. With MXCSR set, or DIT on cores that implement it, the spread is at most 0.01 cycles in 87% of the loops on x86-64 and 83% on Arm, and 0.3 in the noisiest. With MXCSR at its default value, one broadcast load on Zen 4 shows a recurring difference of [0.004 cycles](../tools/optime/README.md#output), which four further runs do not confirm. Ice Lake's multiplications show a large effect only in loops that end in `LFENCE`, and there is no evidence that the Arm loops would expose a delay of that kind. The other instructions named here are not timed individually.

## Statistical timing tests

The [timing test](../bench/ct/README.md#the-timing-test) covers the routines, the compiled Rust and the processor together. It compares special secrets with random ones, following Reparaz, Balasch and Verbauwhede, ["Dude, is my code constant time?"](https://eprint.iacr.org/2016/1123) (DATE 2017), repeats each finding in fresh processes and reports a detection limit (the shift in cycles that it flags nine times in ten). Key generation, private-key loading, encapsulation and decapsulation are timed in each of the six FrodoKEM sets. The test also times, in isolation, the routines on secrets, at n = 640, and the short functions around them: decoding, encoding, comparison, selection, the range check and the hashes. It runs on the benchmarks' eleven processors and Zen 2, and takes times from the constant-rate counter, converted to cycles.

No whole operation differs. The [limits](../bench/ct/README.md#results) are 2 to 36 cycles for loading a stored key and 8 to 207 for the other operations at 640-AES. They grow with the length of an operation, to 21,300 cycles at 1344-SHAKE, and stay within 0.4% of its time. The short calls have limits of 0.02 to 1.6 cycles, and the x86-64 products that expand A by AES limits of 6 to 212. As controls, the test detects a planted ciphertext comparison that stops at the first difference, on all twelve processors at 640-AES and on eight at 1344-SHAKE. With MXCSR at its default value, it detects Ice Lake's effect in a product, 0.2 cycle out of 1,400, though not on every machine.

In routines and short functions, small [differences](../bench/ct/README.md#differences) between special inputs and random ones recur on two cores. On Zen 5 the products run up to 0.2% faster on matrices whose entries are equal, largely zero or of one sign, and the range check differs by 0.1 cycle. These differences are absent when the test counts core cycles instead, which is consistent with a clock frequency that follows the data. On Granite Rapids three functions that pass over 10 or 20 KB differ by between 0.1 and 0.2 cycle, as does a control that does not read the input. In these calls random inputs do not differ among themselves.

## Loads on Zen 3 and Zen 4

[Note 000002](../../000002-fast-p521-p384/writeup/13-constant-time.md#loaded-words-on-zen-3-and-zen-4) finds that on Zen 3 and Zen 4 the mean time of a call differs between ordinary random secrets. In that note's assembly, without the rule below, key generation and signing vary by up to 7.3 cycles on Zen 3 and 1.5 on Zen 4 (2.2 and 1.1 under SSBD). On Zen 5, and in compiled Go on Zen 4, it traces such differences to a secret word that is never used as an address. The note infers that a load feeding an address sometimes forwards a different word for a moment. AMD [documents this kind of false load completion](https://www.amd.com/en/resources/product-security/bulletin/amd-sb-7029.html), with the word coming either from a different L1 cache line or from an earlier store-queue entry. In that note's measurements the differences disappear under one rule: unless an `LFENCE` comes in between, no word loaded into a general-purpose register or the flags may reach an address or a conditional jump.

We extend the rule in two ways. First, unless an `LFENCE` comes in between, a loaded word must also never reach a register restored for the caller, who may use it as an address. Second, a vector load wider than eight bytes counts as a load into a general-purpose register. The rule of note 000002 sets no width for a vector load, and that note makes no claim for loads wider than eight bytes. The routines read pointers, counts and saved registers eight bytes at a time, so the test of whole operations below exercises this width and no other. The routines on secrets in [note 000003](../../000003-fast-mlkem-mldsa/code/README.md#loads-on-zen-3-and-4) use the same width for addresses and saved registers.

[Loops around a single load](../tools/reload/README.md#timing-of-single-loads) show both forms of the effect on each core. The cache form arises only when a stack slot and a secret word share a cache set and a way-prediction tag, which seldom happens in typical runs. It adds up to 9 ticks of the time-stamp counter per pass on Zen 3 and 1.2 on Zen 4. The store-queue form needs no such coincidence and is the likelier source of the differences that note 000002 measures. It costs up to 2.2 and 0.7 ticks for a load folded into an `ADD`, and is not visible for a load by `MOV`. When the load passes through a vector register or is followed by a fence, these loops show neither form.

A [second test](../tools/reload/README.md#whole-operations-at-chosen-placements) looks for the effect in whole operations. It places the stack and the heap where they collide in the cache and compares the mean times of eight secrets. If the routines read their frame with ordinary loads, the time of a 640-AES operation depends on the secret at 19 of 185 colliding placements, by up to 82 ticks out of 293,000. For the crate's code the test finds no dependence at any of 200 such placements or at [708 more](../tools/reload/RESULTS.md#whole-operations-at-chosen-placements) of other kinds. The placements produce the cache form, and the store-queue form is covered only where it occurs by itself.

### The rule in the assembly

All 24 x86-64 routines obey the rule without fences. Thirteen never move pointers or counts out of registers. The ten AES products and the scalar Keccak permutation run out of registers. They [read their stack frame](2-x86-64.md#reading-the-stack-frame) with an eight-byte vector load, then move the value into a general-purpose register. Data like the lanes of a Keccak state go through ordinary loads, as they reach neither an address nor a jump.

A [lint](../tools/reload/README.md#the-lint) checks the rule on the machine code, tracking every loaded word through registers, flags and the frame. It [flags](../tools/reload/raw/lint.txt) no load in the 24 routines, and 202 if the frame is read with ordinary loads. The Lean proofs of 23 routines, all but the one-state AVX-512 Keccak permutation, are a second check for addresses and jumps, since their [analysis](../lean/README.md#proof-method) never treats a word loaded into a general-purpose register as determined by the arguments. The theorems do not state this property of the proofs.

### The rule in the compiled Rust

The compiled Rust breaks the rule, but not in its long loops, over the rows of A and over matrix entries; those loops are written to reload no pointer or count. The loop that expands A with SHAKE128 is compiled separately per dimension and choice of routines. Lengths are checked before these loops begin, and routines are called directly, with no table of addresses. Fences precede every branch on a declassified comparison, the key schedule's table reads, and the calls to the AES products, the sampler and the two-stream SHAKE routine `sponge2`.

Loads that break the rule persist in the shorter loops and in the code between loops. Built with Rust 1.99, they [execute](../tools/reload/RESULTS.md#executions-of-listed-loads-in-the-compiled-rust) 215 to 258 times per operation on Zen 3, 243 to 833 times on Zen 4, and 77 to 87 times when a key is loaded from the draft's encoding. No single load executes more than 21 times. LLVM's hardening against load value injection, `-Ctarget-feature=+lvi-load-hardening,+lvi-cfi`, cuts the counts per operation to between 4 and 26; Rust 1.99 accepts the flag with a warning.

### Cost and limits

The table gives the largest [increase in cycles](../tools/reload/RESULTS.md#cost) over reading the frame with ordinary loads, across the three operations of the six FrodoKEM sets. Every build in the comparison includes the measures in the Rust source and keeps frame pointers.

| How the routines read their frame | Zen 3 | Zen 4 | Zen 5 | Intel, five cores |
|---|---|---|---|---|
| through a vector register, as in the crate | 1.4% | 0.4% | 0.6% | 1.3% |
| ordinary loads followed by `LFENCE` | 15.6% | 4.4% | 5.3% | 5.5% |
| through a vector register, with LLVM's hardening of the Rust | 1.9% | 4.4% | 6.4% | 4.5% |

The first row is near the noise of the measurement, with differences on Intel between −2.0 and 1.3%. Times on Zen 5 also depend on the [pages that the code occupies](../bench/README.md#noise): in a [second run](../tools/reload/raw/cost-zen5.txt) the three AES decapsulations show 2.5 to 3.4%, compared with 0.4% in the first.

The rule is based on measurement and carries no vendor guarantee. The evidence that it suffices, and that vector loads of up to eight bytes are safe, comes from the tests above and the measurements in note 000002. The loads in the compiled Rust that break the rule execute too rarely for the test of whole operations to resolve them. The rule does not cover return addresses, the C library or the allocator, and a caller that loads the arguments it passes has to fence them.

## Reloads on Ice Lake

On Ice Lake, [note 000002](../../000002-fast-p521-p384/writeup/13-constant-time.md#reload-timing-on-ice-lake) finds that the time to reload a stored word can depend on whether the words passing through that location repeat. The difference is up to 155 cycles per call in a test loop with 1,920 reloads, and a few cycles in the real calls that the note timed. It affects [plain loads](../../000002-fast-p521-p384/writeup/13-constant-time.md#avoiding-plain-loads), meaning a `pop`, or a `mov` of 64 or 32 bits or a `movzx` of the first byte into a general-purpose register from a base register plus a constant. The effect disappears under SSBD. That note's assembly loads no secret through a plain load. The code here does. Its plain loads are listed in [plain.txt](../tools/ct/plain.txt) and by the [taint runs](../bench/ct/results/taint-forms.txt).

In the routines that Ice Lake executes, plain loads fetch seedA and, in 59 instructions of each AES product, the lanes of the interleaved Keccak state, from whose output the noise is sampled. In a release build of the Rust on that path, they fetch

- public words being packed, unpacked or copied;
- one lane of the last block of each hash input (public data, or bytes of z or of a noise seed), and one lane of each Keccak state that is copied;
- the bytes of a fresh draw (a key's seeds, or an encapsulation's message) while it is scanned for zeros;
- the 16 words of the matrix C that a decapsulation recomputes, as they are compared with those received;
- the caller's saved registers.

Every secret word among these is random or pseudorandom. None is a mask, a difference computed in the re-encryption check, a message decoded in a decapsulation or a sampled entry of a secret matrix. Although the scalar Keccak permutation takes its input through plain loads, the decoded message included, it never runs on a processor with AVX-512VL.

Pseudorandom words do repeat when a decapsulation decodes the same message as the one before it, with the same salt. Accordingly, a [longer run of the timing test](../bench/ct/README.md#results) compares a decapsulation that repeats the previous call word for word with others, in which the message differs in one bit, in all bits or at random, or the salt is fresh. No class differs on Ice Lake, at limits of 8, 15 and 19 cycles for 640-AES, 976-AES and 640-SHAKE, nor on Granite Rapids or Zen 4, at limits of 8 to 151.

## Data-dependent prefetchers

For Granite and Emerald Rapids, note 000002 reports [signs of a prefetcher](../../000002-fast-p521-p384/writeup/13-constant-time.md#granite-and-emerald-rapids) that follows memory words resembling addresses once other code on the core has trained it. In that note's control loop the effect, which disappears under SSBD, is a difference of 1.2 cycles in 7,570 on Granite Rapids and of up to 4.4 in 7,490 on Emerald Rapids. The code here is not tested against a trained prefetcher, and it falls under that note's recommendation: secret-dependent work on these cores should run with SSBD enabled. SSBD is controlled per thread, which leaves the application to set it, preferably for the whole process, because a load made outside a call can reach a key held in memory. The prefetcher on [Apple's M2](../../000002-fast-p521-p384/writeup/13-constant-time.md#apple-m2) is not covered either.

## Store bypass

A load can transiently pass an earlier store to its address and return the word that was there before. Because compiled code reuses stack slots, the older word can be secret. When the load fetches a pointer, that word is briefly used as an address. The crate clears its stack after each operation but not between the calls inside one; the code here has not been tested for the effect. SSBD, which the application sets, is the setting meant to stop such loads. [Note 000001](../../000001-threshold-ml-dsa/proofs/machine-code.md) treats the effect for its own binaries and [probes them](../../000001-threshold-ml-dsa/bench/ct/README.md#secret-words-as-addresses) on eleven cores for secret words used as addresses. Under SSBD no call shows this on ten of them, yet on Zen 2 most cases persist.

## The allocator

The allocator of glibc keeps the links of a free block inside the block, and `free` merges a block with a free neighbour. On a wrong prediction that the neighbour is free, the processor speculatively enters the merge and uses words of a live block as addresses. In glibc 2.39 these are the first 16 bytes of the next block, the first 32 if that block is, or is predicted to be, 1 KiB or larger, and the last 8 bytes of the previous block if they reach into the following header. Although the loads are discarded, their time depends on the words. Any call that merges blocks next to a live block can do this, in the application or in the crate.

A private key begins with s, a shared secret is allocated right after its ciphertext, and a work buffer can begin with a secret product. Hence the crate leaves 32 bytes before and 8 bytes after such a block [unused](../code/src/frodo/buf.rs) and checks at compile time that the seeds keep the same distance from the ends of the key's structure.

A [timing test](../bench/ct/README.md#beside-the-allocator) frees the neighbour of such a block among eight blocks that do merge, so that the prediction often fails. Without the unused ends, the time depends on the secret words on ten of twelve processors, mostly by less than a cycle and by as much as 8 cycles for zeros on Neoverse V1. On most of them it takes words that are zero or resemble addresses, but on Zen 2 and Zen 5 random secrets differ among themselves. With the unused ends, nothing differs on any of the twelve, at limits of 0.05 to 0.44 cycle for buffers and 0.26 to 3.2 for a key. Some of these limits [exceed](../bench/ct/README.md#beside-the-allocator) the effect that the same processor shows without the unused ends.

The distances match glibc's layout; other allocators are not examined. The public key produced from a seed form, secret until its hash is accepted, lies in ordinary blocks. The application must take the same care with secrets that it keeps on the heap, for example a stored key before it is loaded or a boxed `SecretBytes`. Other speculative execution in the allocator is not covered.

## Clearing secrets after a call

A heap buffer that held secrets is wiped when it is dropped. Key generation, private-key loading, encapsulation and decapsulation each end by clearing the vector and mask registers, the caller-saved general registers, and 12 KiB of stack below their frame. A test checks that no operation uses more than three quarters of that depth. Because unoptimized builds have much larger frames, builds with debug assertions clear 128 KiB, and in them the test allows the full depth. The depth follows debug assertions alone, so an unoptimized build has to keep them on. The caller needs about 13 KiB of stack, or 130 KiB with debug assertions. On a shorter stack the clearing faults on the guard page, and without a guard page it zeroes whatever memory lies below.

The AVX-512 routines clear registers 16 to 31 themselves, and their theorems say so. The theorems are silent on what the other scratch registers, the stack frames and the scratch space hold on return, which leaves their clearing to tests rather than proof (claim C13). The tests look for secrets in the vector and caller-saved registers, dead stack and freed memory. The tests of the final register state apply to optimized builds. After an operation, the [taint runs](../bench/ct/README.md#taint-tracking) find no secret-dependent byte in the registers (registers 16 to 31 and the masks included), in dead stack or on the heap, other than the operation's result and the public key that key generation computes.

The shared secret is returned on the heap, so moving it makes no copy, but the caller's code reads it after the clearing. `encapsulate_with` and `decapsulate_with` instead pass it to a closure that runs inside the operation, so that the clearing extends to the registers that the closure used. The clearing does not reach values that the closure returns or stores elsewhere, the closure's stack frames below the cleared depth, or copies made by the caller; these are the caller's to wipe. It also does not reach copies made by the operating system, among them signal frames, which capture the registers at the instant of delivery and can lie below the cleared depth.
