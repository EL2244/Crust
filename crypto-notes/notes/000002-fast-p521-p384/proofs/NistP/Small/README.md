# Proofs of the C and Rust implementations and their shared assembly

These Lean proofs, part of [this note](../../../README.md) on P-384 and P-521, cover our [C and Rust implementations](../../../code/small/README.md) in [code/small](../../../code/small), with the assembly that the two share. Both compute on secrets by running *bytecode programs*, lists of instructions without any data-dependent branch, on a [bytecode interpreter](../../../code/small/MACHINE.md). The shared assembly implements this interpreter, and so does portable C and Rust code, the *portable interpreter*. A *backend* (`field` in the code) is the interpreter for one kind of multiplier together with the way it represents elements and tables. On some cores two instructions of the interpreter call a *routine* (a whole scalar multiplication in assembly). For the code and the cases listed under [State](#state), the proofs show that calls return the specified results and, layer by layer, that calls on secrets run in constant time in our models and clear memory. The machine code that compilers produce from the C and the Rust is tested but not proved.

- *Assembly*, thirteen backends on x86-64 and AArch64 together with their sixteen [routines](../Routines/README.md), in one ELF build and in the processor model of [note 000015](../../../../000015-processor-model/README.md): the result, the memory and the calling convention of each call, and, with listed gaps, constant time for calls on keys, nonces and digests and clearing for calls on keys and nonces. For the calls that [its page](../../sail/README.md) lists, results, accesses and most of the clearing, but not timing, transfer to the assembled bytes on two public Sail models with our patches applied, under listed assumptions on the system.
- *C over the assembly*, as source text or LLVM IR: the results of six functions of fastp.h (public_key, ecdh, ecdh_prepared and sign, which work on secrets, and the two verifications), of fastp_init and of the functions that prepare keys and peers. These results come in two forms. In the first, a function called a *stand-in* replaces each call of the assembly, and the output is kept apart from the inputs. Each result then holds under a single compiler, for every value of the [CPU feature word](../../../code/small/C.md#choosing-the-backend) (the bits that record the processor's features) that selects the backend, with or without routines, for every digest length and for each of eight positions of the *work area* (scratch memory provided by the caller) within its cache line; fastp_init has one position where the word asks for routines. The results of the second form use no stand-in and take as a premise that each call of the assembly is a run of the processor model; they hold in *listed cases*, each of which fixes the feature word, the position, the digest length and the *switches* (predefined macros) of a compiler and target.
- *Portable C*, the C implementation over its portable interpreter, as source text: results, timing and clearing, largely in listed cases.
- *Rust*: results for all inputs under listed premises, on the translation by Charon and Aeneas ([a separate page](Aeneas/README.md)), and separately on LLVM IR in listed cases, where the portable interpreter also has statements on timing and clearing.
- *Timing and clearing around the assembly*, in C and Rust, mainly with a stand-in and stated in listed cases. They also hold on IR for any values of three processor-dependent words among the interpreter's constants, for each listed choice of routines and for digests of up to 72 bytes. On the text of the C they hold for every CPU feature word that selects the backend and every digest length, but with exceptions. The statements on timing compare calls that terminate, and none says anything about registers or spills.
- *[Further calls](#further-calls)*, such as batch verification: results for all inputs on the translation of the Rust implementation, under the same premises (in assembly only if the assembly obeys its contract for their programs), and in C, mainly with a stand-in, for listed lengths and counts, except batch verification; for the three on secrets, timing and clearing in listed cases.
- *[Other methods and layouts](#other-methods-and-layouts)*: that no addition fails, the runs of the assembly for the methods on AArch64 and for the layouts on ifma, the C around them in listed cases, and the results of the Rust implementation for all inputs, under the same premises (in assembly under a layout, or a method on x86-64, only if the assembly obeys its contract).

No theorem uses axioms beyond Lean's three standard ones, since every *checker*, a Lean function with a theorem that what it accepts is true, is evaluated by Lean's kernel ([`../Kernel`](../Kernel)). Compiled code is trusted for three tasks: to check that [no member of a family of theorems is missing](#1-the-six-functions), to parse C and LLVM IR, and to split the assembly into lines and the *dumps* into words for Lean's kernel to read ([exceptions](#leans-kernel-models-and-parsers)). The dumps are files that hold the programs, constants and tables produced by fastp_init and by the comb writers. A comb writer is the compiled code that builds the tables of a [comb](../../../writeup/05-fixed-base.md#signed-combs) (signed sums of multiples of a point), with the programs it has the interpreter run.

The following are also [trusted](#what-is-trusted): Charon and Aeneas, the processor model and the model of C, the programs that prepare assembly, dumps and IR, the stand-ins, and the *drivers*, which wrap the C or the Rust and act as its caller. The main limits are set out in [SOUNDNESS.md](../../../SOUNDNESS.md#limits-for-the-c-and-rust-implementations), and [a list below](#not-proved) gives the narrower ones.

The joins of compiled callers to assembly, which treat a foreign call as a run of the processor model ([C](Across/Foreign.lean), [Rust](Aeneas/README.md)), and the parser of LLVM IR, with [its tests against LLVM's interpreter](Rust/test/README.md), are useful beyond these curves.

## State

Theorems are grouped by family and ordered from the assembly upwards. The markers (1) to (4) point to the notes under [Cases](#cases), which state the inputs on which a family holds.

### Terms and names

On this page, a *run* is one call of the interpreter on one program, and the interpreter's memory is located in the work area. An *instruction handler* (`unit` in the code) is the code of one bytecode instruction or part of one (on AArch64 also of multiplications from consecutive instructions). In ECDH, the tables of a peer's point are kept at a [random scale](../../../writeup/04-variable-base.md#random-scale), derived from the 32-byte random *seed* that the caller supplies; each entry stores a point (x, y) as (xF², 2yF³), with F depending on the seed.

The CPU feature word `cpu` selects the backend, and through its bit TUNED it also selects the routines. A position is where the work area of the C, or the storage of a key or peer of the Rust implementation, sits within a cache line. The shim is the stand-in for a run of the assembly within a driver. It passes the words on which the run depends to external functions and writes back what they return. The watcher is the instrumented wrapper around the interpreter that records what calls pass to it.

Theorem names use three placeholders. The values of the first two are capitalized where they name a namespace, and in `Watch.cF*`, `rustF*` and `timeF*`.

- f is ifma, ifma128, avx2 or mulx, followed by 384 or 521.
- F is any of these, or neon384, neon521, sve384, sve521 or words384 (P-384 in words, the AArch64 backend chosen by detection on cores that have DIT but not SVE2). In `Seam` and `Dumps` it is also portable384 or portable521.
- N is 384 or 521, and in `A64` it can also be 384s or 521s for sve and 384w for words. `Text.CN` and `Text.RN` concern the portable C and the portable Rust respectively.

The [lists of theorems](../../THEOREMS.md) keep the order of each file: a statement that begins with "and" continues the one above it, and one that says "it", "them" or "does so" refers to what precedes the theorem in its file. Theorem names and statements identify the functions by number: 0 public_key, 1 ecdh, 2 sign, 3 verify, 4 verify_prepared, 5 ecdh_prepared and, in the Rust driver, 6 prepare_key and 7 prepare_peer. In `Across.F.Tuned`, the last part of a name `over*` is the input at whose address the output lies (d, k, digest, point or seed), and `forgets2_*` and `clears2_*` are for digests of the size of n or, with the ending `_32`, of 32 bytes.

### Runs of the bytecode interpreter

This section concerns the programs that run when no routine is chosen, and [the next section](#routines) concerns the others. Four public words among the interpreter's constants vary by processor: CPU, the interpreter's copy of the feature word; CHOICE, which names the routines; MODE, the bits of the feature word that the AArch64 assembly reads; and PACE, which also varies from run to run. On x86-64, PACE decides how wide the multiplications are, how they are spaced, what code a run prefetches, and whether the two inversions of signing run as one. The bits of MODE are DIT (Arm's mode for data-independent timing), SB (its speculation barrier) and PAIRS, which requests more multiplications in general registers.

All theorems on the assembly except `strict_f`, whose cases are given in its row, hold for every value of CHOICE (which these runs do not read), for every value of CPU, and for the following values of the other words:

- in mulx and avx2, any PACE;
- in ifma and ifma128, the listed values of PACE (`pacesOf` in `Check/Pace`): all values below 16 and, for signing, digests and clearing, 0 to 31 and 128 to 159;
- on AArch64, every PACE and any combination of DIT, SB and PAIRS in MODE, for a caller that runs with DIT either set or clear.

The results hold for every random scale from 1 to p − 1. Compiled code sets the random scale to 2^256 plus the seed.

In the Rust column, "the same" refers to the theorems on the assembly.

| Claim | x86-64 | AArch64 | portable C | Rust |
| --- | --- | --- | --- | --- |
| public key, ECDH (plain and prepared), signing: on tables that hold the comb of G or of a finite point, the run returns the result, or fails on a key or nonce out of range and, in signing, where r or s is 0 | `X86.secret_f`, `paired_f` | `A64.runsN` | `Text.CN.runs_*` | the same; portable: within the functions |
| the verification runs, and those for the on-curve test and for the comb of a point used once | `X86.public_f` | `A64.runsN` | `Text.CN.runs_*` | as above |
| the runs writing the other combs | `X86.writers_f` (one PACE for all runs of a comb; `Prep.joined_F` covers its change after the first run), `writers_whole` | `A64.writtenN` | `Text.CN.writer0`, `writer1`, `writer3` | as above |
| the constant-time run that reads a digest of up to the size of n | `X86.digests_f` | `A64.writtenN`, `stacksN`, `digest_forgotten` | results within the functions; timing for a digest of the size of n (`Text.CN.time_*`) and, within signing on P-521, timing for a digest of 64 bytes (`Text.Elf.*.timed64`) | as above; portable: timing for 32 bytes and the size of n |
| runs on secrets: constant time in the model, clearing, an output that overlaps an input | `X86.secret_f`, `paired_f`, `depth_margin` | `A64.runsN`, `unmarked_machine`, `frame_kept`, `frame_cleared` | in the source, with the output apart from the inputs: `Text.CN.time_*`, `cleared` | the same; portable: `Text.RN.time*`, `forgets*` |
| ABI, saved registers, control registers, and the memory that is read and written | the theorems on runs above | the same | does not apply | does not apply |
| what runs on public data leave in the memory depends only on addresses and on the words they are given, the memory as found and MXCSR or the caller's DIT among them | `X86.leaves_f`, `built_f` | `A64.leavesN`, `leaves_machine` | does not apply | the same |
| signals, pages, matched returns, single reads, fences, the rule on loads ([`Strict` and `Ordered`](../Machine/README.md#the-stricter-statements)) | `X86.StrictF.strict_f` with `stubs_f` and `StubCalls.stubs_call`: runs on secrets only, called by a stub (a short function that plays the role of the caller), with the dumped CPU and MODE, CHOICE 0 and, on every backend, the values of `pacesOf` | not modelled | not claimed | not claimed |

A run of the assembly on secrets clears registers, the slots, digits, scratch and input cells of the interpreter's memory, and 16,384 bytes of stack below the interpreter's frame. A *slot* is ten words: nine for a number and one spare. A *digit* is a table index with its sign, stored in 16 bits. The *elements* are the rest of the memory, which holds residues in the backend's format. An element that the run changes ends as a constant.

- On x86-64, the registers that a call need not preserve are zero (zmm16 to zmm31 and the mask registers in ifma and ifma128 only), except that rax holds the status. The run leaves nothing secret in the flags CF, ZF, SF and OF or in the frame.
- On AArch64, x1 to x17 and all vector registers except d8 to d15 are zero. With the output apart from the inputs, and from equal elements, no byte outside the output and the cleared words comes to depend on the inputs, the frame included (`unmarked_machine`, `frame_kept`), and the frame is zero except for the 160 bytes that hold the caller's registers (`frame_cleared`).
- In the portable C source, slots, digits and scratch are zero, and elements are either zero or unchanged (`cleared`); registers and stack are checked by testing.

On x86-64, the run that reads a digest leaves it only in T2, a slot for temporary numbers in the interpreter's memory. On AArch64 it leaves the digest only in T2, the one part of the memory that it writes, and in registers that a call need not keep, with nothing on the stack that depends on it. A run on secrets clears T2 and these registers, but for its status in x0; compiled code between the two runs, and verification, are not covered.

The program consisting of the single instruction END 1 serves only for clearing. Runs of the assembly on it are covered by `X86.wipes_f` and `cleans_f` on x86-64 and by `A64.wipesN`, `cleans_F` and `frame_wiped` on AArch64; `frame_wiped` covers the interpreter's frame except the 160 bytes holding the caller's registers.

Four statements concern every instruction of a text `machine.S` (the assembly for one architecture), including the instructions of routines.

- On x86-64, no conditional move reads memory (`X86.machine_moves`).
- On AArch64, no load or store that leaves sp in place has a negative offset from it, and a single load adds a register to it (`A64.machine_above`; addresses taken from sp into other registers are covered in the routines only, [below](#routines)).
- On AArch64, no instruction reads or writes x18, and no instruction other than `ret` jumps through a register (`machine_spares`; the address of a prefetch is not covered).
- Not counting the instructions of SVE, those on DIT and `sb`, all instructions on AArch64 are, according to our list, integer forms of Armv8.0 with NEON, and `bti c`, `paciasp` and `autiasp` are read as `nop` (`machine_everywhere`).

The following four claims are specific to AArch64, and the first three concern the assembly, under both the C implementation and the Rust implementation.

| Claim | Theorems | portable C, portable Rust |
| --- | --- | --- |
| a call reaches the place of `autiasp`, which authenticates the return address that `paciasp` signed, with the return address in x30 and the stack pointer that it had at entry | `A64.arrivesN`, `arrives_machine`, stated with a trap in that place; the only instructions before `paciasp` are `bti c`, writes to x9, x12 and x14 and a jump that is no call (`nops`, `signed_once`, `entries_plain`) | does not apply |
| DIT and `sb` are used only if MODE has their bits | `A64.offeredN`, `offered_machine`, with the output apart from the inputs | not stated |
| the order of DIT, on secrets and digests if MODE has its bit: set, barrier, body, restored | `A64.runsN`, `writtenN`, with the output apart from the inputs; up to the barrier only the frame and the word MODE are accessed (`A64.enters`) | tested |
| the inline assembly of the Rust implementation's clear_x18 and clear_registers ends with zeros in x0 to x18 and v0 to v31 | `A64.registers_cleared` (Linux, BSD and bare targets with NEON, without fixed-x18; `mov x18, xzr` is written in Lean); the compiled code around it, which restores d8 to d15, is not part of this theorem | the portable Rust calls this clear_registers; that of the C is not covered |

### Routines

With the bit TUNED in `cpu`, the word CHOICE can name [routines](../../../code/small/MACHINE.md#routines), which the instructions BASE ([k]G) and TIMES ([k]P) call, and key generation, ECDH, signing and verification then run other programs. Each routine has [a theorem on its own text](../Routines/README.md). A *set* S is a backend with one word CHOICE plus, where its routines read bits of PACE (as three routines with IFMA do), one value of these bits. Scripts list the sets by running the compiled choice on words `cpu` (`X86/sets.py`, which writes `X86/sets.txt`, and `RoutineA64/gen.py`). Where CHOICE names no routine for TIMES, the AArch64 set's row `times` is a placeholder (name `Lm_fastp`, stack 0). The sole premise of the theorems below is `Loaded`, that the text is loaded as code (with the stubs for `strict*` and `alone*`, with a trap in the place of `autiasp` for `arrive*`). Over neon and words, `kept`, `left` and `arrive` are stated on `base` ([below](#choice-of-backend-and-feature-detection)), while `*_machine` is stated on the text itself.

| Claim, for each set | x86-64 | AArch64 |
| --- | --- | --- |
| the routine, found in the text `machine.S`, meets there the contract that its handler needs | `X86.S.*_provided` | `A64.Routed.S.given*`, stated on the text with the instructions on DIT and of `sb` (over neon and words also of SVE) swapped for traps |
| the runs that the set changes keep the same `Promise` (the specification of a run), with ABI and memory; those on secrets in constant time, with clearing and an output that may overlap an input | `X86.S.joined` | `kept`, `kept_machine`, and, if the output lies apart, the use of DIT and `sb` only where MODE has their bits and the order of DIT; for the digest, the frame and whatever else is left, `cleared` applies, as it does without routines |
| the depth of stack that runs on secrets clear exceeds the stack in the routine's contract by at least 16,384 bytes (a comparison of the two numbers) | `X86.S.room`; the stack pointer at the call by reading | `room`; the call is made at the foot of the frame (`routines_footed`, `frame_anchored`, checks on the text) |
| what its runs on public data leave in the memory depends only on addresses and on what they are given (sets with BASE alone have no such run) | `X86.S.leaves` | `left`, `left_machine` |
| the runs that the set leaves alone are the calls without routines | `X86.S.others` (not the comb writers; END 1 alone within `joined`); at the values of PACE that routines introduce in ifma, `higher_left_f` and `higher_read_f` | `others` |
| `Strict` and `Ordered`, for the programs on secrets that call a routine, from a stub, with the dumped CPU; in mulx and avx2 for PACE below 16, in signing also 128 to 143 | `X86.S.strict*`, `routine_stubs`, `routine_stubs_call` | not modelled |
| the same for the programs on secrets that the set leaves alone, with its CHOICE and the values of `pacesOf` | `X86.S.alone*` (one S for each CHOICE), `alone_stubs`, `alone_stubs_call` | not modelled |
| the runs marked secret are those on keys and nonces | `X86.S.marked` | `secret_by` |
| the interpreter's `autiasp` is reached with the caller's x30 and sp | does not apply | `arrive`, `arrive_machine` |
| each routine R goes from its `paciasp` to its `autiasp` with x30 and sp as at the call, and accesses nothing below sp | does not apply | `A64.Routed.R.returns`, `above` (in seven stretches; reading shows that they follow one another), `routines_signed` |
| the handler touches the stack page by page ahead of a routine | within `strict*` (runs on secrets only) | `A64.routines_probed`, a check on the text of the handler's five calls (`probes_enclosed`: no other call or jump of the interpreter leads past the stores; `routines_stepped`: each step of sp down is followed by its store, and the loop that prefetches the text leaves sp alone; that no branch leaves this code and comes back is by reading), with depths copied from routines.h (compared by `RoutineA64/gen.py`) |

These runs include the handlers of BASE and TIMES, which convert numbers, probe the stack and pass the scalar 1 after a failed check. With IFMA they also include the instructions DIVIDE and PAIR, which are forms of the inversion, and ASK, which prefetches their code. Four remarks limit these statements.

- *PACE.* In ifma, the theorems hold for the values of PACE that have the set's bits and whose quotient by 16 is in `highs` (`Check/Pace`).
- *Stack.* Runs on secrets clear the whole pages of stack that CHOICE names, and on x86-64 they clear another 256 bytes. Runs on public data have room for the deeper routine and clear nothing (`depth` in `Check/X86Call`, `deep` in `Check/A64`).
- *Text loaded ahead.* Where BASE loads its own text ahead of use, the call is given a readable region of that size holding any words. The model keeps code separate from memory, so it is trusted that the text can be read as data (up to 40 KiB on x86-64, 57 KiB on AArch64). On AArch64 it is stated (`loads_ahead`) that this much text is present there, and on both architectures this is checked by `text.py`.
- *SVE2.* Like the handlers, the routine in SVE2 is proved in [the model of SVE for any vector length](../../../SOUNDNESS.md#t6-the-vector-length-of-sve).

Over avx2384, verification computes its two multiples in a single run of fastp_run_open384, in floating point. `joined` states the run's memory (32 KiB of stack) and ABI for any words, and it states the run's result for a point on the curve and two scalars from 1 to n − 1. All inputs are treated as public, and nothing is cleared. The model gives the instructions in floating point a meaning only on zeros and normal numbers, so the run meets no other numbers; the model also does not observe the operands of these instructions. Runs on secrets begin at the entry of their backend (`entry_f`; `entry_open384` names the other entry), and no such entry reaches an FMA instruction (`Cpu.fields`). For the other arithmetic in floating point, by a list of mnemonics, this is checked by `make check-reach` and not by a theorem.

The theorems on the C use three more terms.

- A *class* is a backend together with values for those bits of `cpu` on which the choice of routines depends, including TUNED (`routed` in `Whole/Cases`). Every `cpu` with TUNED that selects a backend other than ifma128 and the portable ones belongs to a class (`routed_cover`). In some classes, CHOICE names no routine. In theorem names, u is the value that names a class.
- `Wholes` is the requirement that the programs place on the routines that CHOICE names: for a scalar from 1 to n − 1, and for [k]P a point in Jacobian coordinates below p (affine for the routine in floating point), numbers below 2p that are coordinates of the product.
- *Detected words* are the values with TUNED that fastp_cpu returns on the cores named in `Whole/detected.py`; they were found by reading cpu.c. On AArch64 under Linux, `Cpu.tuned_a64`, with `value_a64` and `exact_covers`, shows that the list is complete if the core reports DIT, reports SB whenever it reports SVE2, and reports SVE2 if it is an N3. On x86-64 under Linux, `tuned_x86`, with `cpu_ranges` and `ranges_cover` and with `cpu_x86`, shows that the list is complete among values with the bit for mulx, except for six values that, by our reading, no core gives. The two words for Apple's cores are applied to the ELF build and not to the build for macOS.

Each row concerns the build with all backends unless it says otherwise.

| Claim | Cases | Theorems |
| --- | --- | --- |
| the six functions satisfy `Answer` (the specification of their status and output), with the shim, if the routines meet `Wholes` | every `cpu` of the class, digest length and position, as in (1) | `Text.F.Tuned.any*` |
| the routines meet `Wholes`, and the runs of the assembly return what the shim takes from outside; the step to C's memory is [trusted](#calls-of-the-assembly-from-compiled-code) | each class | `Text.joined_f_u*`, on AArch64 `tuned_F_u` |
| the two rows together: the six functions satisfy `Answer` over these runs, with no premise left on the routines | as in the first row, for every return address and all saved registers | `Text.ends_F_u*` (`Ends` in `Whole/End`) |
| with the shim, if the routines meet `Wholes`: public_key, ecdh, sign and verify under clang's switches; under gcc's, the first three with the output at the address of an input | one `cpu` for each word CHOICE other than 0, with digests of the size of n | `Text.F.Tuned.clang*`, `over*`, with `framed_F` |
| with the shim, the six functions under both compilers' switches, on a digest of the size of n (the verifications under gcc's: 32 bytes instead); under gcc's also signing 0 and 20 bytes, in arrays of their size, and the output on an input; fastp_init on zeroed storage, with interpreters that do nothing | 17 detected words, and eight of them in a build under FASTP_NO_AVX2, NO_IFMA or NO_SVE; one position each | `Text.F.Detected.function*`, `clang*`, `init*`; joined in `over_*` to the runs of the assembly with all backends, also for those eight |
| the six functions without a shim (4) | 23 words: the detected ones, the word of Neoverse V1 without DIT, and five more that a caller may pass (three with IFMA, and two with the bit for fences in doublings but without IFMA); one position each, and digests of the size of n and of 64 bytes (for sign and verify, also 32); in addition, public_key, ecdh, sign and verify under clang's switches, and the first three of these with the output on an input; fastp_init on zeroed storage, with interpreters that do nothing | `Across.F.Tuned.Whole*`, `Across.F.Tuned.init*` |
| fastp_init writes the word CHOICE of the class, and otherwise the curve that it writes without TUNED (2) | every `cpu` of the class, one position per class | `Init.F.Any.init*`, `Init.heads_tuned`, `heads_words` |
| prepare_key and prepare_peer (2) | any word CHOICE; the calls of the comb writers require nothing of it | `Clang.F.any_key*`, `any_peer*`, `Prep.unchosen` |
| init, prepare_key and prepare_peer without a shim (2, 4) | one detected word and one position on each of the ten backends with routines | `Across.F.Tuned.Written.*` |

When routines read bits of PACE, the joins are stated for each value of these bits; they cover every PACE that has these bits and whose quotient by 16 is in `highs` (`paces_cover`). It is found by reading that the shims let no other value pass (`within` in `Check/Shim`). All runs of one call that reach a routine find the same value. This follows from the tests in the shims (`fastp_paced` in `Check/Shim`, `anyShim` in `Check/Any`) and from `paced_f_u` and `Detected.seen_*`, whose formula `routing` is compared by reading with the formula of the driver. In the verifications over ifma521, only the test of `anyShim` reaches the run that calls the routine. In the drivers, the text that BASE loads ahead of use stands as zeros, and the runs are proved for any words in its place.

### Texts, dumps and tables

Lean's kernel reads the assembly and the dumps from the lines and words into which compiled code splits their files, so the instructions and the dumped programs and numbers in the theorems are the ones in those files ([exceptions](#leans-kernel-models-and-parsers)).

| Claim | assembly | portable C | Rust |
| --- | --- | --- | --- |
| the instructions, labels and data in the theorems on runs, routines included, are those of the texts `machine.S` (the theorems on a routine alone: through `Linked`) | `Reading.x86_holds`, `Reading.a64_holds` | trusted parser | trusted parser; the assembly of clear_registers on AArch64: `inline_holds` |
| the dumps, tables of G, residues (their entries as numbers) and heads of curves (a curve structure's words before its tables) in the theorems are those that Lean's kernel reads from the words of their files (it skips lines that it does not know) | `Reading.F_read`, `F_img_read`, `F_pub_read`, `F_head_read`, `residues_*`; with routines `F_whole_read`, under other methods `Fm*_read` | `portableN_read`, `portableN_img_read`, `portableN_pub_read`, `frontN_read`, `timedN_read` (not for the tables in `Text.Elf.*.timed*`) | `F_crate_read`, `portN_read`, `*_vec_read`, `F_tuned_read` |
| the two combs of G (one for calls on secrets, and the *public comb* for verification) as fastp_init builds them on one machine | `Dumps.F_image`, `F_public` | the same | `Rust.F.new*`; portable `Text.RN.made_*` |
| the source text of `table` and `pick` (the C functions that write tables and look up entries for public digits), for the writes that the dumps list and the reads that follow from the layout of the public comb | `Seam.F.joins`, `covers`, `halves` | the same | within the functions |

### Results of the functions

Over the assembly, the C functions give their results for every `cpu` that selects the backend while the shim takes the place of the interpreter, with the output apart from the inputs, and in listed cases also without the shim, if each call of the assembly is a run of the model (4). This table has the values of `cpu` without TUNED (over ifma128 and the portable backends, which have no routines, also with it), and [the table above](#routines) has the others. Here and in the next two sections, the claims for the C over the assembly hold for both x86-64 and AArch64 unless a backend is named.

| Claim | C over the assembly | portable C | Rust |
| --- | --- | --- | --- |
| six functions of fastp.h, from the source of curve.c, satisfy `Answer` (1), the specification of their status and output, beyond listed cases | for every `cpu` that selects the backend, digest length and position: `Text.F.any*` with `Text.joined_any_F` | `Text.CN.long*` | for all inputs, [as translated by Aeneas](Aeneas/README.md) |
| the same in listed cases (1) | `Text.F.function*` with `Text.joined_F` and `serves_F` (`Served`); the four on secrets, and the two verifications for one `cpu`, additionally under clang's switches (`clang*`) | `Text.CN.secret_*`, `lengths_*`, `verify*`, `prepared*`, `dit*` | from the IR: `Rust.F.function*`, `long*`, `Text.RN.function*`; with routines `Rust.F.Tuned.function*`; with keys and peers in Vec `Cpu.Mulx384.*`, `Cpu.Ifma521.*` (cases below the table) |
| their output at the address of one of the inputs (1) | `Text.F.function*_d`, `_point`, .. | `Text.CN.overlap*` | does not apply |
| the listed cases of the two rows above, and `stamp*` of [the rejections](#rejections), without a shim, if each call of the assembly is a run of the model (4) | `Across.F.Whole.function*`, `clang*`, `stamp*` | does not apply | the premise `Extern` of [the translation by Aeneas](Aeneas/README.md); the IR keeps its shims |
| on zeroed storage, fastp_init writes the programs and the constants | `Text.F.init*`, `Text.F.Tuned.init*`, with interpreters that do nothing | `Text.CN.init`, with both combs of G, `cpu` 0 | `Rust.F.new*`, `Rust.F.Tuned.new*`; portable `Text.RN.new_*`, with an interpreter that only clears slot T3 |
| on arbitrary storage, init with the interpreters produces the curve with both combs of G (2); other values of bits produce a curve that the six functions and both prepare functions reject (8 values) | `Init.F.Any.init*` with `joined_F` and `Prep.joined_F` (on AArch64 also `any_F`); `unmade_refused` | on zeroed storage only, as above | `Rust.F.any_new*` for every `cpu` that selects an assembly backend, at one position, with `all_new` checking the family; `Rust.F.new*`, `Rust.F.Tuned.new*` and `Text.RN.made_*`; other sizes do not compile |
| prepare_key and prepare_peer reject points off the curve and otherwise write what the prepared calls expect (2) | `Clang.F.any_key*`, `any_peer*`, `inside_*`, `key*`, `peer*` with `Prep.joined_F` (on AArch64 also `Init.any_F`); `Init.chained_*`, `handed*`; both fail under a rejected curve (`Clang.F.refused*`, `wrong_writer*`) | the runs and `table`; the functions themselves tested | `Rust.F.key*`, `peer*`, also in `Rust.F.Tuned` (one position), `Text.RN.key*`, `peer*` (one `cpu` and position per build) |
| init, prepare_key and prepare_peer without a shim, for two values of `cpu` per backend (2, 4) | `Across.F.Written.init*`, `key*`, `peer*` | does not apply | as in the row for the six functions without a shim |
| try_from, as_ref, Work::new, the drop of a secret and of a peer | does not apply | does not apply | `Cpu.small_functions*` (try_from on up to 3L + 1 bytes, L the size of n; on all lengths by Aeneas), `dropped`, `peer_dropped` (a slice of `PEER_WORDS` words) |

The listed cases on the IR of the Rust implementation are these. `long*` take keys and peers with nine words more than needed. `Rust.F.Tuned.function*` hold if the routines multiply (`Wholes`, which is proved for the same dumps [above](#routines) and matched by reading). They have 34 cases, which use, for each backend and kind of core, one or two words that detection gives (for Apple's cores, on the IR for Linux); CHOICE names no routine in eight of the cases, and values without IFMA that detection can give and that differ from these only in the crate's bit for AVX-512 have no case. The cases also have three digest lengths for signing and, for each verification, one digest length of at least the size of n. `Cpu.Mulx384.*` and `Cpu.Ifma521.*` cover the two prepared calls; these and `long*` have one `cpu` and one digest length each.

### Rejections

In C, a curve, key or peer is rejected when its *stamp* (a fixed word for each backend and layout, a hash of what init and prepare write, which they store in it) is wrong. A curve whose backend differs from the one that its `cpu` selects is rejected as well. public_key, ecdh, sign and verify also reject a curve whose word CHOICE differs from the one its `cpu` gives. ecdh and prepare_peer fail if no seed is given. The listed cases in C are: the stamp 0 or with its lowest bit flipped; `cpu` 0, 2 or 4, a build without assembly, a portable backend in its place; one position, the curve of one `cpu` per backend, digests of 32 or 64 bytes. For the six functions on the IR, a rejection is stated of the status, the curve, the key or peer and the output; the work area and the other inputs are not compared.

| Code | Cases | Theorems |
| --- | --- | --- |
| C over the assembly | any wrong stamp, under every `cpu` that selects the backend and with any word CHOICE, while the rest of the curve's head is right; eight positions for a wrong key and one per function otherwise | `Clang.F.wrong_curve*`, `wrong_key*`, `wrong_peer`, `wrong_pair*`, `wrong_writer*` (2) |
| | any wrong word CHOICE, in the four functions that test it, under every `cpu` that selects the backend; one position per function | `Clang.F.wrong_choice*` (2) |
| | under any wrong word CHOICE, verify_prepared, which tests it only in its fallback to verify, satisfies `Answer` or returns 1; with the shim, under `Obeys` and `Leaves` for the programs without routines (the lemmas `Choice.joined` and `unasked` carry this to the assembly, applied by reading), every `cpu` that selects the backend, digest length and position | `Text.F.wrong4_*` |
| | every `cpu` that selects another backend, and any word CHOICE; one position per function | `Text.F.other*`, `Clang.F.other*` |
| | listed cases | `Text.F.refused*`, `stamp*`, `function4*`, `function5*`, `Init.ecdh_null`; `Init.peer_null` (2) |
| | with routines, one `cpu` for each word CHOICE except 0: one bit of CHOICE flipped; ecdh without a seed | `Text.F.Tuned.refused*`, `Init.ecdh_null_F` |
| | prepare_peer without a seed, with TUNED and one `cpu` for each class | `Init.peer_null_F` (2) |
| | over mulx384, a key with any one bit of its stamp flipped (bit n with a digest of n bytes) and a peer with bit 16, 32 or 63 flipped | `refused_flipped`, `stamp5_*` |
| portable C | listed cases | `Text.CN.refused_*`, `stamp*`, `prepared*`, `secret_*`, `Init.ecdh_null` |
| Rust | a key or peer of one other backend | `function4*`, `function5*` of `Rust.F`, `Rust.F.Tuned` and `Text.RN` |
| | storage one word short (for new also empty) | `Rust.F.short*`, `new_short*` |
| | any backend, layout and length | [as translated by Aeneas](Aeneas/README.md) |

### Timing and clearing around the interpreter

These four claims concern the code around the interpreter, as source text or LLVM IR. The claims about IR have [a separate scope](#scope-of-the-statements-on-timing-and-residual-data-in-the-ir), and what a routine does inside a run is the subject of [the theorems on runs](#routines). A *clearing run* is a run on secrets or a run of the program that only clears.

For curves with routines, names contain `Tuned`, `By` or `routed`. A listed case in C then has one `cpu` for each word CHOICE except 0 (19 words). In Rust it has, for each backend and kind of core that `choose_set` names, one `cpu` that detection gives (28 curves, six of them with CHOICE 0, those for Neoverse V1 with SB; six more in `Rust.F.Tuned`). `routed_cover`, `Cpu.c_chooses_set`, `Listed.one_set`, `words_F` and, for the C, `Watch.cover*`, which are joined by reading, imply that these lists miss no word or kind, and the command `all_watched` checks that each has its `Watch.cF*`, `rustF*`, `timeF*`, `routedC*`, `routedRust*`, `routedTime*` and `closed*`; the other families rely on their generators.

What a call on secrets leaves in the work area depends on the key d, the nonce k and the digest only through its status. The theorems over the assembly outside `Across` keep the shim. They assume that runs compute their programs and leave a function of the words they are given (`Obeys`, `Leaves` in `Served/Obeys`). The listed cases have one position and one `cpu` per backend, and digests of 32 bytes and of the size of n.

| Code | Theorems |
| --- | --- |
| C over the assembly, for every `cpu`, length and position (1) | `Text.F.left*` and, for each class, `Text.F.Tuned.left*`, outside the interpreter's memory, and `left*_blank`, also inside it if all runs leave zeros, including those on public data; the seed is treated as public |
| C over the assembly, listed cases | `Text.F.forgets*` and `blank*` likewise, and `Across.F.Whole.clears*`, all of the work area, over the model of the assembly (4); with routines, on a digest of the size of n, `Text.F.Tuned.forgets*` (without ecdh_prepared) and `Across.F.Tuned.Whole*.clears*` (the 23 words named in [Routines](#routines)); the seed is treated as public |
| portable C, listed cases | `Text.CN.forgets*`; in ELF builds with assembly, for `cpu` 0, `Text.Elf.*.forgets*` and, for the runs, `cleared`; on P-521 also a digest of 64 bytes; the seed is treated as public |
| Rust, listed cases | `Rust.F.forgets*` and `blank*`, also in `Rust.F.Tuned`, as for the C over the assembly, and `Text.RN.forgets*` (in the build without the feature `asm`, and only for ecdh), with the seed treated as public; for the seed: `Text.RN.cleared_*`, `untouched_*`, `unseeded_*` |

The source of public_key, sign (in listed cases a digest of the size of n) and ecdh_prepared is constant time, as is the source of ecdh where named.

| Code | Theorems |
| --- | --- |
| C over the assembly, as text | `Text.F.any_time*`, for every `cpu`, PACE, MODE, CHOICE, length and position, and `glue_time`, for one `cpu` per backend and word CHOICE, both with zeros for the tables of curve and peer and the right stamp, for every stand-in that changes only the objects it is handed (`Tame` in [`../Edge`](../Edge/README.md); a reading of the interpreter shows that it is one); they observe the address of a program but not its words |
| the same, termination | one call of each, on zero inputs, terminates under an interpreter that only returns a status (`glue_goes*` and `any_time*_goes`, for each word CHOICE; on P-521, not for signing a digest of 66 bytes or more) |
| C over the assembly, ecdh | `Watch.cF*`, `Clang.F.watched` and `Watch.routedC*` (2, 3) |
| portable C | `Text.CN.timed_*`, with the peer G; the calls terminate. In ELF builds with assembly, under gcc 13, `Text.Elf.*.timed*` and, for the runs, `time`, for `cpu` 0; on AArch64 also `timed_dit`, with DIT and SB. There DIT reads as clear, its write is empty, and a constant stands for the word CPU, which `*_finds` show the runs to find on a text with a test in that place (matched by reading; the edits in `Elf/*N` are trusted). On P-521 also a digest of 64 bytes |
| Rust | `Watch.timeF*`, `Rust.time_F`, `Watch.routedTime*` (3; also blind to the words of a program) and `Text.RN.time*` (one `cpu` per build, 0 on x86-64 and the bits DIT and SB on AArch64; also a digest of 32 bytes), all of which include ecdh |
| the text that BASE loads ahead | `Unread.unreadF*`: as text, for 18 functions at eight positions, under gcc's switches, with the list of backends cut to one and with a stand-in for runs that ignores their tables, nothing shown depends on the address of that text (`hex`, `shorten` and the comb writer are replaced by functions that write any words); `Unread.cF*`, `rustF*`: on the IR, the four calls on secrets at one position (in Rust, the 28 curves above), under a watcher that does not show the tables, with the words of the text secret |

The remaining two claims are not stated for the portable C.

| Claim | C over the assembly | Rust |
| --- | --- | --- |
| the programs a call runs and what it passes to them; no d, k, digest or seed in local objects or the work area; the objects that hold them are not written, nor read after a clearing run (a peer's seed may then be written) (2, 3) | `Watch.cF*`, `routedC*`, `routedUnfitC*`, `closedC*`, `Clang.F.watched`, `closed` | `Watch.rustF*`, `rust_F`, `routedRust*`, `routedUnfitRust*`, `closed_F`, `closedRust*`; portable `Watch.port*`, on the code around words::run, for which the watcher is substituted |
| a call makes one run on secrets or none, returning its status and, if it succeeds, its output; a call that makes no such run fails, and in C its output contains nothing secret (2, 3) | `Clang.F.watched`, `Watch.routedC*` | `Rust.F.returned`, `Rust.F.Tuned.returned*`, `Text.RN.returned*` |

### Further calls

The [further calls](../../../code/small/C.md#further-calls) run their own programs, which fastp_extend writes and which are dumped with the others. Three calls work on secrets: multiply, public_keys8 and sign8. The translation of the Rust implementation is covered for all inputs, with the contract of the assembly as a premise, and the C implementation, check_claims apart, for listed lengths and counts. The modules are in `Extra`.

| Call | Specification |
| --- | --- |
| multiply, check_point, public_keys8, sign8, multiples | `Extra.Answer`: the status and all bytes of the output; the calls on eight inputs fail as a whole, with zeros |
| decompress | `Decompressed`: the points of SEC 1, section 2.3.4, or zeros and the status 1 |
| verify_multiples, verify_even, check_claim | `Accepts`: the status is 0 exactly for a valid signature or a true claim, one with A and R on the curve, s and h below n, and [s]G = R + [h]A. For verify_multiples, either the points are the multiples of the key, as multiples writes them (`multiples_right`), or one of them is off the curve |
| check_claims | `Verdict`: the status is 0 if all claims are true, and only if each group of claims is true or meets Σ wᵢ([sᵢ]G − [hᵢ]Aᵢ − Rᵢ) = 0, where wᵢ = 2^l − 1 − 2ρᵢ, ρᵢ is the number in the 16 random bytes of claim i, and l is 192 on P-384 and 176 on P-521 |

If one of a fixed list of claims is false, `Verdict` allows the status 0 for at most one in 2^128 of all choices of the ρᵢ (`verdict_rare`; for one group, `Batch.equation_rare`). verify_even and check_claim use [half-size scalars](../../../writeup/08-verification.md#half-size-scalars). Any pair of them that passes the test `short_pair` decides the equation (`half_size`), so the proofs of `checkClaim_real` and `verifyEven_real`, which are stated for our model of the lattice reduction `shorten`, use only the size of the pair that it returns. The statements do not say which path decides, so code that always took the complete path (ordinary verification, or single checks for a batch) would satisfy them. `Extra/Pinned` ties all specifications except the weighted equation of `Verdict` to definitions made of the functions of the executable specification, for strings of the size of the curve (`answer_iff`, `accepts_iff`, `decompressed_iff`), and `Extra/Standards`, except for multiples, to SEC 1 (`*_sec1`; for the calls on secrets, on keys and nonces in range).

| Runs | x86-64 (not mulx521; in ifma and ifma128 PACE below 16) | AArch64 | portable C |
| --- | --- | --- | --- |
| the three on secrets: result and, in assembly, constant time, clearing and an output on an input | `X86.secret_extra_f` | `A64.extra_F`, with the order of DIT (the output apart) | `Extra.PlainN.Run*`, from memory that is zero except for what the run is given |
| the run that reads eight digests of up to 65 bytes: result and, in assembly, constant time | `X86.eight_f` | `A64.reads_F` | the same, for 32 bytes |
| those on public data: result and, in assembly, what they leave in the memory | `X86.leaves_extra_f`; for the five runs with an output, also on the input, `hands_extra_f` | `A64.extra_F`, `extra_leaves_F`; for those five, `handsN` (neon and words on `base`; their results on the text: `serves_extra_F`) | the same, except for one program of the batches on P-521, which is read only within the groups |

Over the assembly, the C is read as text under the switches of gcc 13, in the build with all backends, on a curve and programs as they are dumped. The shim replaces the interpreter (for decompress, `stand` of `Across/Stand`), under the premise `Obeying` that each run computes its program. `Extra.joined_F` shows, under `Loaded` and for every `cpu`, that the runs of the assembly return what `Obeying` requires. For the classes with TUNED, `joined_f_u*` and `tuned_F_u` show this too and also give `Wholes`, but they exclude the run on eight digests. Over mulx521 neither join is stated, so `Obeying` is not discharged there. For the five runs with an output, the joins have the output apart from the input. The shim admits an overlap, and only `hands_extra_f` and `handsN` cover that case. They are applied to the rows below by reading. The drivers set CPU, MODE and PACE by copies of the formulas of `Check/Any`, and the copies are compared with the formulas by reading. The portable C is read in listed cases in the build without assembly and with `cpu` 0; each case is read under gcc 13 or clang, for x86-64 or AArch64, with no stand-in.

In the table, "every `cpu`" means every word that selects the backend, with or without TUNED and with any word CHOICE, which the calls of these programs leave free (`unchosen`, `unchosen_besides`); verify_multiples and verify_even, which can fall back to verify, have the word that `cpu` gives. Unless an overlap is named, the output is apart from the inputs.

| Call | C over the assembly | portable C |
| --- | --- | --- |
| extend writes the dumped programs and the stamp | clang's IR, every `cpu`: `Extra.IR.Extend*` | the same, in builds with assembly |
| multiply, check_point, public_keys8, sign8, multiples | every `cpu`, eight positions, digests of 32 and 48 bytes, two multiples; four positions for 64 bytes and for 3 and 6 multiples: `Extra.F.any*`. Listed cases with digests of 0, 20, 28 and 65 bytes and with the output on an input: `call*`. None is stated without the shim | `Extra.PlainN.Multiply`, `Point`, `Keys`, `Sign*` (20, 32, 48, 64 and 65 bytes), `Multiples*`; some with the output on an input |
| decompress | any count below 2^56, on any storage that holds curve and programs; only the output and the work area change: `every_count`, for 68 listed pairs of backend and `cpu`, one position each, all with the stand-in | twelve counts from 0 to 29: `Unpack*`; any count below 2^56, one position: `every_count` |
| verify_multiples | 2, 3 and 6 multiples with digests of 32 bytes, the size of n and 32 bytes, one position each, for every `cpu` without TUNED (ifma128 also with it) and, under `Wholes`, for each class with it; two multiples also with 28 and 48 bytes (P-521: 48 and 64), with TUNED only at 48 bytes and for some classes: `multiples*` | 2, 3 and 6 multiples with the first three lengths: `Several*` |
| verify_even | every `cpu` without TUNED (ifma128 also with it), 32 bytes, one position each: `judges12_*`; not stated for the classes with TUNED | one case, 32 bytes: `judges` in `Call12*` |
| check_claim | every `cpu`, one position each: `judges13_*` | one case: `judges` in `Call13*` |
| check_claims | not the call. The loops around the groups are proved for any count below 2^50, given that the groups of up to 83 claims which the call cuts, and single claims, are checked as specified, a premise that is not discharged (`Parts` in `checks_all`); only the *room* (the memory of a batch) and the work area change | one group of 4 claims, under different keys or under one key: `checked`; not the whole call |
| curve, programs and inputs are the same after the call as before | multiply, check_point, public_keys8, sign8 (32 bytes), multiples (two) and verify_multiples (two right multiples, 32 bytes, under `Wholes` with TUNED): every `cpu`, one position: `kept*` in `Extra/Kept` | not stated |
| rejections | a curve under every `cpu` that selects another backend, in all calls except extend, one shape of call each (`other*`); every `cpu`: any count of multiples but 2, 3 and 6, at one position (`any_count*`); digests of any length above 65 bytes (`long_*`). One `cpu`: the curve's stamp 1, that of the programs with its lowest bit flipped or (not in verify_multiples, verify_even and check_claim) 0 (`refused*`, `stamp*`, `extend_refused`); multiply without a seed (`unseeded`) | the same stamps for multiply, check_point, public_keys8, sign8 and decompress; any other count of multiples (`any_count*`) |

No theorem joins what fastp_init and fastp_extend write to the storage that these calls assume.

For verify_even and check_claim, it is proved of the text of `shorten` that it ends on numbers below 2^574, writes only its two arrays and computes its model (`loop`, `shortens`; the bound of 400 turns comes from the code itself). The checks read a text in which `shorten` is stuck on larger numbers, and without this test a call that ends there ends in the same way (`asserted`). So the statements are about the unchanged text together with three added functions that it does not call (`helped`).

For the Rust implementation, extend, check_point and the nine methods of the type `Extra` that extend returns meet, on a curve made by new or by `with` under a method, these specifications (those that verify as restated in `Verifies` and `Checked`, in which too little room or too few random strings are refused) for all inputs, keys and digest lengths and all counts that fit in a usize, [in the translation by Aeneas](Aeneas/README.md) (`further_portable`, under a method `further_method_portable`; with assembly only if it obeys its contracts, `Served` and `ServedMore`: `further_calls384`, `further_calls521`, under a method `further_method384`, `further_method521`). multiples writes values that meet the premise of verify_multiples (`multiples_verify`). The bound of 2^−128 is stated for one group (`weighted_rare`), and check_claims passes only if each group meets its equation (`passed_false`); the two are joined by reading. On the IR, extend and the three calls on secrets have results at one position, over the assembly with the shim and under `Obeying`, for any words CPU and CHOICE and any set, with listed values of PACE in ifma and ifma128 and of MODE on AArch64 (`Extra.IR.New*`, `Call*`, `PortNew*`, `PortCall*`; elsewhere PACE below 16). Digests have 32 bytes; those of 20, 48 and 64 bytes have one of the listed values each and, over the portable backend, only the build for AArch64 with one value of the bits DIT and SB. The curves that new makes for the listed words differ only in these words (`alike`). The words of the `Extra` named in these statements are computed by compiled code and proved to be those that extend writes.

Timing and clearing are stated for the three calls on secrets, in listed cases, with the output apart from the inputs.

| Claim | C over the assembly | portable C | Rust, on the IR |
| --- | --- | --- | --- |
| the work area depends on d, k and the digests only through the status; the seed counts as public | one `cpu` (with or without TUNED) and one position per backend, 32 and 64 bytes, under `Obeying`: `Extra.F.forgets*` outside the interpreter's memory, `blank*` also inside it if all runs, including those on digests and public data, leave zeros; not stated without the shim | `forgets*`, 32 bytes | `Extra.IR.Forgets*`, with the shim as for the C, and `PortForgets*`; 32 bytes |
| the source of public_keys8 and sign8 (32 bytes) is constant time | `Extra.F.glue_time*`, one `cpu` per backend and word CHOICE, one position, zeros for the tables of the curve, under `Tame`; `glue_goes`, without routines; not over words384 | `timed_*`, for x86-64 | the next row, only for the code around the interpreter |
| under the watcher (3): what all three show and pass to the interpreter, and what they leave (in sign8, but for what compiled code stores in the interpreter's memory between the two runs); calls without a seed, or with a wrong stamp in either the curve or the programs, touch no secret; sample calls end | `Extra.Watch.F`, clang's IR, each listed `cpu` and one for each class (few of them detected values), at one position, digests of 32 and 64 bytes, and digests of 66 bytes, which are refused | not stated | `Extra.Watch.crate_F`, `port_*`, any words CPU (below 2^32), MODE and CHOICE, any set, PACE below 16 (no case of a missing seed or a wrong stamp) |

### Other methods and layouts

fastp_init_with and `Curve::with` take [another method or layout](../../../code/small/C.md#other-methods-and-layouts), which are used for comparisons and are proved in part. In theorem names, m numbers either the ten methods, in the order of fastp.h, or the five layouts. Each has its own dumps, which replace parts of the backend's dump, name no routine and are read by Lean's kernel (`Reading.Fm*_read`, `Dumps.*y*_read`; the heads of the curves that the C below uses, `*head*_read`), except the dumps, heads and combs of the layouts for the portable C, which only compiled code reads. The C is read in listed cases, each with one `cpu` without TUNED (so they do not show that a method or layout turns routines off), one position, the switches of gcc 13 (clang's IR where marked) and the output apart from the inputs, with the shim over the assembly. Over neon and words, `A64.methodN_m` is stated on `base` ([below](#choice-of-backend-and-feature-detection)); the joins are stated on the text itself, without the clearing and the order of DIT.

A method changes two runs, that of ECDH and that for its tables; the others are those of the backend's dump (`Serves.under`).

| Claim, for each of the ten methods | Theorems | Cases |
| --- | --- | --- |
| the method's formulas (c/chains.h, copied to `../SmallBase/Check/ChainSteps`) double and add, barring exceptions, on every curve with a = −3 over a field in which 2 and 3 are not zero; for 0 < k < n no formula meets an exception but the last addition of SPLIT, where the doubling is selected | `Chain.all_sound`, `Room.window_sum` in `../SmallBase/Math`; `byMethod_real`, `windowTables_real` | both curves |
| the two runs keep their promises, that of ECDH in constant time and with clearing, and return what the shim takes from outside | on AArch64, `A64.methodN_m` (all modes), `joinedN_m`; for neon384 and neon521 in the next row, `Methods.F.under*` | the backends for AArch64 |
| fastp_ecdh satisfies `Answer`; the work area (over the assembly, outside the interpreter's memory) depends on d only through the status, the seed counting as public; over the assembly also the watcher (3) | `ecdh`, `forgets` in `Methods.F.Mm` and `Methods.CN.Mm`; `Methods.F.watched*` | ifma384, ifma521, mulx384 (there the shim is not joined to the assembly), neon384, neon521, portable |
| fastp_init_with writes the head of the curve (zeroed storage, interpreters that do nothing), or the whole curve on arbitrary storage (2) | `init` there; `Methods.F.init*` | the head on the same seven; the whole curve on mulx384, and on neon521 for three methods |
| `with` makes the curve, and its eight functions satisfy the specification, for all inputs and every `Cpu`; keys and peers pass between methods under one `Cpu` | [by Aeneas](Aeneas/README.md): `method_portable`, `method_a64`, `moved_with` | on AArch64 under `Extern`; on x86-64 only if the assembly obeys its contract (`method_crate*`) |

`with` refuses all values whose low byte is above 10 or whose other bits are above 5 (`with_refuses`). fastp_init_with refuses seven of them (`Methods.refused*`, with portable C, `cpu` 0 and zeroed storage, so they do not show that an earlier stamp is cleared).

For the layouts, the conditions under which no addition fails are those of the default (`Dump.Fine` in `Main`, checked for each dump), and on all 15 backends the stamps of the default and of the five layouts differ from each other and from 0 (`Layouts.Stamps.stamps`: one `cpu` per backend, zeroed storage, interpreters that do nothing). The first four rows concern at most ifma, neon and portable. On ifma and on neon, one layout has the default's dump (`*_same`), and so also has the default's theorems on runs and joins.

| Claim, for each layout | Theorems |
| --- | --- |
| the runs of key generation, signing and ECDH with a prepared peer keep their promises, in constant time and with clearing; these and the run for a digest of 32 bytes return what the shim takes from outside (`JoinedOn`); the two runs of verification that START changes on P-521 keep their promises | ifma only: `X86.key_*`, `sign_*`, `peer_*`, `leaves*`, `joined_fym` (PACE in `pacesOf`) |
| public_key, sign on 32 bytes and ecdh_prepared satisfy `Answer`, given the tables, and the work area (over the assembly, outside the interpreter's memory) depends on d, k and the digest only through the status; fastp_init_with writes the head (zeroed storage, interpreters that do nothing) | `keys`, `sign`, `peer`, `forgets*`, `init` in `Layouts`; over neon the shim is joined to the assembly only for the layout with the default's dump |
| over ifma384 and neon521, fastp_init_with makes the curve and prepare_peer writes the peer (2), over ifma384 joined to the runs that write the combs for one `cpu`; that these are the tables of the row above is read | `made_so`, `prepared`; `X86.prepares_*` and `makes_*` |
| in the portable C, the dumped comb of G that is read under secrets is right | `Dumps.portable*_image` |
| on all 15 backends, `with` makes the curve, its eight functions satisfy the specification for all inputs, and keys and peers of another layout are refused | by Aeneas: `layout_portable`, `foreign_layout`; in assembly, only if it obeys its contract, which is a premise without a witness (`layout_crate*`) |

### Choice of backend and feature detection

| Claim | C on x86-64 | C on AArch64 | Rust |
| --- | --- | --- | --- |
| which backend is selected, for all words `cpu` and both curves | `Text.chooses_x86`, under all switches FASTP_NO_\* | `Text.chooses_a64`, also without SVE and without assembly | `Cpu.chooses*`, `only_prefer` |
| which kind of core `choose_set` names for the backend, for all words `cpu` (the word CHOICE that follows from it: [Routines](#routines)) | `Cpu.c_chooses_set`, in the build with all backends; one kind for all words of a class (`Listed.one_set`, `words_F`) | the same | `Cpu.chooses4`, `5`, `10`, `11` |
| feature detection (2) | `Cpu.cpu_x86`, `cpu_finds`, `cpu_fused`, `cpu_bounded`, `cpu_ranges`, `tuned_x86`, `cpu_told`, `fields`, `direct`, `aimed` | `Cpu.value_a64`, `exact_covers`, `value_range`, `tuned_a64` | `Cpu.detect_x86`, `finds_*`, `fused_x86`, `bounded_x86`, `ranges_x86`, `detected_a64`, `told` |
| fastp_store_bypass under Linux asks the system to disable store bypass on 0 and to enable it on 1, 256 and 2^31, and returns 0 just if the system agrees, with a stand-in for prctl that accepts one request only (`bypassing`) (2) | `Cpu.store_bypass` | the same | not stated |

On x86-64:

- The bits for IFMA and mulx are set only if the processor reports the features that they represent; when it does, they are set under Linux if the highest CPUID leaf is below 256 (`Cpu.cpu_x86`, `cpu_finds`).
- The only other feature that the backends and their routines use is PREFETCHW, to which fastp_run_open384 adds FMA (`fields`, according to [our table of features](../Edge/Isa/Features.lean), for the code reachable through jumps and calls). All of these jumps and calls are direct (`direct`). A check on the text, which is not proved sound with respect to the model, finds that code addresses end up only in prefetches and flags, if calls and returns match (`aimed`; no `test` reads memory, `X86.machine_tests`).
- TUNED is never set without FMA, and the bit AVX2 is set only if the first word of the vendor's name is AMD's (`cpu_fused`). TUNED is set without IFMA only on AMD's cores or on the model of Skylake servers (`cpu_bounded`). NARROW, which selects ifma128, is never set (`cpu_x86`).
- For each vendor and model that cpu.c names, the value is 0 or is within a listed range if the core reports the features of mulx (`cpu_ranges`). That TUNED, AVX2 and the other bits that depend on vendor and model are in fact set is covered on just eleven samples (`cpu_told`).

On AArch64 under Linux:

- The word is determined by what the system reports (`Cpu.value_a64`, with `exact_covers`): the bits of AT_HWCAP and AT_HWCAP2, MIDR_EL1 (read only on kernels that answer for it) and the length of vectors.
- TUNED is set on Neoverse V1 and N3, and it is set on V2 if the vectors of the calling thread are 16 bytes long. The bit LANES accompanies it on V1 and V2 and, in combination with SVE2, selects the routine in SVE2 on P-384.

The AArch64 backends neon and words run no SVE instruction. Their `A64.runsN`, `writtenN`, `wipesN`, `leavesN`, `offeredN`, `stacksN` and `arrivesN` (on the text: `digest_forgotten`, `arrives_machine`) are stated on `base`, the code that has traps at the positions of these instructions, while `runs_F`, `written_F`, `wipes_F`, `leaves_machine` and `offered_machine` are stated on the text itself. According to our list (`A64.machine_everywhere`), the only forms in the text outside SVE, DIT and `sb` are those of Armv8.0 with NEON.

### Not proved

No theorem addresses any of these:

- detection on macOS (the only means by which Apple's cores obtain routines), on NetBSD and on OpenBSD, any other code that is conditional on these systems (`lint.py` pins the branches for these systems on x86-64, in cpu.c and x86_64.rs, and refuses more in these two files; of Apple's detection on AArch64 it pins only the condition in cpu.c), and that a core with IFMA has PREFETCHW, which the IFMA backends execute but which detection does not test for;
- calls in builds with the switches FASTP_NO_\*, outside the listed cases;
- in C built with assembly, over the portable backend: the verifications, fastp_init, the timing of ecdh as a whole, the switches of clang, Mach-O and values of `cpu` other than 0 (not counting timing with DIT and SB on AArch64);
- that prepare_key and prepare_peer of the C reject a curve whose `cpu` selects another backend, but for `cpu` 0;
- the result of ecdh_prepared with a wrong word CHOICE, which it does not test;
- that public_key, ecdh, sign and ecdh_prepared, as lowered by clang, terminate on all inputs (`Text.F.any*` and `clang*` state it for the source; `Clang.F.watched` and `Going/` cover samples);
- prepare_key and prepare_peer of the portable C as whole functions, and the clearing of the seed there;
- the interpreter's timing with respect to the random scale while it builds a peer's tables (except in ecdh of the portable Rust, `Text.RN.time1*`), and whether the comb of a point used once lies at the scale of the seed;
- that the [tag bit](../../../writeup/13-constant-time.md#apple-m2) (bit 15 of stored digits), the alternating-bit mask (on limbs that the inversion stores) and the random scale keep Apple's data-dependent prefetcher from acting, or that the [rule on strided loads](../../../code/small/MACHINE.md#granite-and-emerald-rapids) does the same for the prefetcher of Granite and Emerald Rapids;
- in the IR of the portable Rust, the composition of new and prepare with the other functions (which the translation by Aeneas covers for results), and DIT, registers and stack;
- the order of calls to `table` for points at a random scale, and the copies of a comb's starting point next to its entry 0;
- that in C the two verifications, and all calls of the portable backends, leave curve, key, peer and inputs unwritten (the parser rejects C that drops `const`, and the tests make the calls on read-only pages);
- on x86-64, that a run on secrets leaves zeros in the interpreter's own stack frame, above the stack that it clears;
- the page-by-page probing of the stack, on x86-64 outside `strict*` and `alone*`, and on AArch64 outside the handlers that call routines;
- under another method: the runs on x86-64 and, on AArch64, the return address, the frame and what public runs leave; in C, the backends that are not named, all functions but ecdh and init, other values of `cpu` (any with TUNED, which detection gives on cores with IFMA) and positions, the rejection of a curve or of a missing seed (also under the watcher), overlap, timing of the source and calls without a shim; in Rust, timing and clearing;
- under another layout: the assembly on neon (except for the layout with the default's dump), the assembly and the C on mulx, avx2, ifma128, sve and words (except for stamps), ecdh, the verifications and prepare_key, and their runs other than those named; in C, other values of `cpu` (any with TUNED), digests of other lengths, overlap and wrong stamps; the stricter statements; timing around the interpreter and in the portable C; calls without a shim; that init and prepare_peer write the tables over ifma521, neon384 and portable; in Rust, timing, clearing and the join to the assembly; a method and a layout together;
- the values made from the seed that compiled code leaves on the stack, and the margin and the `noinline` function in words.h that bear on it (tested);
- the stack depth of compiled code.

For the further calls, no theorem addresses these:

- their runs on mulx521 as a whole (the parts in `Extra/X86` lack one run and are not assembled), and the join of the translated Rust to the assembly for a whole build;
- check_claims in C as a whole function (rejections apart) and, over the assembly, its groups;
- in C over the assembly: results under the switches of clang, digest lengths, counts, values of `cpu` and positions other than those named, verify_even in the classes with TUNED (even those without routines), any call without a shim or stand-in, and that no member of a family is missing (this relies on the scripts in `Extra`), and that the functions which the statements on verify_even, check_claim and check_claims put ahead of the C hide none of the C's own;
- in C over the portable backend: the calls in a build with assembly or with `cpu` other than 0, and extend in a build without assembly;
- on the IR of the Rust implementation: the calls on public data, and values of PACE, digest lengths and positions other than those named;
- calls on a curve of another layout or, in C, of another method, one theorem covering the chain from init and extend to a call, that curve, programs and inputs are not written and restored during a call, and that verify_even and check_claim leave them unchanged;
- `Strict` and `Ordered` for their runs and, on AArch64, the frame and the return address;
- the timing of multiply in the text of the C and in the portable C (except for its run on the secret: `Text.CN.time_*`), the timing of the interpreter in the portable Rust, statements under the watcher that take public keys and signatures as secret (as `closed` does), that a call returns the result of its run on secrets, and inputs that change during a call;
- the depth of the stack that their runs clear on x86-64;
- how often the complete path runs.

### Cases

#### (1) The six functions

Over the assembly, `Text.F.any*` (except `any_time*`) and `left*` hold for every word `cpu` below 2^32 that selects the backend without TUNED (ifma128 also with it; `cases_cover`, `fields_cover`), and `Text.F.Tuned.any*` and `left*` for those with it (`routed_cover`). They hold for every digest length and each of the eight positions of the work area within a cache line, in a build with all backends, and they state that the calls terminate. Such a claim is a family of theorems, one for each function, position and listed value of the bits of `cpu`, with a second for digests shorter than n where the function takes a digest. Commands that run while Lean builds, and not a theorem, check that no member is missing:

| Command | Families |
| --- | --- |
| `all_cases` (`Text/AnyAll`) | `Text.F.any*` (except `any_time*`), `other*`, `Text.CN.long*` |
| `all_routed` (`Whole/Cases`) | `Text.F.Tuned.any*` |
| `all_joined` (`Whole/Joined`) | `ends_*` |
| `all_writers` (`Clang/AnyAll`) | `Init.F.Any.init*`, `Clang.F.any_key*`, `any_peer*`, `wrong_*`, `other*` |
| `all_left` (`Steady/Cases`) | `left*` |
| `all_wrong` (`Choice/Cases`) | `wrong4_*` |
| `all_new` (`Rust/AnyNew`) | `Rust.F.any_new*` |
| `all_crossed` (`Across/Crossed`) | a case of `Across.F.Tuned.Whole*` in each class |
| `all_detected`, `all_watched` (`Listed/Cases`) | `Text.F.Detected.function*` and `clang*` at one digest length, and `init*`, at each detected word; the cases with routines under the watcher and of `Rust.F.Tuned.function*` |

In the stage `refused`, `families_seeded.py` tests, on one or two calls of each command, that the command refuses missing members and members that say `True`. The commands compare names, cases and part of each statement, but do not compare all of its premises, dumps and formats. For the other families, completeness relies on the scripts that write them.

The driver lays out curve, key and peer, sets CPU, PACE and MODE as fastp_init does, reads CHOICE from the head of the class and keeps the output apart from the inputs; a rejected key or peer has the stamp 0. The digest lies in an array of the size of n: only the listed cases exclude reads behind a shorter digest, on which the shim makes the run with zeros in front (`digest_same`).

In the x86-64 build without assembly, `Text.CN.long*` hold for every `cpu` (`long_cover`), every position and digests of at least the size of n. `Init.chained_*` are restricted to the listed cases (with routines through `chained_chosen`).

The other theorems, the listed cases, are stated for the digest lengths, values of `cpu` and positions of the work area that their names contain; a name without a position stands for one, and in `Text.CN` a name without `cpu` stands for `cpu` 0. `secret_*`, `dit*` and `portable` sign a digest of the size of n, and `lengths_*` digests of 0 to 49 (P-521: 67), 128 and 2^64 − 1 bytes.

For the C over the assembly without TUNED, the names give about ten lengths for signing (four with the output overlapping an input), five or six for verification and two or three for verification with a prepared key. All of these lengths are at most 128, except over mulx384, where signing has six lengths from 256 to 2^64 − 1 and verification has 2^32, and over ifma521, where signing has four lengths from 256 to 2^64 − 1.

The listed values of `cpu` include the values that fastp_cpu returns for the backend in a build with all backends, with TUNED and the bits that only select routines removed (on AArch64 under Linux by `Cpu.value_range`, otherwise by reading cpu.c; ifma128 has two values), and under each of these values every function is covered for at least one length. A few more values select a backend in builds under FASTP_NO_IFMA, FASTP_NO_AVX2 or FASTP_NO_SVE; no theorem compares their curves with what fastp_init writes, and the runs under them are the runs of the assembly with all backends. The cases with TUNED are in [Routines](#routines). They do not include the words of AArch64 cores that lack SB or DIT where the named cores have them; the exceptions are Neoverse V1 without DIT and, in `Text.F.Tuned.clang*` and `over*`, V2 and N3 without both.

Over the assembly the source is parsed under the switches of gcc 13, `clang*` excepted (on secrets each `cpu` and a digest of the size of n), and a run is a function external to the source (`Check/Shim`, `Check/Any`; note (4) does without). `runs_*` and `secret_*` parse the portable C under the switches of both gcc 13 and clang, for x86-64 and AArch64; `time_*` and `timed_*` parse it under both for x86-64; `dit*` use gcc 13 for AArch64, the rest of `Text.CN` gcc 13 for x86-64. The texts of `Text.CN` do not define ELF or Mach-O; in a build with assembly, `Text.F.portable` gives the results of the four functions on secrets over the portable backend, for `cpu` 0 and one position.

For a rejected key or peer the premise on its tables is void, since any words hold a table without entries (`lax`; over the assembly, in listed cases, `refused_any`, with `dumps_formats` for digests of 0 and 32 bytes and of the size of n, and for the stamp 0 and one `cpu` per backend `Init.key_stale` and `peer_stale`). `Answer.take`, on digests longer than n, concerns the specification and not the source.

#### (2) C lowered by clang

Of the theorems marked (2), those on the C read it as lowered by clang 18 (not by gcc), except `unmade_refused` and the last call in `handed*`, which read the source. `Init.F.Any.init*`, `Clang.F.any_key*` and `any_peer*` hold for every `cpu` that selects the backend (`others_cover`; for init, `cases_cover` and `routed_cover`), for each of the eight positions (for init in a class with TUNED, one) and for any earlier content of the storage (in a key or peer, one word repeated behind the backend's tables) and the work area, with curve, key and peer known to be aligned to eight bytes only and the point in an array of its own. With the point inside the key or peer, at two or three places, `inside_*` hold for every such `cpu` at one position. `key*` and `peer*` with the point inside, and `Clang.F.refused*`, have one `cpu` and one position per backend; over mulx384, ifma384 and neon521, `key*` and `peer*` add one to three cases with the point apart.

#### (3) Timing and the watcher

Under the watcher and in the timing theorems on the code around the assembly, a stand-in takes the place of the interpreter, its clearing included.

`Watch.cF*`, `rustF*`, `timeF*` and, for the portable builds, `portX86*`, `portA64*` and `portPlain*` (`Steady/`) hold for any values of the words CPU, PACE and MODE on one curve for each backend and each listed case with routines, for digests of up to 72 bytes and for eight positions (one for prepare_peer, and one for sign in Rust). The curve of each class begins as one of these, except in the three words (in C, `Watch.cover*` in `Routed/`; in Rust, `any_new*`, whose curves are matched with the watched ones by reading). They treat what the output held before as public, and the digest lies in an array of the greatest length of its case. They compare calls that terminate, and [sample calls](#scope-of-the-statements-on-timing-and-residual-data-in-the-ir) are shown to do so.

The other theorems use the cases of the timing theorems for Rust (the watcher adds prepare_peer and other treatments of the seed, `Mode` in `Check/Watch`): each named `cpu` with one position, the output disjoint from the inputs, and digests of 64 bytes. For the first `cpu`, digests of 0, 20, 32, 48, 65, 66 and 128 bytes are added (for `Text.RN.returned*`, the lengths in the names; for `closed`, the cases named [below](#scope-of-the-statements-on-timing-and-residual-data-in-the-ir)). With routines (`Routed/Cases`) the cases are public_key, ecdh and sign on 64 and 128 bytes; `routedTime*` add ecdh_prepared and the empty digest, and `Tuned.returned*` add ecdh_prepared and 32 bytes.

In further cases of the watcher a call has to touch no secret: in C, ecdh or prepare_peer is given no seed, the curve's stamp is 0 or is its own stamp with one of the bits 0, 9, .., 63 flipped, or the curve has the portable backend; in Rust, the peer has one word too few. The stamp of a peer is an arbitrary word (C). In sign the watcher admits one run that reads the digest, or any number of such runs in sign8, and, unlike the theorems on results, it does not tie its input to the digest. Under the watcher, from offset 72 onward, the bytes of a secret digest are the bytes of d.

Values that runs compute from the random scale may stay in the work area after ecdh: `unseeded_ecdh*` excepts the peer's table and the elements above those that its program clears. prepare_peer clears them. In C, compiled code does this after the clearing run. After that run the watcher admits END 1 as the only run; it lets the code write the elements and the peer's seed but not read them, and then shows the whole work area. In Rust it shows only the elements, as END 1 finds them. In both languages, these statements do not exclude such values in local objects.

#### (4) Calls of the assembly as runs of the model

The premise is `ForeignOn` (a call of the assembly from compiled C on a program of the backend is a run of the processor model, [below](#calls-of-the-assembly-from-compiled-code)), and for `clears*` there is a second premise, `Blind` (the addresses of a call on secrets do not depend on those secrets); for the six functions over avx2384 with routines the premise is `Twofold`, which consists of one `ForeignOn` for the backend's entry and one for fastp_run_open384. The drivers remain. Outside `Across`, the theorems on C and IR over the assembly keep their shims, also those for every `cpu` or length.

## What is trusted

The theorems depend on the models of processors and languages, the programs that bring code into the form Lean reads, the drivers and stand-ins representing callers and interpreters, and, for binaries, the compilers. [SOUNDNESS.md](../../../SOUNDNESS.md#trusted-base) numbers these items for the entire note.

### Lean's kernel, models and parsers

- Lean's kernel and the definitions in Mathlib.
- The rules of [`Observer.standard`](../../../../000015-processor-model/README.md#the-rules), which say what is observed by a statement that the assembly runs in constant time.
- The processor model of [note 000015](../../../../000015-processor-model/README.md), what [`../Machine`](../Machine/README.md) adds to it, and the model of C in [`../Edge`](../Edge/README.md), together with what their pages list, and that the time processors take does not depend on what the models do not observe. Floating point has a meaning in one rounding mode, on zeros and normal numbers ([record](X86/model.txt) of the comparison with a processor). SVE is modelled for any vector length, and two lanes represent all bits above 128 (compared with qemu at 128 and 256 bits, [record](A64/model.txt)).
- The parsers for C and LLVM IR, which run as compiled code during elaboration, and `../Kernel/Written` with `Isa/Kernel/Quote` of note 000015, which write their values out as terms. A statement names a parsed program, with its driver and edits, by a written-out value (`written%`), and some lists of cases and the words that storage holds in `every_count` (`lays`) are named in the same way. `statements.txt` gives the term that is evaluated, with long texts such as the dumps elided, and the text of the parsers; `check.sh report` recomputes each value, again by compiled code.
- The compiled code that splits each file into lines or words (`text_lines`, `text_words`) and that computes the lines of the stubs (written-out values). Lean's kernel then parses the texts `machine.S`, `A64/inline.S`, `X86/cleared.S` and the stubs, and recomputes the dumps, tables, residues and heads of curves from their files (`Reading.*_read`; not those of other layouts for the portable C). The texts that are cut out for the routines are parsed by compiled code, and Lean's kernel finds their instructions and data in `machine.S`.
- The forms parsed by `../Edge/ReadC` for this code, tested against gcc and clang by `../Edge/test/forms.py`, with `lint.py` covering what lies beyond the parser (unread files, attributes, prototypes, and conditions in `c/` and `asm/` on macros outside a list); its switch skewN, the work area's position within its cache line; and the edit that, for `timed_*`, `glue_time`, `any_time*`, `Text.Elf.*.timed*` and `unreadF*`, puts the backend in use into every entry of `fastp_fields`.

None of our models includes IBT, BTI, pointer authentication ([on sail-arm](../../sail/README.md), the main calls, the further calls and other methods are proved with `bti c` and with the return addresses of the interpreter and the routines signed, given that authentication undoes signing), unwinding, the frame that the operating system writes when a signal arrives, or the effect of a barrier in making DIT take hold.

### Texts, dumps, IR and compilers

- `X86/text.py` and `A64/text.py`, which put the assembly into the form that the model reads. They expand repetitions, evaluate distances between labels and, on AArch64, read the two instructions that form an address as one instruction. For one build (ELF, GNU as, all backends) they compare the bytes and the places of the exported names (on x86-64 of the entries only, not of fastp_text384 and fastp_text521). `make check-bytes` in code/small finds the same bytes in programs that gcc, clang and rustc build with its options; some other options change them. Neither Mach-O nor the FASTP_NO_\* switches are compared. `paciasp` and `autiasp` are treated as `nop`. `A64/returns.py` checks that they alternate, that each `paciasp` follows a label and that each `autiasp` precedes a `ret`, and it writes `A64/inline.S`, the inline assembly of the Rust implementation's `clear_registers`, from the text pinned in `Rust/asm.txt`.
- `Dump/dump.c` and `Text/image.c`: that the programs, constants and tables in the dumps are those that fastp_init and the comb writers produce. For each backend, one value of `cpu`, without TUNED, is dumped, and the theorems on a set put its word CHOICE into that dump. Programs depend on no input other than the length of a digest, and they depend on `cpu` only through the backend and the words CPU, MODE, PACE and CHOICE. For what fastp_init stores before the tables over the assembly, `Init.F.Any.init*` with `Init.heads`, `heads_alike` and `heads_tuned` prove the dependence of clang's IR on `cpu`. Consecutive calls of `table` are listed by element.

  `Methods/dump.sh` and `Layouts/dump.sh` run this program, edited to call fastp_init_with. The first keeps the program of ECDH, the program for its tables and the method's words. It takes the rest from the backend's dump and fails if anything other than the tables of G differs from that dump (`under` in `Check/Tape`). The second keeps the constants and shapes, together with the programs and writers that differ, and takes the rest from the backend's dump without comparing it (`Check/Laid`).
- `Check/Llvm` ([tests](Rust/test/README.md)); rustc 1.89 with its core library, clang 18, and the passes and edits of the scripts `lower.py`. `lowered.txt` ties the IR to the code. `refuse.py` rejects a crate that depends on the environment (except for its version, and for FASTP_METHOD in one pinned line under a cfg of the tests) or on the driver, that acts at link time, or that contains assembly beyond what `asm/` and `asm.txt` hold. We read elf.inc and the crate's four macros and pin them by digest (`pins.txt`).

  The IR of the Rust implementation's crate comes from cargo's release build for Linux on x86-64 and AArch64 (unwinding, no overflow checks; without the feature `asm` for x86-64 only). It is taken in the form rustc passes to LLVM without rustc's own inlining, once `lower.py` has dropped the paths that unwind, has inlined core, closures and eight short functions, and has run lower-expect, sroa, instsimplify and dce. Under `panic=abort` the texts coincide after five of LLVM's simplifying passes, apart from names, the order of blocks, `nounwind`, `uwtable`, alias scopes and branch weights (`Rust/modes.sh`; not for `Vec`). Builds for other systems, Miri, the fixed-x18 feature and other target features are not read. The IR of the C is the one clang produces at -O2 for Linux with all backends, taken before LLVM's passes, once `lower.py` has run always-inline, lower-expect, sroa and dce. For detection and fastp_store_bypass, `Cpu/lower.sh` compiles cpu.c by itself and runs sroa.
- The C and Rust compilers, the assembler and the linker. The C function `burn`, which clears the stack and whose source is pinned in `ReadC`, `fastp_clear_x18` and the barriers in compiled code are parsed as empty. The effects of `drain` and of the `zero_call_used_regs` attribute are trusted. On x86-64, `drain` makes 64 stores of zero at the start of calls on keys and nonces and after the run that reads a digest. In C it does so only in builds with the assembly. `lint.py` checks where the C and the Rust call `drain`. On x86-64 the watcher checks that it has run before the run that reads a digest and again before the run on secrets, and, in C, that no secret is accessed before it. On AArch64 the watcher checks, in the calls that it watches, that x18 is cleared before the first run of the assembly and between each run and the next, in C by `fastp_clear_x18` with that attribute, and `lint.py` checks these calls and that `clear_registers` has the attribute.

The controls in `Dump/Glue*`, `Methods/Glue*` and `Layouts/Glue*` run as compiled code. They check the programs that call no routine, except those of the further calls, against a definition of the interpreter (`OnTape` in `Main`) and against a hand-written model of curve.c (`OnGlue` in `Api`). No theorem depends on them.

### Drivers and stubs

The drivers wrap the C or the Rust and act as its caller, and the stubs act as the caller of an interpreter. Inputs lie in separate arrays. We trust:

- the drivers around the C, in `Check/{Text,Shim,Any,Seam,Clang,Init,InitC,AnyIR,Prep,Watch,AnyWatch}`, `Text/{AnyForget,AnyRefused}`, `Elf/*N`, `Unread/{Source,Lowered}` and `Choice/Sound`, which also respells the test of CHOICE in curve.c with an exclusive or (`spelled`);
- the drivers around the Rust implementation's crate and feature detection, in `Check/{Flat,Port,Steady,AnyWatch,Returns,Needs,Crate}`, `Port/{Clears,Returns,Watch}`, `Rust/{driver,exports}.rs`, `Rust/AnyNew` and `Cpu/{small,vec}.rs`;
- the versions of these drivers that are assembled with routines, in `Whole/F`, `Whole/Detected/F`, `Across/{Routed,Tuned}/F` and `Rust/TunedF`, and the versions edited for other methods and layouts, in `Methods/{Lowered,Makes}`, `Layouts/TextF`, `Layouts/TableN`, `Layouts/ClangFym` and `Methods/F*`;
- the stand-in for prctl in `Cpu/Bypass`;
- the stubs of `Check/Stub` and `Check/Routine`.

To count the runs and to check where the memory is located, the text of the C is given a word behind the curve and a seventh argument in its calls through `field->run` and in its calls of fastp_run_open384 (`joint`, `ahead` and `seventh` in `Check/Shim`). In the IR, a word outside all objects holds the count (`counted` in `Check/Flat`). The texts of `Across` keep a seventh argument, which is the distance from the memory to the end of its object (`spanned`, or `opened` for fastp_run_open384), and they keep the count in the IR (`counter`).

To obtain results for all values of `cpu`, the drivers set the words CPU, MODE and PACE according to formulas. `Init.F.Any.init*` check the formulas of `Check/AnyIR` against fastp_init. `Check/Any`, which puts 24 words behind the curve instead of one, repeats them and computes PACE for the runs of each function (compared by reading). The curve of a detected word is the curve of its class, with CPU, PACE and MODE set by these formulas. `Detected.init*` and `Across.F.Tuned.init*` check this curve against fastp_init, using interpreters that do nothing.

Unlike the real callers, a stub keeps the program, the memory and a copy of the tables on its stack, and it fills the memory that the run works on with one word. `X86.StubCalls.stubs_call`, `X86.routine_stubs_call` and `alone_stubs_call` check in Lean's kernel that the stub's code writes the dumped program and constants, with its PACE and the set's CHOICE, and then calls the entry of its backend. They do not check that the inputs, output and tables are the ones that the stub was given.

We also trust that the Rust implementation's keys and peers are held in `&mut [u64]`, or in Vec for mulx384 and ifma521, and that curve, key and peer stay unchanged between calls. Under that assumption `Init.handed384`, `handed521` and `handed_ifma` join init, prepare_key and verify_prepared of the C over mulx384, neon521 and ifma384, each for one `cpu` and one digest length, and `handed_peer` joins init, prepare_peer and ecdh_prepared over mulx384 for one `cpu`. The tables and the key's point or the peer's seed pass from call to call; the driver of the last call sets the stamp itself, given that prepare has written it. The curve's words before its tables are one list in the three drivers, whose constants, stamp and programs `Init.heads` states for each listed value of `cpu`. `handed_tuned*` are these four chains on a curve with routines. In them, the driver of prepare lays the head without TUNED, sets CPU, PACE and MODE by the formulas and lets CHOICE be any word; the two heads differ only in these four words (`heads_tuned`).

For the further calls we trust the drivers named [below](#statements-to-read), as they are assembled and edited in the generated modules of `Extra`, together with `Extra/lower.sh` for clang's IR. A driver lays the dumped words into the structure that fastp_extend writes and leaves any words elsewhere (zeros in `timed`, for the timing of the source); `Dump/dump.c` considers a word written if it comes out the same over zeros and over ones. For decompress on any count and for the loops of check_claims, the statements call the function itself (`DecompressesAll`, `ChecksAll`), and the callers that lay these words have no use outside the proof. For `checked` on the portable C, reading shows that the driver lays, in their dumped form, the eight spare claims which fastp_extend writes to fill a group.

### Calls of the assembly from compiled code

A call of the assembly enters the theorems on C and IR either as a run of the model, under a premise, or as a stand-in, which in most theorems on results is the shim. For the translation of the Rust implementation the premise is [`Extern`](Aeneas/README.md#what-is-trusted).

We trust that a call of the interpreter from compiled C is a run of the model, which is the premise `ForeignOn` in `Across/Fitting`, on the definitions of `Across/Foreign`: the code starts by the calling convention on memory that holds the caller's objects, with room on the stack and the interpreter's memory on a cache line, and the caller finds what the code has left. Calls that are handed the same words have the same addresses, and all calls have the same MXCSR. `Across.F.Whole.clears*` also assumes that the addresses of a call on secrets do not depend on them and that its output lies apart from its inputs (`Blind`).

The theorems without a shim on the six functions, init and prepare in C, `Across.F.Whole` and `Across.F.Written` with their versions under `Tuned`, cover listed cases. Their premise binds only those calls whose program, sizes and constants are those of END 1, of a program in the backend's dump (`Asked`) or of a program of its comb writers (`Built`). The four public words are bound as follows.

- In `Across.F.Whole` and `Across.F.Written`, CPU may have any value, MODE may have any value on x86-64, PACE may have any value below 16 (in signing, the runs on digests and END 1 the values of `pacesOf`), and CHOICE is 0.
- In `Across.F.Tuned.Whole*`, CHOICE is the word of the case, and the bits of PACE that routines read are those that its `cpu` gives; two of the ten sets that differ in these bits are reached by no case. On x86-64 PACE takes the values of `pacesAt` (`Check/Routine`). If the word of the case is 0, PACE and the stack are bound as in `Across.F.Whole`. The stack has room for the pages that CHOICE names (at least 32 KiB over avx2384).
- In `Tuned.Written.*`, CHOICE is free.

The premise can be met in three ways:

- with all regions apart (`met_x86`, `met_a64`, stated for `Foreign`, which binds all calls and so implies the premise, with the stack of calls without routines; with routines, `blind*`);
- by any addresses and entry states that obey the rules above, meet the premises on layout below and hold the words of these calls (`on_met`);
- for `Asked`, with the output at the address of an input (`aliased_x86`, `aliased_a64`; with routines, `met*` beside each `Tuned.Whole*`).

Outside `Across`, the theorems on C and IR over the assembly keep the shim. Examples are `Text.F.any*`, `Text.F.Tuned.any*`, `left*`, `blank*`, `Init.F.Any`, `Clang.F.any_*`, the chains of calls and the Rust implementation's IR. Timing and the watcher have dedicated stand-ins. For these theorems, we trust that a call from compiled code fulfils the premises on layout: that memory is on a cache line, that there is room on the stack, that program, tables, inputs and output are disjoint from the memory, and that the output is disjoint from program and tables. We also trust that the call acts on C's objects the way the shim does, leaving the memory in a state determined by the words it receives. This last part is proved for runs on public data, in a form in which the state depends on addresses too (`X86.leaves_f`, `built_f`, `A64.leavesN`; with routines, `X86.S.leaves`, `higher_left_f` in ifma, and `A64.Routed.S.left`). It matters for ecdh and prepare_peer, which read the seed before runs on public data.

The cells that the shim keeps (`shimKept`, found by reading) are among those that a call is proved to keep (`Text.kept_x86`, `kept_a64`). The joins hold for every return address and all saved registers, by `saved_F` in `Init/Saved` and `JoinedAny.saved` in `Init/SavedBy`. `JoinedAny.saved` is a lemma on every join for all `cpu`, applied to two joins with routines in `saved_tuned`. `ends_*`, `Detected.over_*` and `handed*_saved` state it themselves. It is not stated for `Choice.joined`, for the joins under other methods and layouts or for the joins of the further calls. On x86-64, `joined_F` of `Prep` and `Init` is stated for the two values of PACE that a `cpu` gives the comb writers. Their shim (`Prep.shim`, `Clang.anyShim`) tests for these values in the IFMA backends only. Join and shim agree, and this is found by reading (`Init.handed_ifma` names both for one `cpu`).

### Assumptions in the IR model

The model fixes the layout of addresses, and it restricts what memory can hold where a case supplies nothing. The parser tests most of what the IR promises, leaves three promises on parameters and the independence from uninitialised bytes to controls, and ignores the promises and faults listed below.

The model has one layout of addresses: objects lie at multiples of 2^32, and curve, words, keys and work area at the positions named. The address of the work area can be used as a number. In Rust, in fastp_extend and under the watcher of the further calls, the addresses of curve, words and keys can be used as numbers as well. In all cases, bits 6 to 31 of these addresses are zero, so code that depended on these bits would pass. A lint, `addresses.py`, finds by patterns that, apart from taking differences of two addresses, testing for null and copying, the IR computes on these addresses only to find the cache line (`to_line`, `memory_of`), and that clang's IR takes only locals and constants to be aligned to more than eight bytes. In C, only the work area changes position; curve, key and peer are treated as aligned to eight bytes, as fastp.h asks, except in fastp_extend and under the watcher of the further calls, where the curve lies on a cache line. An execution whose result would depend on other addresses is treated as one that breaks a promise, or gets stuck (see below).

What a case does not supply to the Rust implementation holds arbitrary words: a comb of G that the call does not use, the words of a key or peer beyond the tables of its backend, and the bytes of a digest from offset 200 on. For timing and under the watcher, whose digests are shorter, these words are inputs of their own (`renewed` in `Check/Steady`), as are the unused words of the C's curve and peer under the watcher (not those of the peer that prepare_peer writes). Elsewhere, most of them repeat the previous contents of the work area (`unknown` in `Check/Flat`), and so do, in C, the combs under prepare_key and prepare_peer, and curve, key and peer under `Clang.F.wrong_*` and `other*`. Code that relied on the two being equal would pass. For the Rust implementation's results, the translation by Aeneas has no such limit.

Uninitialised bytes hold 0 in Rust. In C they are one unknown word, 0xa5 under the watcher and 0 in feature detection. In Rust, and in C under the watcher and in feature detection, an object keeps its previous bytes when its lifetime restarts.

Flags, attributes, ranges, lifetimes and calling conventions are tested wherever the text promises them, with the exceptions below. The three promises noalias, readonly and nocapture, together with the independence from uninitialised bytes, have no coverage beyond controls. For the Rust implementation, `Rust/Readings` covers the promises on ifma521, neon384 and the portable P-384 backend, and it covers the bytes for the four calls on secrets; `Rust/Junk` replaces 0 with 0xa5 on three backends. Neither runs with routines or with the further calls. Elsewhere the controls are the samples of `Rust/test/differ.sh`. Its reference is LLVM's interpreter, which does not check the three promises.

The parser ignores what inlined functions of core, closures and eight short functions of the Rust implementation promise about their parameters, the scopes and types of accesses, the attributes dead_on_unwind, allocptr, immarg and elementtype and those declared for intrinsics, strlen and dealloc, member bounds, use after deallocation, and pointers loaded as numbers or numbers loaded as pointers (and, in C, casts between the two).

An execution that breaks a promise calls an external function, which the statements on timing forbid. A broken nuw or nsw of add, sub, mul or shl gets stuck instead, except in the statements on timing and under the watcher, where only C's nsw at 128 bits does. An execution that panics, fails an `llvm.assume`, leaves its object, misaligns a word or meets a form that is not read gets stuck, and the statements that calls terminate are the only ones to rule that out. An intrinsic with overflow gets stuck when it overflows, but in the statements on timing and under the watcher it returns its flag, and the nuw flag of a truncation from a byte to a bit is ignored where the byte is an extended bit (`Check/Carry`).

Some functions and instructions are replaced or given a fixed meaning.

- Around the assembly, seven functions of the Rust implementation on numbers (`pure'` in `Check/Flat`) run on copies of their arguments, which the watcher treats as observed. In portable Rust the functions of `units` in `Check/Port` run on copies, except in the statements on timing and under the watcher.
- `Port.renest` regroups one loop. For timing and under the watcher, `Port.carrying` takes the carry of adc and sbb without a comparison. For timing, `Port.tell` supplies the status of the run on secrets from outside.
- Barriers, clear_registers, dealloc, the write that restores DIT and the assembly of drain and clear_x18 in the Rust implementation are empty; the statements on timing of the portable Rust observe the argument of clear_registers. The assembly that reads and sets DIT returns a constant, which is 0 and, in the results on secrets of the portable Rust, also 2^24. cpuid, xgetbv, getauxval, the read of MIDR_EL1 and prctl's answer on the length of vectors return arbitrary words.
- The text that BASE loads ahead is taken as a constant of zeros, the same for both curves in the IR of both implementations, so these statements do not see which text is loaded (`texted` in `Check/Flat`). `Unread.*` cover code that would depend on these words, on the IR only in what public_key, ecdh, sign and ecdh_prepared show, pass to the interpreter and leave. Their drivers, with the edits in `Unread/{Source,Lowered}`, are trusted.

The controls in `Rust/refused.py` demonstrate that the scripts, or rustc as they run it, reject a list of ways to make cargo's build diverge from the IR. Because the list's completeness is not established, finding any others requires reading the source.

### Scope of the statements on timing and residual data in the IR

These statements see objects in memory as the call leaves them; registers, spills and copies of a secret in variables are invisible to them. The status of every run, the public key and the signature are treated as public: the call returns the last two and the status of its sole run on secrets, and the other statuses are among the facts read below. The statements compare terminating calls.

Further values are treated as public in some statements. On P-521, a digest of more than 65 bytes is public under the watcher. `Rust.time_F`, `Watch.timeF*` and `routedTime*` keep it secret but do not compare the stack. In these three, the seed, the tables at the random scale and the previous contents of the work area are public for ecdh. Under the watcher, the seed is secret except in one further case of ecdh. Wherever the memory left behind is compared, the following still count as public: the values computed from the seed by runs on public data (including the tables) and the previous contents of the work area and of the output. In `Watch.cF*`, a call must touch no secret until `usable`, or `usable_by` in the calls that read CHOICE, first accepts the curve (`opening` in `Check/AnyWatch`).

A public key determines its private key, and a signature on a public digest nearly fixes key and nonce, so two calls of the real interpreter with equal results tell little here. As the statements hold for every interpreter that meets `Taint.Machine`, a call shows and leaves what a call on any other secret would under an interpreter made to return the same status and public output, if that call terminates (`Taint.erased`, `erased_left`); that it does is not proved.

`Clang.F.closed`, `Watch.closed_F`, `closedC*` and `closedRust*` avoid this step for the main calls under the default method and layout: under the watcher, they take the public key and the signature as secret and compare calls with the same status (`Taint.by_status`), for one `cpu` of each assembly backend and each listed case with routines, and digests of 0, 64 and 128 bytes. In Rust they cover public_key and sign and leave out the local objects, which hold a copy of the result.

These facts are not proved but established by reading:

- that the interpreter meets the premises `frame` and `same` of `Taint.declassified`, `erased`, `erased_left` and `by_status` (it writes only to its memory and its output, and what it writes depends only on the objects of its arguments);
- that the status of a program without CHECK (the instruction that checks a range such as 0 < d < n) does not vary with the data, and that the two programs that test a point (ON_CURVE, and POINT_CHECK ahead of a routine) do not read T2, the slot of the seed;
- that a status is 0 or 1;
- that in prepare_peer the numbers inverted as public hold nothing of the random scale. `Scale.*` prove this for the programs on the definition of the interpreter (15 dumps and, under other layouts, the 30 of ifma, neon and portable); they take the runs back to back, and the steps to the compiled code between the runs and to the assembly are read;
- where the drivers place a stored seed.

In portable Rust the watcher takes the place of words::run, so `Watch.port*` say nothing of its arithmetic, its use of DIT or its clearing; the statements do not see the local objects of words::run, and they do not count calls of words::steps that bypass it as runs.

Since the statements compare terminating calls, sample calls are shown to terminate under the drivers, with a trivial interpreter of `Check/Taint` replacing the assembly. The sample calls are one successful call and one call for each kind of rejection (by the run on secrets, for its point off the curve or with x or y not below p, or for its peer). For `Watch.*` in `Steady/` and for `closed`, this is stated separately under each of their drivers (`*_goes` in `Going/`, with routines also in `Routed/`), for one `cpu` and, in `Steady/`, for the least and the greatest digest length of a case. For `Watch.cF*` it is also stated for one `cpu` of each class, at one position and without prepare_peer (`goes*`).

A driver rules out what it disallows in one of two ways. In general, it exposes a secret word on a disallowed action. The call instead gets stuck if the interpreter's memory is off its cache line, or if prepare_peer leaves a stamp other than 0 or the curve's stamp (in C) or returns a peer whose words, start, backend or method are not the expected ones (in Rust).

The registers and stack that a clearing run zeroes are represented by one word, and the other runs OR the words of T2 into it. So, at the level of the statement, a word of all ones in T2 would hide the other contributions, and the checker rejects that case. A driver's bookkeeping occupies words of the model's flat memory (`W` in `Check/Llvm`) that belong to no object.

## How it is proved

Symbolic execution turns a call of the interpreter, or of a C function, into a straight-line function on words, and the calls in that function are instruction handlers. Each handler carries a proof that it computes its operation in every lane, be it multiplications, additions and table lookups on residues, or arithmetic on numbers (`Meaning`, `Ideal`). BASE and TIMES are handlers like the others: the routine's theorem is moved to its place in the text (`Isa.Reloc`) and applied as one call. A checker translates the function into polynomials and terms and compares the result with an expected tree, which lists, for each branch, the values that the call should return (`Check/Net`; soundness: `Net`, `Flow`, `Refuse`). The specification follows from the expected trees (`End`, `Verify`, `Comb`, `ApiReal`, on top of `../SmallBase/Math`).

The comparison for source text walks through the statements that the executor emits on a path, in small batches, and goes over the part that paths have in common once (`Check/Way`, `Check/Chain`; soundness: `Way`, `Chain`, `Paths`). The expected trees are computed once for each curve, function and digest length in each group of backends that share them.

`Check/Llvm` parses Rust, and C that clang has lowered, from LLVM IR into the language used for the C. A small-step machine that tracks which bytes are secret (`Step`) checks statements regarding timing and residual data in the IR.

Where a theorem holds for all values of the feature word `cpu` or all digest lengths, the driver takes these as inputs, and a case fixes only the bits of `cpu` that choose the backend or on which the function branches (`Check/Any`, `Check/AnyIR`). A stand-in takes the place of each call of the assembly; for listed cases of the C, `Across` replaces it by a run of the processor model.

The searches for certificates, lists of steps that a checker replays to establish a claim, and for the intermediate values at which a long evaluation is split, run as compiled code and are not trusted.

## Statements to read

[`statements.txt`](statements.txt) gathers the statements, along with our own definitions that they rely on ([exceptions](../../README.md#where-to-start)). The tables list the files to read.

Specification and representations:

| File | What it states |
| --- | --- |
| `Main`, with definitions in `End`, `Verify` and `Comb` | `Promise`: what each stored program produces in a run, with or without routines; `Spread`, `Written`: the tables that the comb writers produce at scale 1, those for a prepared peer at the scale passed to its writer, and those for a point used once at some nonzero scale |
| `Api`, with definitions in `ApiReal` and `Tables` | `Answer`: the status and the output of six functions in fastp.h |
| `Pinned`, `Standards` | for points and signatures of the size of the curve, `Answer` holds of one output, that of `../Protocol/ApiExec` apart from keys out of range and rejected keys and peers, which are refused (`answer_iff`), and agrees with SEC 1 and SP 800-56A for keys and nonces in range (`*_sec1`, all but the two prepared calls) |
| `Check/Tape` | the programs, and the inputs and outputs of each run. Here and in `Main`, no dump falls under the branches for a nonzero constant `windows` |
| `Meaning`, `Ideal`, `Words/{Format,Ifma,Avx2,Halves}`, `X86/{Avx2Base,Mulx521Base}`, `most` and `span` in `Check/IfmaBounds`, `Check/Ifma{Spans,Classes}` | how words represent residues, numbers and tables; the outcome of each instruction; for BASE and TIMES, any function (`Routines`), which `Wholes` speaks of |
| `Enough`, `ExtraLots` | the bounds on recursions in these definitions suffice |
| `Formats` | in every format (a backend's representation of residues in words), the words of a result hold at most one residue (`single`, for the classes of bounds below 200; `dumps_formats` places in them the results of running the six functions on the 15 dumps without routines) |
| `../SmallBase/Words/Spec`, `Trace/{Meaning,Sound}`, `Check/{Model,Rows}`, `Math/{Level,Table,Comb,Rows,Plan}` | base definitions: calls of C functions on words, the trees of results, and the layouts and tables of combs |

Calls of the assembly:

| File | What it states |
| --- | --- |
| `Over`, `Overlap`, `Call`, `Settle`, `Check/{Call,Over,X86Call,Wipe}`, `Call.settles` in `Check/Silent`, `keeps`, `writerRun` and the section on DIT in `Check/A64Whole`, `A64/{Whole,Machine,Entry}`, `publicRuns` in `A64/Settled`, `call` and `aapcs` in `Check/A64`, the first definitions in `Check/ReturnA64`, `A64/{Returned,Cleared,Unmarked,Signed,Inline}`, `A64/Frame/Sound` | a call of the assembly: its memory, its return, constant time and clearing |
| `Routine/{Stated,Glue,Linked,StrictSound}`, `RoutineA64/{Sound,Linked,Returns}`, `A64/{Entered,Probed}`, `Check/{Pace,Routine,RoutineA64}`, `chosen` and `own` in `Check/Over`, `X86/Parts/{Rows,Linked,Joined,Strict,Alone}S`, `RoutineA64/S/{Found,Linked,Main,OnMachine}` | each routine by itself; its contract in the interpreter's text; the sets and their runs |
| `X86/Moves`, `A64/{Above,Spared,Features}` | the statements on every instruction |
| `Check/Reading`, `Reading/Words`, `Check/Stub`, `X86/{StubText,StubCalls,StrictSound}` | that the programs are those in the texts `machine.S`; how the dumps and the other files of numbers are read; the stubs that call the interpreter in the stricter statements, and the program and constants that they write for it |
| `X86/{Main,Settled}`, `A64/Writers`, `Text/{Whole,Time}`, `Seam/Sound` | the shape the theorems take for the assembly of each architecture, for the portable C, and for `table` and `pick` |

C and Rust:

| File | What it states |
| --- | --- |
| `Check/{Text,Shim,Any,Pace}`, `Text/{Across,Any,AnyCases,AnyJoin,AnyLong,AnyRefused}`, `Served/{Obeys,Joined,JoinedAt}`, `Text/{Composed,Framed}`, `Macro` | the drivers of the C and, within them, the stand-in (shim) for a run of the assembly; the values of PACE in each run; the overlap and the kept cells that the shim assumes, compared with what is proved about the calls |
| `Wholes` in `End`, `Whole/{Cases,Paces,X86,A64,End,Joined}`, `Whole/Detected/Over`, the drivers in `Whole/F`, `Whole/Detected/F` and `Across/Routed/F`, `Served/{Chosen,Entries}`, `pacesAt` in `Check/Routine`, `Choice/Sound`, `Listed/Cases`, `Cpu/Lists` | what the programs ask of the routines; the classes of `cpu`; the joins of the C to the assembly with its routines |
| `Across/{Foreign,Fitting,Chosen,Places,Like,Names,QuietMachine,PiecesMain,Main,QuietMain}`, `Handed.Fits` in `Across/Acts`, `asked`, `Paces` and `paired` in `Across/Stand`, `reach` in `Across/Strict`, `room86` and `room64` in `Across/Routed`, `Twofold` in `Across/Both`, `roomBoth` in `Across/Opened`, `opened` and `unwiped` in `Across/StandsTwo`, `plain` in `Across/Stand`; for the steps `Across/{Left,Acts,Stand,Stands,QuietStand,Pieces,PiecesStand}` | a call of the assembly from C or clang's IR as a run of the model (`ForeignOn`, for the calls in `Asked` or `Built`), at addresses that do not depend on secrets (`Blind`), and what follows without a shim |
| `Check/Llvm`, `Check/Flat`, `Rust/driver.rs`, `Check/Clang`, `Check/AnyIR`, `Clang/Any`, `Check/Port`, `Rust/{AnyNew,TunedF}`, the scripts `lower.py` | the IR parser, and drivers for the Rust implementation, for clang's C and for the portable Rust |
| `Prep/{Sound,Builds,Unchosen}`, `Init/{Sound,Heads,Alike,Tuned,Chain,Handed,HandedBy,HandedSaved,Saved,SavedBy}`, `Clang/Inside`, `Text/Choice`, `Cpu/{Main,Sets,Bounded,Bypass,Aimed}`, `A64/Features` | `Prepared` and `Made`, how they compose, the choice of backend and of routines, and what feature detection guarantees |
| `Text/{Forget,AnyForget}`, `Port/Clears`, `Check/Made`, `Port/Made` | the memory contents that calls leave behind |
| `Rust/Taint`, `Check/Taint` (its stand-in interpreters, `Goes` and `ways`), `Check/{Steady,Carry,Watch,AnyWatch}`, `Rust/{Build,Watch,AnyWatch,Closed,Forced}`, `Port/{Steady,Watch}`, `Routed/{Cases,Bar}`, `Going/{Goes,Text,Closed}`, `shown` and `Free` in `Scale/Free`, `Unread/{Source,Lowered}`, the definitions in `Elf/*N`, `Elf/Finishes`, `Listed/Cases` | the observable behaviour of calls, and what they pass to the interpreter (the latter recorded by the watcher); that these programs have calls that end |
| `HasWindows` and `Windowed` in `Chained`, `Consts.Chained` in `End`, `under` in `Check/Tape`, `Check/Laid`, `Methods/{Makes,Lowered,Under,A64Runs}`, `JoinedOn` in `Layouts/Joined`, the definitions in `Layouts/TextF`, `TableN` and `ClangFym`, those in the generated modules of `Methods/F*`, `Layouts/Stamps`, `../SmallBase/Check/{Chains,ChainSteps}`, `Math/{Chains,WindowDigits,WindowSum,WindowTables,Layouts}` | other methods and layouts: their tables and dumps, the drivers of fastp_init_with, and the two runs that a method changes |
| `Check/Returns`, `Rust/Returns`, `Port/Returns` | that a call returns the result of the single run it makes on secrets |

Further calls:

| File | What it states |
| --- | --- |
| `Answer` and `Strings` in `Extra/Api`, `Extra/{Decompress,Verifying,Claim,Given,Group,Rare}`, `Multiples` in `Extra/Bases`, `weightAt` in `Extra/Batch`, `Verdict` in `Extra/Loops`, `Extra/{Pinned,Standards}` | the specifications, their tie to the standards, and the bound for false claims |
| the cases from 20 on of `Says` in `Main`, `Extra/{Lift,BatchRuns,Quiet,Over,Arm}`, the lists in `Check/ExtraUnits` | what a run of each program gives, and the shape of the theorems about the assembly |
| `Extra/{Text,Calls,Kept,Multiples,AnyCount,Settled,Beyond,Portable,PlainCalls,PlainClaims,SettledPlain,PlainGroup,Spare,Extend}`, `Check/Extra{Text,Choice,Routed,Multiples,Claims,Group,Decompress,Spare,PlainClaims}`, `longest` and `place` in `Check/ExtraApi`, `Case` in `Check/BatchGroup` | the calls, their drivers and premises |
| `Extra/{Joined,Unchosen,Unrouted}`, `Across/Further` | the joins to the assembly |
| `Extra/{Turn,Turning,Every,Counts,Crossed,Loops,Stage,ClaimStage}` | decompress and check_claims on the caller's storage, for any count |
| `Extra/{Watch,Crate,CrateWatch}` | the watcher for these calls, and the drivers for the Rust implementation |
| `Extra/{Witness,HalvesWitness,BatchWitness,Scenes}`, `short_met` in `Extra/Claim` | the premises on the inputs of the runs and of the calls other than check_claims, on numbers, points and strings, and those on the storage of decompress (in 17 of its cases: `objects_met`), can be met; the joins meet `Obeying` (none is stated over mulx521). The premises of check_claims in C (`Ready`, `Stage`, `Claims`) have no witness |

Premises that can be met, one specification at a time (first row) or together:

| File | What it states |
| --- | --- |
| `Witness`, `Served/Witness`, `Dump/Images` | the premises of each program's and each function's specification can be met, on numbers and points; functions exist that stand in for the assembly; the two combs of G that fastp_init builds, in each format |
| `A64/Met`, `X86/{Met,Ran,StubWitness}` | text, layout and state of a call of the assembly (on x86-64, of the calls on secrets), also with the output on an input (on x86-64, a general lemma that is not applied to any dump) and from a stub; without routines |
| `Routine/Stated`, `Routine/Met`, `X86/Parts/{Met,Returns,AloneReturns}S`, `RoutineA64/S/Met`, `RoutineA64/Returns/RMet`, `own_met` in `RoutineA64/S/OnMachine` | text, layout and state for each routine and for the runs of each set (the output on an input for AArch64 only), with the status and the output bytes that they return (`wrote`) and, on secrets, a run from a stub that returns (`returns*`, `alone_returns*`) and inputs that meet the premises of the promise (`held`); `RMet` has witnesses for the contract of `returns` and four of the seven of `above` |
| `X86/Wrote` | in one layout, with all regions apart, the x86-64 calls on secrets return with a status and an output that keep the promise (`wrote`); without routines |
| `Dump/Joint` | in each format, words on which the promises for public key, signing and prepared ECDH (peer G) fix the output; without routines |
| `Init/{Ready,Met,MetPeer,AnyMet,MetTuned}` | the premises of the six functions over mulx384, ifma384 and neon521, of all of them except ecdh_prepared in the portable C, and of fastp_init over mulx384; those of `AnswersAny` over mulx384 and neon521, given the theorems on init and prepare (applied by reading); with routines both kinds, without that premise, for one `cpu` on each of the two |
| `Across/MetBoth`, `on_met` and `aliased_*` in `Across/Fitting` | `ForeignOn` with all objects apart (at one place for all calls, which meets `Blind`; with routines `blind*` in `Across/Routed`), from any entry states that keep the rules on layout and hold the words of the calls, and with the output on an input |

No such theorem is stated for the runs under methods on AArch64, the runs under layouts, or the joint premises of a function of the C under a method or layout.

Statements that faulty code does not meet, proved in Lean's kernel:

| File | What it states |
| --- | --- |
| `X86/Cleared` | `SecretOver`, with no margin of stack to zero, holds of a small x86-64 function and is false of 22 variants with one fault apiece |
| `X86/Forks`, `A64/Forks` | neither text `machine.S` has a conditional branch to the next instruction, a fault that a trace would not show (`machine_forks`) |
| `probed_fails`, `anchored_fails` in `A64/Probed` | the checks on the text refuse a missing probe and a moved x29 |
| `Routine/Refuted`, `../Cores/Common/Witness` | the specifications of the routines are false for a function that writes zeros |
| `Rust/Leaks` | `Taint.Alike` is false of six programs that leak |
| `Text/Ends`, `Going/{Goes,Empty}` | `Text.Steady` is false of the empty program, `Going` of a program that is empty or stuck |
| `refusing_fails` in `Init/Met`, `other_fails` in `Init/AnyMet`, `tuned_refusing_fails` in `Init/MetTuned` | `AnswersOver` and `AnswersAny` are false for a public_key over mulx384 that refuses all keys (in the first and the last theorem, a text without the shim; in the second, given the theorem on fastp_init; in the last, with routines) |

## Checking

The build proves the [headline theorems](../../README.md#where-to-start), whose docstrings open with `STATUS:`; [SOUNDNESS.md](../../../SOUNDNESS.md#running-the-checks) gives its cost. [expected.txt](expected.txt) counts them, the lines of our definitions that their statements use (programs and the listed lemmas apart), and the lines of those that compute the values which statements name.

From `proofs/`:

    bash tools-aeneas/library.sh
    lake exe cache get
    bash NistP/Small/check.sh

The first two lines fetch Aeneas's library and Mathlib. `check.sh` runs five stages, working in a fresh copy. `check.sh STAGE` runs a single stage in place; run this way, `read` overwrites the files without comparing them, and `replay` needs the list of theorems that `report` writes. The opening lines of `check.sh` list the tools that `read` needs, and [REQUIREMENTS.md](../../../REQUIREMENTS.md) lists those for `replay`; the other stages need gcc and clang 18, and `refused` needs an x86-64 host and Go. The `read` stage also requires a core with AVX-512 IFMA.

| stage | what has to hold |
| --- | --- |
| `read` | the texts, dumps, IR and generated modules are written again from the code and are identical to those in this directory and in `../Routines`; `Fastp/{Types,Funs,Steps}` are not translated again (`tools-aeneas/translate.sh ../code/small --check` does that) |
| `lean` | the code, texts, dumps and IR have the digests in `lowered.txt`, and the crate and its translation have those in `tools-aeneas/translated.txt`, a record that does not show that the translation was run; `lint.py`, `addresses.py` and `audit.py` pass; [intree.py](../../tools-kernel/README.md) finds `native_decide`, in the modules of `NistP` under the theorems on routines, only in the macro that `../Kernel/Cert` overrides (the axioms in stage `report` show that it is never used); every module that is neither a control nor in `Rust/test` builds from scratch, with those of `../Routines` |
| `report` | [basis.py](../../scripts/basis.py) accepts the basis of the theorems; the statements, with the definitions of ours that they use, the programs that `basis.txt` lists apart, are those in `statements.txt` and its continuations (`statements-2.txt` and so on); recomputing the parsed programs gives those in the statements. `expected.txt` is the output |
| `replay` | leanchecker, lean4lean and nanoda accept each module of `NistP` and of notes 000014 and 000015 that the stage `lean` builds (not `Fastp` or the libraries: `tools-aeneas/replay.sh`), and con-leche accepts the theorems and everything under them, as in [the check](../GoSmall/README.md#the-check) of the proofs of our [Go implementation](../../../go/README.md) |
| `refused` | injected faults are rejected and the other controls pass |

[REPLAY.txt](../../REPLAY.txt) records which modules each of [these kernels](../../tools-machine/second/README.md#the-c-rust-and-go-implementations) has accepted. No claim on this page relies on them. If a kernel gives no verdict, `check.sh` run without an argument stops at `replay`, and `refused` must be run as a single stage. The stored records come from stages run singly, with the build [divided among machines](../../README.md#build), not from one unbroken run of `check.sh`. The report can also be divided (`check.sh part`), and it refuses any part whose modules or `lowered.txt` differ from those in the tree.

Here, in `../SmallBase` and `../Routines`, and in what these import from `../Cores`, `../Models`, `../Cert` and `../Entries`, `audit.py` finds no compiled evaluation outside the controls and no keyword that could subvert a proof (`implemented_by`, `unsafe` and the like; the exceptions are the searches, tactics, commands and one control that it lists, and two checkers in `../Models/Link/ReplaySound`, for which compiled code runs other functions). It also counts how often the `all_*` commands mentioned above are used.

`basis.py` requires that the theorems marked STATUS use no axiom but `propext`, `Classical.choice` and `Quot.sound`. Outside the steps of proofs that `basis.txt` lists as lemmas, no statement reaches an opaque, `partial`, unsafe or replaced definition under `NistP`, `Isa` (note 000015) or `Standards` (note 000014), and `basis.txt` or `scripts/basis.txt` explains every opaque constant elsewhere and every recursion on a number in our definitions (there and in `Fastp/FunsExternal`) that a statement or proof reaches, those by `partial_fixpoint` apart. Each statement is traced down to its written-out values. In the code that computes these values, `basis.py` refuses unsafe and replaced definitions and lists `partial` ones.

A bound on steps ([fuel](../../../SOUNDNESS.md#t8-step-bounds-fuel)) occurs under a statement only together with a theorem that removes it (`Enough`, `ExtraLots` and the `shown` lines of both `basis.txt` files), or as the 400 turns of the lattice reduction in the code itself. Such bounds occur in checkers, which are proved sound for every bound, in searches, in the parser of C, which fails when its bound is used up (a few loops stop instead, and one check skips types nested more than 16 deep), and in the parser of IR, which then yields a form on which a call gets stuck. `basis.py` does not list the bounds of the IR parser, and it does not list all of the bounds of the search in `Check/Plot`.

No theorem depends on the controls of `refused`. Most of them run as compiled code and count a fault as rejected also when the fault stops a search on which a checker relies. They are:

- the modules that `Controls.lean` imports (most of the modules on the Rust implementation are written by `Rust/faults.py` and `Port/faults.py` in `read`, which also runs `Rust/refused.py`);
- the scripts `*faults*` and `*seeded*` in `Seam`, `X86`, `A64`, `Methods`, `Routine`, `RoutineA64` and `../Routines`, and `X86/ifma.py faults` (none of them changes the code that fastp_run_open384 uses to pick its routine);
- `joins_seeded.py` (a change of a name or number on one side of a join, or of a clause of `ForeignOn` or `Asked`, must stop a proof; some changed statements stay true);
- `families_seeded.py`: each `all_*` command named above is tried on one or two of its families and must refuse a family with a missing member or with members that say nothing;
- the controls of `basis.py`, `lint.py`, `addresses.py` and the C parser.
