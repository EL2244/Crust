# Soundness

The Rust crate `fastfrodo` ([terms](writeup/names.md)) consists of 40 assembly routines and the Rust code around them.

- **Assembly.** Proofs in [Lean 4](https://doi.org/10.1007/978-3-030-79876-5_37) (de Moura and Ullrich) show, under stated conditions, that each routine computes its specified result, stays within its memory, and has addresses and jumps that do not depend on the data. They start from the machine code and hold in the processor model of [note 000015](../000015-processor-model/README.md).
- **Rust source.** It is proved twice to compute FrodoKEM according to [draft-longa-cfrg-frodokem-03](https://datatracker.ietf.org/doc/draft-longa-cfrg-frodokem/) (the draft), assuming a contract per routine: in Lean, on its translation by [Aeneas](https://github.com/AeneasVerif/aeneas) (Ho and Protzenko), and in [Verus](https://github.com/verus-lang/verus) (Lattuada et al.). A script prints the specification and the contracts in Lean, and there the machine code is proved to satisfy the contracts.
- **Wrappers.** The functions that pass Rust slices to the routines are model-checked, for lengths up to a bound.
- **Compiled Rust.** Tests look for secret-dependent branches and addresses and for secrets that remain after a call.

The proofs depend chiefly on three things. The *specification* transcribes the draft, AES and SHA-3 in 777<!--spec--> lines of Verus, and the code proved against it reproduces the known answers of the reference implementation. The *processor model* is common to the notes of this repository. Note 000015 proves, under conditions on the system, that two public models in the language Sail follow its runs. Among the *checkers*, Lean's kernel checks the theorems about machine code and those about the Rust code. The latter also rely on the translator and the compiler.

Constant time depends in addition on instruction timing, which vendors guarantee only in part. The claims say nothing about the security of FrodoKEM.

## Claims

### Terms

| Word | Meaning |
|---|---|
| proved in Lean | a named theorem that Lean's kernel accepts from the three standard axioms (C1 to C10) |
| proved in Verus | Verus accepts it, relying on the solver Z3, whose reasoning no kernel rechecks (C6 to C10, a second time) |
| checked | a trusted tool accepts the property for all inputs within its bounds |
| tested | run on some inputs |
| assumed | a hypothesis about mathematics or the world |
| trusted | a tool, model or piece of code whose fault would invalidate a claim |

Claims are numbered C1 to C13. A1 is the one [assumption](#assumptions), and T1 to T10 number the [trusted items](#trusted-base). The text below paraphrases the Lean and Verus statements, which define what is proved.

### Contracts

Contracts link the proofs of the Rust code to those of the machine code. A contract says what a caller has to provide and what the routine then computes. The sampler, for example, turns every 16-bit word of a buffer into a noise value. Its Verus contract, minus one solver hint, is

```rust
requires 0 < old(x)@.len() <= 0x1_0000,
         old(x)@.len() % 128 == 0,
         forall|i: int| 0 <= i < 12 ==> word(table@, i) <= 32767,
ensures  final(x)@.len() == old(x)@.len(),
         samples(table@, old(x)@, final(x)@),
```

All processor-specific variants of a routine share one contract, which gives 15 contracts: 13 in [frodo/kernel.rs](code/src/frodo/kernel.rs) and two for the Keccak permutation in [sha3/mod.rs](code/src/sha3/mod.rs). The script [verus_to_lean.py](lean/tools/verus_to_lean.py) extracts them from Verus's typed log of the crate and prints them, with the definitions they depend on, as [Gen/Verus.lean](lean/Gen/Verus.lean). It derives the memory regions from the Rust types, treating shared references as read and mutable references as written.

For each routine, Lean proves the statement `meets` of [Spec/Contracts.lean](lean/Spec/Contracts.lean). Its hypotheses are that the routine's bytes are in memory, that `requires` holds, that the constant tables the routine reads are in place, and that the mutable references and the stack frame are disjoint from one another and from the shared references, the tables, the code and, on x86-64, the return-address slot. It has two conclusions.

1. The call returns with `ensures` true, and memory outside the mutable references and the frame is unchanged.
2. One list of executed instructions and accessed addresses describes the call with these arguments, code address, stack pointer and return address, whatever data the memory holds, including data that violate `requires`. The loads in this list fall within a reference, a table, the frame or, on x86-64, the return-address slot, and the stores within a mutable reference or the frame.

The theorem holds for every choice of the values that Verus leaves unspecified, such as an entry at an out-of-range index or a quotient by zero.

### Assembly routines

Each routine has four theorems.

- `_CORRECT`: provided the constant tables are correct, a call returns without leaving its code, preserves the callee-saved registers, leaves memory outside its outputs, scratch space and stack frame as it found it, and ends with the result specified in [lean/Spec/](lean/Spec/).
- `_SAFE`: for any data in memory, a call returns, its loads stay in bounds, it stores to those three kinds of region alone, and the sequence of the instructions it executes and the addresses it accesses is determined by its pointers and counts, the code address, the stack pointer and the return address.
- `_CONTRACT`: a call meets the contract that Verus assumes and stays within the regions of its references, as described [above](#contracts).
- `_STACK`: from a call's first load or store to its last one before the return, both included, the stack pointer sits at the low end of the frame, and at the final `RET` it is back at its value on entry. Consequently no part of the frame lies below the stack pointer while in use, where a signal handler could overwrite it.

| # | Routines | Claim | Theorems |
|---|---|---|---|
| C1 | the 21 x86-64 FrodoKEM routines, `X86.FRODO_*` | results | `_CORRECT`, the first conclusion of `_CONTRACT` |
| C2 | the same | addresses, jumps and the stack | `_SAFE`, `_STACK`, the second conclusion of `_CONTRACT` |
| C3, C4 | the 14 aarch64 FrodoKEM routines, `Arm.FRODO_*` | as C1 and C2 | the same |
| C5 | the five Keccak permutations, `X86.SHA3_*` (three) and `Arm.SHA3_*` (two) | C1 and C2; each state is replaced by its image under Keccak-f[1600] | all four |

**Conditions.** `_CORRECT` and `_SAFE` assume that the counts passed are in range, and that the regions a routine writes overlap neither one another, nor the regions it only reads, nor the code, nor, on x86-64, the return address. `_STACK` holds for every run up to the final `RET` that does not store into the code, which `_SAFE` and the second conclusion of `_CONTRACT` ensure ([VerusSafe.lean](lean/Witness/VerusSafe.lean)). The aarch64 theorems need the code to be placed at a multiple of 4 and, except for `_STACK`, the stack pointer to be a multiple of 16.

**Inputs.** `_CORRECT` of the samplers bounds the table's entries as in the contract above. The AES products on both architectures take the round keys as inputs, and the key schedule is left to the Rust code. C3 has two more conditions, which come from the design in [chapter 3](writeup/3-aarch64.md).

- The matrix products read the secret matrix S from a table, and those that expand A by AES in the same loop (the fused products) also read the precomputed terms of the first two AES rounds from it. The table has to hold the output of the routine `prep` for the same variant and, in the fused case, the same product and round keys.
- `prep` and the variants that multiply bytes (`dot`) require every entry of S to have absolute value at most 12. The contracts require this of the variants that multiply 16-bit words (`mla`) too.

**State on return.** The `_CORRECT` theorems of the 14 AVX-512 routines also state that vector registers 16 to 31 are zero on return. No theorem covers what remains in the other caller-saved registers, the frame or the scratch space. That is the subject of C13.

**Operands visible to timing.** Beyond addresses and jumps, the model has an observer of timing with fifteen [rules](lean/README.md#form-of-the-theorems), each naming operands that it is shown, such as a divisor. `_SAFE` and `_CONTRACT` fix what the observer sees under eleven of them, of which only the rule on branches applies to an instruction of the routines. The other four rules, which the claims leave out, concern the words read by [plain](writeup/5-constant-time.md#reloads-on-ice-lake) x86-64 loads, the operands of x86-64 vector multiplications and of `SDOT`, and the upper halves of scalar factors. The section on [A1](#instruction-timing-a1) and chapter 5 treat the first three. The last concerns one multiplication of a count by a constant in each x86-64 product with AES. No rule applies to the counts of vector shifts or the selectors of permutations. The routines obtain these [from constants](lean/README.md#form-of-the-theorems), and A1 covers the instructions.

**Basis.** Two further theorems, `Verus.CIPHER` and `Verus.KECCAK_P`, state that ten-round AES and the Keccak permutation of [note 000014](../000014-standards/README.md) coincide with those of the Verus transcription. The 162 theorems are stated in [Challenge.lean](lean/Challenge.lean) and proved in [Solution.lean](lean/Solution.lean) with no axioms beyond Lean's three standard ones, which rules out `sorry` and compiled evaluation. They hold with respect to the processor model (T1). The repository's [shared checks](../../tools/lean/README.md) confirm the axioms. They fix each statement and the definitions under it, those of notes 000014 and 000015 included, by a hash in [claims.lock](lean/claims.lock), and fail on an opaque or partial definition, or a recursion on a number, that [basis.txt](lean/basis.txt) does not list.

### Rust code

C6 to C10 are proved in Lean ([lean-rust/](lean-rust/README.md), statements in [Challenge.lean](lean-rust/Rust/Challenge.lean)) and in Verus.

KeyGen, Encaps and Decaps denote the draft's algorithms in their Verus transcription, which a script prints in Lean as [Gen/Kem.lean](lean-rust/Rust/Gen/Kem.lean). Private keys come in two forms. The draft's encoding contains the rejection secret s, the public key, the secret matrix stored as Sᵀ, and pkh, the hash of the public key. The *seed form* consists of KeyGen's seeds and pkh. A *draw* is one read of 112 bytes from the random source. It is *accepted* when the read succeeds and each of its seven aligned 16-byte parts is nonzero. The Verus contracts count draws in a proof-only log, defined in [draws.rs](code/src/frodo/draws.rs). In Lean, the functions that reach the source carry the number of reads as a state.

| # | Claim | Methods |
|---|---|---|
| C6a | Generation makes exactly one draw and succeeds exactly if it is accepted. The key is then KeyGen of the seeds with which the draw begins. | `generate` |
| C6b | A private key read in the draft's encoding holds the bytes given. The load fails exactly if the length is wrong, an entry of Sᵀ is further from zero than KeyGen samples (12, 10 and 6 at n = 640, 976 and 1344), or pkh is not the hash of the public key in it. | `from_bytes` |
| C6c | A key computed from the seed form is KeyGen of those seeds. The load fails exactly if the length is wrong or pkh is not the hash of their public key. | `from_seed` |
| C6d | Each form that a private key gives out loads again, and its encapsulation key is the public part of its encoding. A public key loads exactly if its length is right. | `expose_bytes`, `expose_seed`, `encapsulation_key`; `EncapsulationKey::from_bytes` |
| C7 | Encapsulation makes exactly one draw and succeeds exactly if it is accepted. It then returns Encaps of the key on the message and salt with which the draw begins. | `encapsulate`, `encapsulate_with` |
| C8 | Decapsulation returns Decaps, under the key's encoding, of every ciphertext of the right length. It fails exactly if the length is wrong. | `decapsulate`, `decapsulate_with` |

The methods are in [mod.rs](code/src/frodo/mod.rs). The `_with` methods pass the shared secret to a closure and return the closure's result. eFrodoKEM, the six ephemeral sets, has the same contracts without the seed form, in [ephemeral.rs](code/src/frodo/ephemeral.rs), where `encapsulation_key_bytes` returns the public part.

C6 to C8 concern the source code. They hold for x86-64 and aarch64, each with debug assertions off and on: the translations of these four builds into Lean are the same, and Verus runs on all four. Both proofs also establish termination and the absence of panics for the proved code. In Lean, a key is any value that the crate's methods returned, and the contracts are assumed only of the variants chosen for the processor. Two further theorems, the *join*, apply the `_CONTRACT` theorems to derive these contracts from the premise that each call is a run of the routine's bytes. The claims rest on T2 to T8, on T10 for the Lean proofs and, through the contracts, on C1, C3 and C5.

Two lemmas in [math/correct.rs](code/src/frodo/math/correct.rs) concern the transcribed algorithms themselves. The script prints their statements, which Lean proves a second time. They depend on nothing beyond the transcription (T2) and its printing (T3).

| # | Claim | Lemma |
|---|---|---|
| C9 | Under the key pair of a seed, Decaps returns the encapsulated secret whenever every entry of S′E + E″ − E′S is at least −q/2^(b+1) and below q/2^(b+1), where b is the number of message bits in an entry. | `lemma_correct_for_seed` |
| C10 | Under a private key whose pkh is the hash of its public key, Decaps of a ciphertext of the right length returns either the secret of an encapsulation that gives this ciphertext or, by implicit rejection, the hash of the ciphertext and s. | `lemma_accepts_only_encapsulations` |

C9 has a converse. When an entry, reduced modulo q to the range from −q/2 to q/2 − 1, falls outside the bound, Decaps rejects unless a different message produces the same ciphertext (`lemma_fails_outside_margin`). On its own, C10 would be satisfied by a Decaps that always rejects, a possibility C9 rules out wherever its hypothesis holds.

### Wrappers and binaries

The Rust code that converts slices into the pointers and counts a routine receives is called a *wrapper*. Wrappers are `unsafe` and lie outside both proofs of the Rust code. The claims about wrappers and compiled code are checked or tested, and none is proved.

| # | Claim | Status | Depends on |
|---|---|---|---|
| C11 | For each of the 40 routines, the function whose contract Verus assumes calls the routine with the arguments and tables of its `_CONTRACT` theorem, with lengths and counts in the theorems' ranges, on a processor that has its instructions. The FrodoKEM wrappers refuse exactly the calls with a wrong length or count or a missing feature, and the variants chosen for a processor are not refused. | checked with 20 harnesses of the model checker [Kani](https://doi.org/10.1145/3832783.3834499) (Delmas et al.), for slices of up to 2²⁰ elements | T5, T6 |
| C12 | No branch, address, shift count or division in the compiled Rust depends on a secret, except for the three values that [chapter 5](writeup/5-constant-time.md#declassified-values) declassifies. | tested | T9 |
| C13 | An operation leaves no secret in the vector and caller-saved registers, in dead stack or in freed heap blocks. | tested | the tests' probes, T9 |

The longest slice that any contract admits has 172,032 elements, well under the bound of C11; [kani.sh](tools/kani.sh) lists all bounds at its top. The sampler's wrapper, like the sampler's theorems, accepts slices longer than its contract admits. The harnesses take the processor to have the features that [the build requires](README.md#using-the-code), and range over the others. They also check that a wrapper clears the routine's frame where it can hold secrets. Whole operations also run under [Miri](fuzz/README.md#stages), which tests the wrappers' pointers against Rust's rules for references.

## Chain

The table lists each step from the standards to the processor with its justification.

| From | To | Link |
|---|---|---|
| the draft, FIPS 197 and FIPS 202 | their transcription in Verus | trusted (T2), tested on known answers |
| AES and SHAKE in the transcription | their definitions in note 000014 | proved equal in Lean, as printed (T3) |
| the transcription | the Rust source | proved in Lean on the translation, and in Verus (C6 to C8), given the contracts |
| the Rust source | its translation into Lean | written by Charon and Aeneas (T10), run on known answers |
| the Rust source | its compiled code | trusted (T6) |
| the transcription and the contracts in Verus | their text in Lean | printed by a script (T3) |
| the contracts in Lean | the bytes of each routine | proved in Lean (C1 to C5) |
| runs of the routines | the contracts that the translation assumes | proved in Lean |
| a call in Rust | the call in the theorem | checked (C11), otherwise trusted (T4, T5) |
| the bytes of each routine | the assembly and the linked library | compared by a script and a test |
| the processor model | Sail's models | proved in note 000015, under its assumptions on the system |
| Sail's models | processors | trusted (T1), tested |
| addresses and jumps | time | assumed (A1) |

## Assumptions

The claims assume no hard problem.

| | assumption |
|---|---|
| A1 | in the processor modes that the crate sets, and apart from the effects listed below, the time of each instruction that the code applies to secrets does not depend on its operands |

### Instruction timing (A1)

The Lean theorems fix each routine's addresses and jumps. Constant time follows if no instruction's timing depends on its operands. [Chapter 5](writeup/5-constant-time.md#instruction-timing) compares the instructions used with the vendors' lists, from which some of them are missing, and reports our measurements. The crate sets the DIT mode on those Arm cores [reported to have it](writeup/5-constant-time.md#vendor-guarantees). Neoverse N1 lacks the mode.

The theorems omit five effects on the processors we measure, plus one that is not tested here.

- On Ice Lake a vector multiplication runs in operand-dependent time unless the control register MXCSR holds the [value Intel specifies](writeup/5-constant-time.md#multiplications-and-mxcsr). The crate keeps that setting around multiplications. The allocator, the C library and the operating system are trusted not to alter it in the meantime.
- On Zen 3 and Zen 4 a load can transiently return a different word. The x86-64 routines follow a [rule on loaded words](writeup/5-constant-time.md#loads-on-zen-3-and-zen-4), which the lint in [tools/reload](tools/reload/README.md#the-lint) checks on their machine code. The compiled Rust follows it only in its long loops. That the rule suffices rests on measurement, with no guarantee from a vendor.
- On Ice Lake the [time of a reload](writeup/5-constant-time.md#reloads-on-ice-lake) can depend on whether the stored words repeat. The code does not avoid such loads. The effect does not show in a decapsulation, at limits between 8 and 19 cycles.
- [Data-dependent prefetchers](writeup/5-constant-time.md#data-dependent-prefetchers) are not covered. Apple's M2 has one; Granite and Emerald Rapids show signs of one. On these two the application can disable speculative store bypass, preferably for the whole process.
- [Speculative store bypass](writeup/5-constant-time.md#store-bypass) is not covered, and the code is not tested for it. Disabling it is left to the application.
- The C library's [allocator](writeup/5-constant-time.md#the-allocator) can transiently follow words at the ends of a live block. The blocks that hold keys, shared secrets and work buffers keep their ends unused. The evidence that this suffices comes from measurement.

The evidence for A1 is the [timing test](bench/ct/README.md#the-timing-test), on twelve processors. It finds no difference in whole operations. Single routines and short functions show [differences](bench/ct/README.md#differences) of up to 0.2% on Zen 5 and Granite Rapids.

## Trusted base

| | component |
|---|---|
| T1 | the processor model of note 000015, the standards of note 000014, Lean's kernel and the forms of the statements |
| T2 | the transcription of the draft, AES and SHA-3 in Verus |
| T3 | the printing of the transcription and the contracts from Verus in Lean |
| T4 | the Rust code that selects and calls a Keccak permutation |
| T5 | the calls of the routines |
| T6 | rustc, the assembler and the linker; Verus and Z3 for what is proved in Verus |
| T7 | the random source; in Verus, the contract of `draw` |
| T8 | support code: barriers, wipes, processor modes; the allocator, C library and operating system, for keeping MXCSR; the lint on loaded words |
| T9 | the check on branches and addresses, and the taint tools |
| T10 | Charon, Aeneas with our patch, `translate.sh`, Aeneas's Lean library, and the models in `lean-rust/Rust/Spec/` |

The sections below discuss these items in decreasing order of importance.

### Processor model (T1)

The Lean theorems, which are statements about the model of x86-64 and aarch64 in [note 000015](../000015-processor-model/README.md), hold of a processor insofar as the model describes it. That note sets out the model's own trusted base and its tests on processors.

**Sail.** Note 000015 [proves](../000015-processor-model/lean/sail/README.md#what-is-proved) that two public models in the language Sail, sail-x86 and sail-arm with its patches, follow the runs of its model for one choice of the results that an instruction leaves undefined; our theorems hold for every choice. The Sail models execute the same bytes, touch the same addresses and reach the same memory and registers, apart from the flags PF and AF and the bits above 128 of SVE registers. The decoders of note 000015 read every instruction of the 40 routines, and none is among those for which a patch repairs sail-x86.

Hence a reader who trusts Sail's models, their translation into Lean, the patches and the statements that relate the two machines can skip the decoders and the meanings of instructions, 4,260<!--sail--> of the 4,806<!--model--> lines of note 000015 under our claims. The remaining 546<!--beyond--> cover what Sail leaves out: states, events and the step that fetches, the rules of the observer, and the names of instructions. It is also taken on trust that the decoders give each encoding the name that the rules use for it.

No theorem of this note mentions Sail; the theorems on Sail have [conditions](../000015-processor-model/lean/sail/README.md#assumptions) that ours leave unstated. These include user mode on a single core with no interrupts; resident pages not both writable and executable; for x86-64, addresses below 2⁴⁷ with the direction flag clear; and for aarch64, code below 2⁵⁵ and, for a run started by a call through a register, no check of branch targets.

**The working model.** The proofs of the routines compute in a [smaller model](lean/README.md#machine-models) of the instructions that they use. Because a [proof](lean/README.md#the-bridge) transfers their results to the model of note 000015, a fault in the working model cannot make a claim false.

**Kernel and statements.** T1 also covers Lean's kernel and the forms of the statements. In the full check, con-leche and nanoda, two more kernels shipped with [Lean 4.35.0](https://github.com/leanprover/lean4/releases/tag/v4.35.0), [recheck](lean/README.md#layout-and-build) the 162 theorems and the claims on the Rust code from exported files, once a set of planted faults has been refused. They do not rely on Lean's kernel or on code run during the build. They trust the exporter and the programs that split the exports and pair each claim with a theorem of its type. The `_CORRECT` theorems get their meaning from the definitions of AES and Keccak in note 000014 and of the products in `lean/Spec/`. The Rust claims depend on the `_CONTRACT` theorems, which use these definitions only for the Keccak tables.

**Bytes.** Within a theorem, a routine is a list of bytes. [bytes.py](lean/tools/bytes.py) assembles the routine's source and compares the result with that list, and a test checks the linked routines against the hash of the same bytes in [kernels.toml](lean/kernels.toml). On x86-64 the landing pad `endbr64` is among these bytes. On aarch64 the crate puts the pad `bti c` in the word before them ([`carry`](code/src/kernels/mod.rs)) and enters there. The aarch64 claims are about the pad followed by the bytes. The test also checks this word, and that each entry leads to its routine, which Kani does not see.

### Specifications and contracts (T2 to T4)

**T2** is the Verus transcription of the draft, of AES (FIPS 197) and of SHA-3 (FIPS 202). It is tested by three methods.

- Code proved against it reproduces the [known answers](code/tests/vectors/README.md) (300 cases from Botan, generated from those of the FrodoKEM team's reference code, and 600 from liboqs).
- The same code [matches liboqs](fuzz/README.md) on fixed inputs with edited keys, ciphertexts and random bytes, and on fuzzed inputs, at all twelve sets.
- [tools/spec](tools/spec/README.md) translates the transcription itself into Python and runs it: AES on the FIPS 197 examples, SHAKE against `hashlib`, and complete operations on Botan's first case for each set, by default with SHAKE from `hashlib` and AES from a library if one is installed.

AES and Keccak have a further tie to the standards. In the Lean statements, the cipher, the permutation and SHAKE128 are the definitions of [note 000014](../000014-standards/README.md), applied to the bytes and lanes in memory ([Spec/Frodo.lean](lean/Spec/Frodo.lean), [Spec/Keccak.lean](lean/Spec/Keccak.lean)). `Verus.CIPHER` and `Verus.KECCAK_P` equate the cipher and the permutation with those in T2, as printed in Lean (T3). [Three more theorems](lean-rust/Rust/Challenge/Standards.lean) do the same for AES-128 with its key schedule, and for SHAKE128 and SHAKE256 with their sponge and padding. Note 000014 states the sponge as one function, so the steps that a routine takes on a state, absorbing and squeezing whole blocks, are defined here, and a lemma composes them to the sponge. The tables of round constants and rotation counts that routines read are written out, and lemmas tie them to the permutation.

**T3**, the printing in Lean, consists of the script, the definitions in [Spec/Verus.lean](lean/Spec/Verus.lean) that interpret Verus's sequences and machine integers, the statements in `Spec/Contracts.lean`, and Verus's log. The contracts themselves need no trust, since what one proof assumes the other proves. The script rejects any form it does not recognise; `tools/verus.sh` compares its output for both targets with the files in the tree. In [Witness/Verus.lean](lean/Witness/Verus.lean), twelve of Verus's sequence lemmas are proved for the Lean definitions, and the kernel computes known answers with the printed AES, Keccak and sampler. A [compiled test](lean/README.md#tests-of-the-statements) runs the definitions of `lean/Spec/` through key generation and encapsulation for Botan's first case of the six FrodoKEM sets and gets the published values. On all samples and products of these cases, and on parts of A and of SHAKE, the test also runs the printed definitions, and it decides the predicates as `lean/Spec/` states them and as they are printed.

**T4** is the Rust code in `code/src/keccak/` that selects a permutation and hands it the states and tables, to the extent that C11 leaves it uncovered. On aarch64 the contract for a pair of states is met by two calls. [Witness/VerusCalls.lean](lean/Witness/VerusCalls.lean) proves that a call on each state, meeting the one-state `ensures` and leaving the other state unchanged, gives the `ensures` of the pair, and Kani checks that both calls are made.

### Toolchain (T6)

We trust rustc, the assembler and the linker. The Verus proofs also trust Verus, [Z3](https://github.com/Z3Prover/z3) (de Moura and Bjørner), Verus's specifications of the 25 library functions called by the proved code, and the macros with which Verus erases ghost code. [verus_same.py](tools/verus_same.py) checks that Verus and rustc read the same program. On both targets, under the Rust release Verus loads, every function and constant in the optimized assembly of a plain build has the same instructions or bytes in the build from Verus with ghost code erased. Kani runs on an x86-64 host, and analyses the aarch64 source with the conditions on the architecture exchanged.

### Translation (T10)

The Lean proofs of C6 to C8 concern the functions that [Charon](https://github.com/AeneasVerif/charon) and Aeneas write from the crate's source. They trust these two programs; our patch; the scripts that run them, choose what stays outside and mark the functions that read the random source; the meaning that Aeneas's library, in [our port](../../tools/aeneas/), gives to Rust's integers, slices, vectors and loops; and our models of what stays outside. [lean-rust/README.md](lean-rust/README.md#what-is-trusted) lists each item with its evidence. Four properties of the translation matter most.

- Charon reads the source through a nightly release of rustc, with overflow checks on.
- A routine and an address are functions: within one operation, equal arguments give equal results. Each read of the random source has a result of its own, and what stays outside the translation, destructors included, is taken not to read the source.
- Feature detection, the guards that set processor modes and clear state, the read of the random source and, on arguments that meet the contracts, the wrappers are taken to return.
- Destructors are not run.

A fault in T10 leaves the Verus proofs standing. A fault in Verus's checking or in Z3 leaves the Lean proofs standing, which take nothing from Verus but the log that T3 prints.

### Calls, randomness and support code (T5, T7, T8, T9)

**T5** concerns how the routines are called.

- From the `_CONTRACT` statements, [calls.py](lean/tools/calls.py) generates the routine, arguments and frame size that each Kani harness expects. We trust this script, Kani, and the ranges, tables and processor features that the harnesses restate by hand. Tests check the x86-64 tables against the lists in the Lean files, and the features of the x86-64 FrodoKEM routines against the instructions they contain.
- Feature detection is trusted, with tests on emulated lesser processors. A wrapper panics when it rejects a call, as does a wrapper for the other architecture; Verus assumes the contract only for calls that return.
- We take from Rust's references and the calling convention, without proof, that the regions passed are disjoint and not in dead stack, that a slice is laid out in memory as its little-endian bytes and, on aarch64, that the stack is aligned. The crate [refuses to build](code/src/floor.rs) for big-endian targets and for 32-bit pointers.
- Inline assembly in the x86-64 build makes the calls (`kernels::call!`), forms a table's address (`kernels::address!`) and reads the detected features inside loops (`cpu::x86_64::detected`). It is outside Kani's model and is trusted to behave like the equivalent Rust. `call!` declares as clobbered every register the theorems allow a routine to change.

**T7** is randomness. Lean proves of `draw` that it calls `rng::fill` once and succeeds exactly if the draw is accepted, and leaves only `rng::fill` outside. Verus trusts the random source; the contract of `draw`, which appends one entry with the buffer's bytes to the log of draws and succeeds exactly if the draw is accepted; the type of the log; and one line each in key generation and encapsulation, read only by Verus, that passes the log to `draw`. Since proved code can neither create nor copy a log, a proved caller of the crate must assume one. One Kani harness checks `draw` against a restated form of its contract for every 112-byte buffer under a source that the caller installs, and a second checks the loop around `getrandom` for short buffers.

**T8** is the support code.

- Verus models as the identity the value barrier (an empty assembly statement that keeps a value hidden from the optimizer), its variant with an `LFENCE` on x86-64 (`fenced_u64`) and the mark that declares a value public; it assumes that a wipe writes zeros. Heap buffers, including the shared secret, are wiped by `fill(0)` and the compiler barrier from `zeroize`, the crate's only dependency.
- Clearing registers and stack, setting MXCSR and DIT, and `Drop`, `Debug` and `PartialEq` have no contracts. Verus assumes that they change no live value and does not show that any of them is called. For the stack, the assumption needs about 13 KiB free below the caller (130 KiB with debug assertions) or a guard page, since on a shorter stack without one the clearing zeroes whatever lies below it.
- The evidence consists of C13, the MXCSR and DIT checks in [tools/ct](tools/ct/README.md), tests that single-step through the fences, and [mutants](results/mutants/guards.txt) that take out each of these protections.

[verus-trusted.txt](tools/verus-trusted.txt) lists, for both targets, the functions whose contracts Verus assumes, the functions and modules it does not read, the library functions and the type invariants of the four key types. `tools/verus.sh` fails when that list or an assumed contract changes, and whenever it finds an `assume`, `admit` or axiom.

**T9** has two parts. The check on branches and addresses consists of Valgrind in [a stricter build](../../tools/ct/valgrind/README.md), a tracer on the steppers [x86step](../../tools/ct/x86step/README.md) and [armstep](../../tools/ct/armstep/README.md), QEMU for aarch64, the scripts around them and their stubs. It must report faults planted in copies of the binary; it [reports](results/taint-compiled.txt) all 342. The [taint runs](bench/ct/README.md#taint-tracking) trust the rules of the taint tools in [tools/ct](../../tools/ct/README.md) at the root of the repository and the decoder. They report a branch planted in every one of the 24 x86-64 routines, and the removal of MXCSR and of the clearing of stack and registers.

### Loop bounds

Correctness of the routines is total. The statements say that some number of steps reaches the return, for all undefined values; they do not bound that number. Under the Lean statements, every recursion on a number that [a search](../../tools/lean/README.md#what-the-checks-do-not-show) finds counts bytes, bits, lanes, rounds, terms, blocks or those steps, or comes with a proof that it ends ([basis.txt](lean/basis.txt)). One of these, the printed search for Keccak's rotation offsets, stops after 24 steps, which `Verus.KECCAK_P` shows to suffice. Both proofs of the Rust code show that it ends, and `loop` in Aeneas's library is a least fixed point with no bound. Kani checks the wrappers within [bounds](#wrappers-and-binaries) on lengths.

## Limitations

**Scope.** The claims say that the code computes FrodoKEM as the draft defines it. C9 takes the noise bound as a hypothesis, whose probability of failing is the failure rate from the designers' analysis.

**Keys.**

- Loading a private key in the draft's encoding does not verify that the secret matrix belongs to the public key. Hence C9 is stated only for a seed's key pair, generated or loaded from the seed form, and [stored keys need authentication](writeup/5-constant-time.md#declassified-values). C10 holds for all keys that load, since loading checks pkh. A change to the rejection secret s cannot be detected at load.
- A public key is checked for its length and nothing more. If the key is degenerate, say with B = 0, anyone who knows it can compute the shared secret from the ciphertext.
- A key for one of the ephemeral sets is consumed on its first use, yet its bytes can be loaded again. The draft forbids these sets where one public key may see 256 ciphertexts or more. The draft's encodings do not name their set, and a key in them loads under all four sets with its n, so the caller has to keep track of each key's set and count its ciphertexts.

**Randomness and panics.** C6a and C7 make no claim about how the drawn bytes are distributed. They do not address reads of the source by other threads or by a closure that the caller supplies. The Verus contracts also miss reads made without the log, through the public functions `rng::fill` and `SecretBytes::fill_random`; the Lean statements count every call of `rng::fill` in the translated code. An accepted draw may repeat an earlier one or contain unwritten bytes, so a source that the caller installs has to fill every byte with fresh output of a secure generator, also across threads and forks ([rng.rs](code/src/rng.rs) lists its duties). C6 to C8 do not cover panics from a failed allocation, from a processor lacking the features the crate requires, or from a random source or closure supplied by the caller.

**Model and tests.** [lean/README.md](lean/README.md#limits-of-the-models) lists the omissions of the processor model, including signal delivery. The tested claims hold for what was run. For C12 this means the builds, configurations and inputs of [tools/ct](tools/ct/README.md#limitations), where Valgrind executes no AVX-512 or VAES code, and the release build in the taint runs, which execute all x86-64 routines. Both supply the random bytes themselves. Neither follows secrets through the aarch64 code that uses the SHA-3 instructions or sets DIT; there the tracer compares runs on different secrets. For C13 it means the routines the test machine supports and, for the registers' final state, an optimized build. [Chapter 5](writeup/5-constant-time.md#clearing-secrets-after-a-call) says what the clearing does not reach.

## Evidence that the statements have content

**Hypotheses.** A theorem whose hypotheses cannot all hold together is vacuous.

- All 162 claims are applied, in [lean/Witness/](lean/Witness/), to explicit arguments satisfying each of their hypotheses, and a theorem without such an instance makes the check fail. The instances for `_CORRECT` and `_SAFE` cover every count the contracts permit, at a single address layout. On aarch64 a table is constructed for every operand and key schedule.
- Plain Rust satisfies the contracts that Verus assumes, in the proved implementations [frodo/portable.rs](code/src/frodo/portable.rs) and [sha3/portable.rs](code/src/sha3/portable.rs). The one for `shake_rows` relies on the permutation's contracts, and for the pair of states a lemma constructs the result. A test checks that the copies of the contracts in the first file match the original text, and a [model of the log of draws](tools/verus_draws.py) meets `draw`'s contract.
- For the Lean proofs of the Rust code, [Witness/](lean-rust/Rust/Witness/) constructs routines that satisfy all 15 contracts, for every choice of variants and random bytes, and keys of every kind.
- In [tools/spec](tools/spec/README.md), C9's hypothesis holds on a known answer of each of the twelve sets, and at small parameters it fails together with the conclusion. Both branches of C10 occur.

**Conclusions.** A statement can also be too weak. A proof survives the weakening of its statement, so a different judge is needed.

- [In Lean](lean/README.md#tests-of-the-statements), the postconditions of `_CORRECT` are shown to determine all of memory outside named regions (frames, scratch space and padding, for example), and the properties a caller relies on are derived with the theorems as hypotheses.
- The statements are proved false of faulty programs, namely `_CORRECT` and `_SAFE` of every aarch64 routine and of the x86-64 sampler for programs that leak through a jump or an address, fail to return or do nothing, `meets` on the sampler's regions for programs that leak or read out of bounds, and `_STACK` for programs that misuse the frame.
- In Verus, [a second crate](tools/verus-client.rs) restates C6 through C10 in terms of the outputs of call sequences, and [verus_ranges.py](tools/verus_ranges.py) calls the FrodoKEM routines at the endpoints of their ranges and one step outside them. [35 broken versions](tools/verus_broken.py) of the crate and [23 wrong uses](tools/verus_draws.py) of the random source are rejected, each for the expected reason.

**Mutants.** Small changes are made one at a time, by the shared tools for [code](../../tools/mutate/README.md) and [Lean](../../tools/lean/README.md#changed-definitions) in the rows so marked, and otherwise by [a script in this note](tools/mutants-log/README.md). The table counts the valid ones, and the records say how they were drawn. A change after which the tests do not end counts as refused.

| Changed | Judged by | Mutants | Refused | Surviving |
|---|---|---|---|---|
| assembly for [x86-64](results/mutants-x86-64.txt) and [aarch64](results/mutants-aarch64.txt), a sample (shared tool) | tests | 17,054 | 16,881 | 173 |
| [assembly](results/mutants/code.txt), 10 places in each routine | Lean proofs | 388 | 388 | 0 |
| [assembly](results/mutants/planted.txt), planted leaks and accesses out of bounds | Lean proofs | 390 | 390 | 0 |
| [executable Rust](results/mutants-rust.txt), every place (shared tool) | tests | 7,520 | 7,123 | 397 |
| [barriers, fences, wipes, clearing and modes](results/mutants/guards.txt), each taken out | tests, then tools/ct | 142 | 114 | 28 |
| [wrappers](results/mutants/kani.txt), every place | Kani | 860 | 819 | 41 |
| [Verus specifications](results/mutants/verus.txt), a sample | known answers, then proofs | 429 | 428 | 1 |
| [`requires` and `ensures`](results/mutants/clauses.txt), every place | Verus, with the second crate and the ranges | 3,183 | 3,117 | 66 |
| [the Verus text printed in Lean](results/mutants/contracts.txt), every place | Lean proofs of the contracts | 1,955 | 1,878 | 77 |
| [Keccak, the products and the tables in `lean/Spec/`](results/mutants-lean.txt), a sample (shared tool) | `lean/Witness/`, then proofs | 344 | 343 | 1 |
| [`Challenge.lean` and the other definitions of the statements](results/mutants/claims.txt), every place | what a caller derives, and proofs | 4,710 | 4,703 | 7 |
| the statements of `lean-rust/`, on [the Rust code](results/mutants-lean-rust.txt) and on [the join](results/mutants-lean-join.txt), a sample (shared tool) | witnesses, then proofs | 645 | 637 | 8 |

Survivors are listed in [mutants-survivors.txt](mutants-survivors.txt) or in their records, each with a reason found by reading the code.

- *Code.* A surviving change produces identical results in the builds that were run, or another stage refuses it. Of the survivors in Rust, 49 are in code that only one architecture compiles or runs, and there the change does not build or the tests do not end.
- *Protections of secrets.* Since these change no result, they have a separate row, in which a change counts as refused if one architecture refuses it. Tests refuse the removal of every fence, every clearing of stack or registers, and every setting of MXCSR or DIT. Without its four value barriers, the selection of the secret in decapsulation compiles to a branch on a secret, which tools/ct reports. The survivors are protections that another one covers, or whose removal has no effect that the tests see with this compiler, nor, for the value barriers, tools/ct. The count leaves out one change without effect, which passes both.
- *Statements.* A surviving change is equivalent, or stronger and proved nonetheless, or alters clauses that no proof relies on, or strengthens a `requires` that Verus then holds the callers to. For the 8 in the last row, Lean stops at a limit before it reaches a verdict ([survivors.txt](lean-rust/survivors.txt)).
- *Planted faults.* Of these, 128 leaks through an address or a jump pass all of the crate's tests yet break the proof. The count excludes 40 changes without effect, one per routine, whose proofs go through. Because a harmless change of form can also make a proof fail, a failing proof does not show that the changed statement is false. Hence most kinds of planted fault are paired with a harmless control of matching shape, which gets past the proof step that rejects the fault. The kinds without a control are new jumps on aarch64, loads and stores far outside the regions on x86-64, data written over a pointer or count in the frame, and the faults in the AVX-512 permutation.

## Reading guide

The table lists the files to read, statements first. Rust paths are relative to `code/src/`; a file whose name contains `kernel` relates to the assembly routines. Rows 1 to 6 span the chain from the draft down to the processor. Row 7 matters only for reading the `_CORRECT` theorems in isolation.

| # | Files | Lines | What to check |
|---|---|---|---|
| 1 | `frodo/spec/`, except `kernels.rs`; `aes/spec.rs`; `sha3/spec.rs` up to `absorbed`; the constants of `sha3/mod.rs` and enums of `frodo/params.rs` that they use | 777<!--spec-->, of which 376<!--draft--> in `frodo/spec/` | they agree with sections 4 to 7 and 9 of the draft, FIPS 197 and FIPS 202 |
| 2 | the contracts in `frodo/mod.rs`, `ephemeral.rs` and `draws.rs`; the lemmas of C9 and C10, with `noise_in_margin`, `error` and `key_matrices` in `math/correct.rs`, `noise_matrices`, `noise` and `derive` in `math/encrypt.rs`, and `in_margin` in `math/inverse.rs` | 1,498<!--api--> in the first two files | they state C6 to C10 |
| 2a | `Challenge.lean`, `Challenge/` and `Spec/` in `lean-rust/Rust/`; [edits.sh](lean-rust/tools/edits.sh), [translate.sh](lean-rust/tools/translate.sh) and [draws.py](lean-rust/tools/draws.py) | 689<!--rust-claims--> and 240<!--patch--> | they state C6 to C10 of the translation, and the models agree with Rust |
| 3 | [verus_to_lean.py](lean/tools/verus_to_lean.py); [Spec/Verus.lean](lean/Spec/Verus.lean) and [Spec/Contracts.lean](lean/Spec/Contracts.lean); as an example, `sample` in `frodo/kernel.rs` and in [Gen/Verus.lean](lean/Gen/Verus.lean) | 427<!--printer--> and 130<!--bridge--> | the printed text means what the Verus text means, and the regions that `meets` assumes apart are kept apart by Rust's references and the calling convention |
| 4 | `Challenge.lean` and `lean/Spec/`, beginning with [Call.lean](lean/Spec/Call.lean), `sample_safe` in [X86Statements.lean](lean/Spec/X86Statements.lean) and [Stack.lean](lean/Spec/Stack.lean) | 1,233<!--challenge--> | they state C1 to C5 |
| 5 | the wrappers and the choice of variant in `kernels/` (except `scrub.rs`), `cpu.rs` and `cpu/`, beside `frodo/kernel.rs` | 1,623<!--wrappers--> and 400<!--kernel--> | each feature test covers the instructions of its file |
| 6 | the processor model, in note 000015 | 4,806<!--model-->, or 546<!--beyond--> beside Sail's models | as note 000015 sets out |
| 7 | `Frodo.lean` and `Keccak.lean` in `lean/Spec/`, with the definitions of note 000014 under them, beside `frodo/spec/kernels.rs`, `aes/spec.rs` and `sha3/spec.rs` | 714<!--kernels-spec-->, and 276<!--standards--> in note 000014 | each pair defines the same things |

The Lean theorems of C1 to C5 together depend on 6,315<!--lean--> lines of definitions outside `Gen/`, of which 4,806<!--model--> are in note 000015 and 276<!--standards--> in note 000014. The left half of the next table counts the definitions beneath the largest theorem of each kind, which is why its figures overlap. The right half gives the sizes of other parts. [lines.py](tools/lines.py) writes all counts: for Lean the lines of the definitions that the theorems reach, and elsewhere the lines that are neither blank, comments nor tests.

| Theorems | Lines | Part | Lines |
|---|---|---|---|
| `_CORRECT` of C1 | 4,334<!--c1--> | T1, `lean/Spec/` | 906<!--specs--> |
| `_SAFE` of C2 | 4,050<!--c2--> | T4 | 282<!--keccak--> |
| `_CORRECT` of C3 | 4,069<!--c3--> | T5, Kani harnesses and `calls.py` | 926<!--kani--> |
| `_SAFE` of C4 | 3,749<!--c4--> | T7 | 205<!--rng--> |
| `_CORRECT` and `_SAFE` of C5 | 4,206<!--c5--> | T8 | 853<!--external--> |
| `_CONTRACT` | 4,127<!--contract--> | T9, in `tools/ct/` of this note | 2,949<!--ct--> |
| `_STACK` | 4,021<!--stack--> | | |

## Running the checks

```
./check.sh quick     # pages, tests with known answers, generated files, the rules on loaded words and shift counts, stored records
./check.sh one       # the result and addresses of the x86-64 sampler, proved from source
./check.sh full      # also aarch64 under QEMU, sanitizers, fuzzing, Lean, Verus, Kani, branches and addresses
./check.sh mutants   # the changes that the shared tools make, and faults planted in the translation
./check.sh timing    # timing tests on this processor
```

The script follows the [form](../../tools/check/README.md) common to all notes. Most of its stages need an x86-64 Linux host. [REQUIREMENTS.md](REQUIREMENTS.md) lists the tools, their versions and the commands to install them. If a stage's tool is missing, that stage prints SKIP and the verdict is INCOMPLETE. Using a single routine, the level `one` shows what the Lean proofs depend on: a statement of a few lines, the processor model, and the kernel's check that the routine's bytes satisfy the statement in that model.

| Stages | What they show |
|---|---|
| text, tests, generated, taint/loaded-words, taint/shift-counts, records (`quick`) | 146 unit tests and 17 others, among them those on wiping (C13); the assembly matches its generators and keeps the rule on loaded words (A1), and its shifts take their counts from instructions or tables; links, tables and stored records match the tree |
| tests/unoptimized, tests/aarch64 | the tests in a build with debug assertions, and under QEMU as Neoverse N1, V1 and a core with every feature; Cortex-A72, which lacks required features, is reported as unsupported |
| tests/without-vpdpwssd, tests/stored-key, tests/schedule-search, build/schedule-search, taint/loaded-words-compiled | programs behind statements in chapters 2, 3 and 5 |
| vectors/botan, vectors/liboqs, generated/vectors | 300 cases of Botan and 600 of liboqs; the file of test vectors is generated again |
| vectors/hashes | the results of liboqs on up to 2,000 inputs of each set, under up to seven [selections](fuzz/README.md#stages) of routines |
| vectors/specification, vectors/lean | the Verus specifications and the statements of C9 and C10 on known answers (T2), and the Lean specifications |
| sanitize, fuzz, controls/fuzz | AddressSanitizer and Miri report nothing; runs against liboqs; the same targets find six planted faults |
| generated/bytes, build, audit with its parts, basis, lock | C1 to C5, and what they rest on |
| replay, replay/leanchecker, kernels | the same in Lean's kernel again, and in con-leche and nanoda |
| controls, controls/code, controls/claims, controls/contracts | planted faults in proofs, code, claims and contracts are refused |
| build/rust, and audit, basis, lock, replay, controls and kernels for it | C6 to C10 in Lean, and what they rest on |
| generated/translation, vectors/translation; mutants/translation (`mutants`) | the translation is written again, gives the known answers, and shows planted faults (T10) |
| build/verus | C6 to C10 in Verus: 934 items on each target, with debug assertions off and on; the printed contracts, the second crate, the ranges and the wrong uses of the random source |
| controls/verus | 35 broken versions are refused |
| build/kani | C11, the contract of `draw`, and four harnesses on support code |
| taint/compiled, taint/conditional-moves | C12; no conditional move from memory in the library as compiled for x86-64, without the generic `_with` methods |
| tests/guards, tests/targets | no floating point in the crate as compiled for the host; no build for big-endian targets or 32-bit pointers; calls and returns keep the rules of control-flow protection, stepped through on both architectures and enforced on aarch64 |

`quick` and `one` each run for one to three minutes, and `timing` for about 75 on four idle cores. The stage taint/compiled needs [43 processor-hours](results/taint-compiled.txt), and the rest of `full` about 25. The Lean build needs up to 2 GB for each job. [Recorded runs](results/) list each stage's time and memory.

To run the tests natively on an aarch64 host, use `cargo test --locked --release` in `code/`. Tests skip any routine their processor cannot execute. Granite Rapids and Neoverse V2 between them run all 40; [processors.txt](results/processors.txt) records native runs on these, on Neoverse N1 and V1 and on Zen 4.
