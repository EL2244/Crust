# Proofs of the Go implementation's assembly routines

In this note's [Go implementation](../../../../go/README.md) of P-384 and P-521, each assembly function that Go calls is an *assembly routine*. Apart from `cpuModel` and `implementer`, which identify the processor, every routine is proved from its linked bytes to compute its result and keep to its memory, with branches and addresses independent of data except in the inversion of public numbers. The proofs hold for the arguments listed [below](#theorems) and in the processor model of [note 000015](../../../../../000015-processor-model/README.md). The routines use AVX2, AVX-512 with IFMA, NEON, SVE2 and 64-bit words. Lean's kernel evaluates all checks inside the proofs.

We wrote the model ourselves ([x86-64](../../Machine/X86/README.md), [AArch64](../../Machine/A64/README.md)), and it is [trusted](#trusted). For these routines, other than `drainSlowly` (a loop of zero stores), it is [compared in tests](#controls) with processors, and a proof shows that it [refines](../../../../../000015-processor-model/lean/sail/README.md) patched versions of two public Sail models. Subject to the assumptions and exceptions stated there, [a further proof](../../../sail/README.md) transfers the following to Sail's execution, again without `drainSlowly`: the results, the saved registers, the bounds on loads and stores, and the clearing done by `drain` (its stack frame and one word are zero at exit) and by the routines that zero registers (on arm64, only the low 128 bits of the vector registers). Statements about timing are made only in our model. The results stated in our model are [lifted to the Go code](#callers-and-wrappers) that calls the routines, for [admitted layouts](../README.md#the-interface-between-layers) in memory and except for `drain`, `drainSlowly` and the routines that clear registers. The statements on timing are not lifted.

The linked bytes depend on the Go release. The committed *text* is the disassembly of these bytes. It is in the four files `ifma.S`, `avx2.S`, `slow.S` (the routine `drainSlowly`) and `neon.S` and comes from a build by Go 1.27.5 for linux and from objdump 2.42. The method that takes linked bytes to theorems under [Go's ABI0](#gos-abi0-stack-and-memory) can be reused for other assembly in Go, but the scripts and the contracts (what a routine assumes at entry and guarantees at exit) refer to this package by name.

## Theorems

Termination of the routine without a fault is part of every theorem other than `fences_ok`, `masks_ok`, `forks_ok`, `slow_plain` and `neon_spares`, which are about the text. The [observer](../../../../writeup/14-assurance.md#the-correctness-statement) records what timing is assumed to depend on. It sees the address of each instruction and memory access, and on amd64 also the masks of memory accesses, the words that [plain loads](../../Machine/X86/README.md#what-an-observer-sees) read, and the operands of multiplications in vector registers unless MXCSR is 0x1fbf; on arm64, the predicates that govern SVE instructions.

### Field arithmetic and table scans

Most routines operate on a *space*, an array holding the limbs of every element of a workspace (scratch memory that the Go code draws from a pool). The words of a space are its *cells*. For the arguments that its theorem covers, a routine has a *task*, which lists the elements that get read with the limb ranges assumed of them, the residues and limb ranges of the results, and any other cells that may be touched. Two kinds of routine are *loops*: `double` repeats a doubling; `steps` repeats the [column step](../../../../writeup/04-variable-base.md#one-sign-per-base) R ← 2R + T of a comb (the AVX2 versions are `doublePairs` and `stepPairs`). The IFMA multiplications and loops have a public argument `pace`. It says which multiplications are followed by a fence, and its top bit makes the P-521 versions of these routines end with stores of zero. The word `sve` of the space selects NEON or SVE2 in the arm64 routines `products`, `double` and `steps`.

| routine | theorems | result | conditions |
|---|---|---|---|
| IFMA: `mul`, `wide`, `sum`, `move`, `double`, `steps` for both curves, with the subroutines `product*<>` | `mul384_ok` … `move521_ok`, `Planes.double384_ok` … `Planes.steps521_ok` | `Performs`: the residues and ranges of the task | all arguments that have a task in `../Check/VectorPlanes.lean`; all values of `pace` |
| AVX2: `mulPairs`, `sumPairs`, `movePairs`, `doublePairs`, `stepPairs` | `mulPairs384_ok` … `stepPairs521_ok` | `Performs` | the tasks in `../Check/VectorPairs.lean` |
| arm64: `products`, `sum`, `move`, `double`, `steps`, with `three*<>` and `four*<>` | `Arm.products384_ok` … `Arm.steps521_ok` | `Performs` | the tasks in `../Check/VectorTrios.lean`, for `steps` with two equations on the state at entry (`Chain.run`); the word `sve` 0 (NEON) or 1 (SVE2, [read for any vector length](../../Machine/A64/README.md#vector-length)) |
| arm64, P-384 in 64-bit words: `mulWords` … `stepsWords` | `Arm.*Words_ok` | `Serves`: residues below p, given inputs below p | the tasks in `../Check/WordUnits.lean`, in one array |
| IFMA: `scan384`, `scan521` | `scan*_ok` | `Looks`: the residues of the entry, y with the sign of the digit, if the index (without the digit's top bit) lies in the table and the entry's limbs are in range; K1 and K2 are cleared at exit | 1 to 96 digits, 8 to 256 entries in groups of eight |
| AVX2: `scanPairs384`, `scanPairs521` | `scanPairs*_ok` | `Looks` | one coordinate for the first 1 to 4 of eight digits; tables of 32 and 64 entries |
| arm64: `scan384`, `scan521` | `Arm.scan*_ok` | `Looks` | one coordinate for 4 digits; tables of 4 to 256 entries in groups of four |
| arm64: `scanThree`, a scan for elements in 64-bit words | `scanThree_ok` | three limbs of each of four selected entries, if the index, without the digit's top bit, is below the number of entries (4·groups) | groups 1, 2, 4, … 64; elements of 6 limbs and of 9 limbs |

### Inversion

The letters f, g, d, e and c are used as in [chapter 7](../../../../writeup/07-inversion.md#divsteps). The theorems hold for any odd modulus m up to 2^521. The three inversion loops (`divide`, `divide30`, `divideNEON`) are proved for both values of `public` (a flag set when the numbers are public, allowing the loop to stop at g = 0), starting from 0 ≤ g ≤ m, d = 0 and e within ±2m.

| | `divide`, `update` | `divide30`, `update30` (limbs of 30 bits, for AVX2) | `divideNEON` |
|---|---|---|---|
| theorems | `divide_ok`, `update_ok` | `divide30_ok`, `update30_ok` | `divideNEON_ok` |
| subroutines | `begin<>`, `limb<>`, `group<>` | `limb30<>` | |
| batches | 22 and 29, of 48 [period-three](../../../../writeup/07-inversion.md#divsteps-with-public-signs) divsteps, whose signs and increments follow the step number modulo three | 43 and 58, of 24 period-three divsteps | counts 31 and 41, of 30 [half-delta](../../../../writeup/07-inversion.md#divsteps) divsteps, whose counter starts at c = 0 |
| start | f = m and the scaled identity matrix | the same | f = −m, limbs in range |
| result of the loop | the state of the inversion (d and e modulo m, the last matrix not yet applied) after all batches or after fewer that end in g = 0 | the same | f, and d modulo m with a bound, after all batches but the last, or after fewer that end in g = 0 |
| result of the update | one update by the matrix | the same | |
| conditions of the update | numbers within ±2^526, matrix rows of 1-norm up to 2^48, and `least` 0 and 2^47 (the multiples j·m added to d and e have j ≥ `least`) | bounds 2^560 and 2^30, and `least` 0 and 2^29 | |
| MXCSR | any flags | any flags | |

### Clearing, and properties of the text

| routine | theorems | result | conditions |
|---|---|---|---|
| `drain` | `drain_ok` | the word that its argument points to and its frame of 80 words are zero at exit; everything but AX, CX, X0, the flags and the word that saves BP is preserved | |
| `drainSlowly` | `drainSlowly_ok` | the same, with a frame of 64 words | |
| `zeroRegisters` | `zeroRegisters_ok` | the general registers other than SP, BP and R14 are zero at exit and the flags are constant; also zero are X0 to X15 (level 0), all of Z0 to Z15 (1), or Z0 to Z31 and K0 to K7 (2); everything else is preserved | levels 0, 1, 2 |
| `zeroRegistersArm` | `zeroRegistersArm_ok` | R0 to R17, R19 to R27 and V0 to V31, with the upper bits of Z0 to Z31, are zero at exit and the flags are constant; everything else is preserved | |
| all routines on amd64 | `fences_ok`, `slow_plain` | an `lfence` follows each `ldmxcsr` | |
| IFMA: `scan384`, `scan521` | `masks_ok` | the digits are loaded under a mask cut to the count in CX | that CX holds the number of digits left is read off the text |
| all routines | `forks_ok`, `slow_plain` | no conditional branch targets the next instruction, so calls with equal traces (lists of what the observer records) take every branch the same way (`same_ways` in `Forks.lean`); no instruction is [marked as code for public data](../../Machine/X86/README.md#what-an-observer-sees), which would exempt its plain loads | for `same_ways`: a call from outside the program, each instruction at an address of its own, no other code |

Apart from the upper parts of Y0 to Y15 and the masks of the table scans, only `drain`, `drainSlowly`, `zeroRegisters` and `zeroRegistersArm` have a specification of what the vector registers contain after a call.

### Routines without a theorem

No theorem covers `cpuModel` or `implementer`, since the model has neither `cpuid` nor MIDR_EL1. `dump.py`, which writes the text from the linked bytes, compares the seven instructions of `cpuModel` and the four instructions of `implementer` with a copy. Their output selects among routines and `pace` values, all of which are proved, and it switches four measures against timing effects. The output of `cpuModel` determines whether the Go function `drainMore` calls `drain`, whose stores of zero are meant to push secrets out of the store queue, and whether `drainSlowly` takes the place of `drain` in deterministic signing. If IFMA is available, the output of `cpuModel` also determines whether `secretSum` moves the frames of a multiplication by a secret scalar down the stack. The test of `implementer` prevents use of the 48-bit limbs of P-384 on Apple's cores. The [prefetcher](../../../../go/README.md#data-dependent-prefetchers) of these cores is not in the model.

### Programs and premises

`Text.lean` confirms that the programs are the ones whose text appears in the four files `ifma.S`, `avx2.S`, `slow.S` and `neon.S`. Lean's kernel makes this check by running the parsers of instructions line by line. The theorems on arm64, those for `sve` 1 excepted, are stated for `armv8`, the program where SVE instructions fault, and for that reason hold on cores that lack SVE. `Either.lean` transfers them to `neon`, the full arm64 program from `neon.S`, where SVE instructions run too. `neon_spares` (`Spared.lean`) states that no instruction of that program to which the model gives a meaning reads or writes R18, a register reserved by Apple's systems and Windows, and that no such instruction is `br` or `blr`.

Three modules show that the statements are not empty.

- `Witness.lean` shows that the premises can be met (on arm64, the premises for the program `neon`; for `drainSlowly`, `Slow.lean` shows it). For `Performs` and `Looks` they can be met with any contents of the table, the digits and the space, except for the word `sve`. For the inversions this is shown beside their theorems, with any input words; the Go code that calls them is proved to meet their conditions on the numbers (`served` in `../Words`).
- `JointRan.lean` shows of each routine with a theorem of `Performs` or `Looks` that one call with inputs in range and not all zero runs to its return and leaves its results. On arm64 the call runs in `neon`, and for `products`, `double` and `steps` only with `sve` 1.
- `Refused.lean` shows that `Performs` is false of 15 small x86-64 routines for one addition modulo 97, with one fault apiece; the routine without a fault passes the two calls that expose them.

### Method

Compiled Lean programs find the places in the code, the numbers of steps and the functions on elements, and the proofs receive these as values. In a proof, a piece of code runs once for all positions in the space (`Space.lean`). Sequences of elements are then built from blocks (`Strips.lean`), and loops are built from iterations (`Turns.lean`). From Mathlib the statements take `ZMod` and the absolute value, and the proofs take tactics and lemmas. Mathlib plays no part in the model or in the [checkers](../../../../writeup/14-assurance.md#verified-checkers) (Lean functions proved to accept only true claims).

## Go's ABI0, stack and memory

For the routines on a space, [`Units.lean`](Units.lean) states what follows; the contracts of the others are in `Served.lean` and `../Check/*Calls.lean`.

| | amd64 | arm64 |
|---|---|---|
| arguments | the words above the return address, only read | from sp + 8, only read |
| assumed at entry | space and table aligned to 8 bytes; the space disjoint from the stack; the routines' constants in place, disjoint from the space and the stack below; no range wraps around; table and digits disjoint from the stack below and the cells of the task | the same; sp a multiple of 16 |
| returns | to the caller, SP + 8, BP preserved, upper parts of Y0 to Y15 zero | to R30; sp, R18, R28 (g), R29, R30, FPCR and DIT preserved |
| MXCSR | multiplications, loops, `divide*`, `update*`: Go's control bits assumed, the six flags set at exit; others: any value, preserved | |
| stack | multiplications, loops, `update*`: 24 bytes below the return address; `divide*`: 32; `drain`: 648; `drainSlowly`: 520; others: none | routines with a frame: 24 bytes below the word under sp, which holds the caller's R29 and is not written; others: none |
| accesses | the elements of the task, the cells that it names as scratch or as neighbours (cells that may be accessed but keep their contents), constants; table scans also the table and the digits (IFMA: up to 16 bytes past them, under a mask) | the same, and the word `sve` |
| changes | the results, the scratch cells and the stack below, which may hold anything; neighbouring cells are preserved | the same |
| results | residue and ranges of the limbs, not the limbs themselves | the same |
| timing depends on | arguments, SP, BP, MXCSR at entry; in `divide*` with `public` 1 also the numbers | arguments, sp, R30; in `products`, `double` and `steps` also the word `sve`; in `divideNEON` with `public` true also the numbers |

The rest of the facts in this section come from reading the text of the four files or the Go sources.

The ABI is followed with one exception. Go's `abi-internal.md` declares the status bits of MXCSR callee-save, but the routines that multiply leave them set. Go does not read them, though C code on the same thread could. No theorem applies to these routines if C code has changed the control bits (FTZ and DAZ among them).

- Registers. On amd64, R14 is never written, and R15 is written by `zeroRegisters` and by nothing else. Go's wrapper clears X15 after an ABI0 call.
- Stack. A routine may write the frame pointer, return addresses and MXCSR (over the constant 0x1fbf, which it stores first) on its own stack; `drain` and `drainSlowly` also write zeros there, and `divide` and `divide30` a counter, which their contracts state is cleared at exit. A routine never calls out, which means the stack cannot be moved while it runs.
- Other writes. Everything else a routine writes is a function of the words it reads and goes into arrays of integers, so the garbage collector and the write barriers play no part. The routines of `trios_arm64.s` that multiply also store addresses of their own space, which sits on the heap, in words of that space that Go code never reads.
- Preemption and signals. The flags that a multiplication routine sets stay set throughout its run: the runtime does not preempt inside assembly (`isAsyncSafePoint` in `runtime/preempt.go`), and a signal handler restores MXCSR and the registers, [except those of AVX on NetBSD](../../../../go/ASSEMBLY.md#interface-of-the-routines).

## Trusted

The statements, the scripts that read the linked bytes, the processor model and Lean are trusted, along with the points below the table.

| component | lines |
|---|---|
| statements: `Spec`, `Units`, `Served`, `Serves`, `NeonCode`, `Divide30Spec`, `LagSpec`, `Divides` and `Updates` in `Divide`, the definitions that these name in other files (`DividePass`, `DivideLanes`, `Inversion`, `Cert/Inv` and others, all in [`../statements.txt`](../statements.txt)), the theorems `*_ok` with their `Abi`; `../Check/{Vector*,WordUnits,*Calls,Dump}` | 500, not counting the theorems, the definitions taken singly from a file, `Vector*` and `WordUnits` |
| disassembly and the final check: `dump.py`, `regen.sh`, `check.sh`, `gate.py`, `pinned.txt`; objdump, whose text GNU as reassembles for comparison (limited to the extensions that the package's `init` tests for, and with SVE2 only behind the test of the word `sve`) | 410 |
| the model, in [note 000015](../../../../../000015-processor-model/lean/Isa): `Isa/{Word,Contract,Source,Micro,Instr,Observer,Sem,Run,Lex,Text,Include,Names}`, `Isa/X86/{Syntax,Scalar,Vector,Parse}`, `Isa/A64/{Syntax,Sem,Parse}`, `Spec/Params` | 5,480, without `Spec/Params` |
| Lean's kernel; its elaborator, to cut the files into lines | |

### Callers and wrappers

The argument lists are copied by hand. [`../Seam`](../README.md#four-layers-and-their-join) checks them against the declarations printed by go/types. On [the layouts that it admits](../README.md#the-interface-between-layers), it lifts the results of the routines to the callers in `../Trace`, the layer of proofs about calls made by the Go code. It leaves out `drain`, `drainSlowly` and the routines that clear registers, whose calls `../Trace` [reads as empty](../README.md#functions-that-only-clear), and it does not carry over the statements on timing. The layout of the spaces rests on `layoutCheck` and `trioLayout`, Go constants that compile only with the numbers built into the assembly.

The wrappers that the compiler places between its internal calling convention and ABI0, and the tests of processor features in `init`, are trusted. It is not proved here that `init` selects the level of `zeroRegisters` that the processor supports, nor that it substitutes the routine for the empty `clearRegisters` that `../Trace` reads.

### Routines that clear

`dump.py` checks the text of three things that the statements do not fix:

- `drain`, `drainSlowly` and the two routines that clear registers are compared with a copy (`pinned.txt`), because their theorems give the state at exit but not how that state is reached (`drain` stores zero 81 times and `drainSlowly` 65 times);
- the 40 stores of 32 zero bytes that end the IFMA multiplications and loops of P-521 if the top bit of `pace` is set (in the theorems, the four words written by each store are scratch cells);
- the store of 0x1fbf that precedes each `stmxcsr` and that the `stmxcsr` then overwrites at the same place. No statement requires [that store](../../../../go/README.md#constant-time).

`zeroRegistersArm` preserves the predicate registers of SVE. Among these the routines write P0 and no other, using a constant.

### Linking

Linking is trusted, and taken to be internal and without cgo. `linked.sh` compares the routines in another linked binary with the text. `regen.sh` checks that `-buildmode=pie` yields the same text, and that with `-dynlink` (plugins) it differs at most in instructions that take an address from the GOT. Such instructions would lie outside every theorem; with Go 1.27.5 there are none.

### Assumptions of the model

The theorems inherit the assumptions of the model ([x86-64](../../Machine/X86/README.md#the-machine), [AArch64](../../Machine/A64/README.md#the-machine)), which include the absence of page faults, a clear DF, code disjoint from data, no effect from `lfence`, and masked accesses that are performed in full. For SVE2 wider than 128 bits, the model's [reading of the bits above the low 128](../../Machine/A64/README.md#vector-length) has been tested at 256 bits only, against qemu ([record](model.txt)).

### Timing of instructions

The model assumes that instructions execute in data-independent time, whether or not DOITM or DIT is set. `listed.py`, run by the stage `go` of [`../check.sh`](../README.md#the-check), checks the amd64 mnemonics against the extract of Intel's list in `code/small/tests/step_x86.h`, which covers the instructions of our [C and Rust implementations](../../../../code/small/README.md), and fails unless the mnemonics outside the extract are the ones in the table below. On arm64, `dump.py` does the same with `code/tools/dit_a64.txt`, an extract of Arm's list. The table gives the instructions of the four files that these lists do not cover, apart from jumps on amd64 and branches, calls and returns on arm64.

| list | applied to secrets | not reached by secrets | others |
|---|---|---|---|
| omitted by Intel's list | `vpbroadcastq`, `bzhi`, `sarx` | | |
| not classified by our extract of it | `vmovdqu16`, `kxorw` | `kmovq`, `kmovw`, `knotw`, `vpcmpgtq`, the accesses to MXCSR | `lfence`, `vzeroupper`, `call`, `ret`, `nop` |
| no row in the extract of Arm's list | `rshrn2`, `ld1`, the single-lane form of `st1` (which passes by its mnemonic) | `fmov`, `adrp`, `udf` | |

## Controls

[tools-linked](../../../tools-linked/README.md) runs the linked instructions one by one, and each routine as a whole, `drainSlowly` excepted, on processors and compares the results with the model. Seven x86-64 cores and Neoverse V1, V2 and N3 show [no difference](../../../tools-linked/results.txt) for the instructions that each core has, at untagged addresses. The comparison excludes two kinds of case: masked accesses past a page that do not fault, and states in which only the model faults.

`model.sh` runs each instruction form of `neon.S` under qemu against the model. Its 597 forms show no difference apart from 30 states in which only the model faults, and its 14 forms of SVE none at 128 and 256 bits ([record](model.txt)).

`seeded.sh` runs four scripts that inject faults and compares their output with [seeded.txt](seeded.txt).

- `seeded.py`, `seeded_trios.py` and `seeded_scan.py` alter one instruction or constant at a time (the first two on a random sample), find new certificates (lists of steps that the checkers replay), run the checkers in compiled form and list the changes that pass. Of 580 changes, 570 are refused (57 of 60 on amd64). The other ten do not change a result, for the reasons given in seeded.txt. None alters `drainSlowly`, `divideNEON`, `scanThree`, `zeroRegistersArm` or the data of `neon.S`. `seeded_trios.py` alters the routines on 64-bit words when given the argument `words`. Removing the `lfence` after an `ldmxcsr` is a case that `seeded.py` leaves to `fences_ok`.
- `seeded_dump.sh` introduces 22 changes that `dump.py` might miss. All of them are seen: for each, `dump.py` fails or writes another text.

## Checking

    sh check.sh PACKAGE_DIR

runs `go vet`, builds the package's test binaries, disassembles every function of its `.s` files from the linked bytes with GNU objdump (`ifma.S`, `avx2.S`, `slow.S`, `neon.S`), finds certificates and checks the theorems. The check fails if a routine other than `cpuModel` and `implementer` lacks a theorem, or if a module was not built from these bytes (`gate.py`). The axioms are checked in the `report` stage of [`../check.sh`](../README.md#the-check).

The script in this folder requires an x86-64 host, Go, python3, binutils for x86-64 and arm64, Lean 4.34.1, a built Mathlib and Aeneas's library, which the Lake package requires.
