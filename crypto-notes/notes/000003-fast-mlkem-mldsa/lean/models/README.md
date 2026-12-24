# The models on this library

The [proofs about our ML-KEM, ML-DSA and SHA-3 library](../README.md) depend on the processor model of [note 000015](../../../000015-processor-model), which gives the evidence for the model as a whole, and on a [model of C](../base/README.md). Below we explain how the claims use the processor model and how both models are tested on this library: its instructions against manuals, processors and assemblers, its C against compiled code and Cerberus. The test outputs sit in [results/](results). The library comes in [nine versions](../../code/README.md#targets), known as *targets*.

## The processor model in the claims

The two architectures share one abstract machine, with registers, flags, a byte-addressed memory and an instruction pointer. Execution is stuck on an instruction form that the model does not list. Results undefined in the manuals are arbitrary, and theorems are valid for every value they can take. These simplifications bear on the claims.

- Code is kept apart from data and may be loaded at any addresses. Page faults do not occur, and each theorem states which bytes may be read and written.
- Execution uses one thread and does not speculate. Fences and barriers do nothing. [TCB/Stack.lean](../TCB/Stack.lean) adds signal handlers.
- The processor is assumed to support every extension the code uses. Branch target enforcement and shadow stacks lie outside the model.
- On x86-64 the model omits the flags PF, AF and DF, which no instruction of the library reads. A write to MXCSR faults if the value written is 2¹⁶ or more, and a read gives 16 bits. A masked access is taken to access its whole operand.
- On AArch64 an access based on `sp` faults if `sp` is not a multiple of 16, and FPSR is left unspecified after a saturating instruction.

The [parser](../../../000015-processor-model/lean/Isa/Text.lean) runs as compiled code during elaboration and defines each program as a literal term. It accepts a limited list of directives and refuses text that could mean something else to a preprocessor or to one of the assemblers. It does not read the macro files in [asm/include](../../code/asm/include). Instead it fixes the meaning of their macros, making the landing pad of a function a no-op, and it skips alignment padding.

### Leakage

The leakage of a step consists of the address of the instruction, the address, size and direction of its memory access, and the words that the [rules of an observer](../../../000015-processor-model/lean/Isa/Observer.lean) name. [TCB/Observer.lean](../TCB/Observer.lean) takes the standard rules of note 000015 and adds `fmov`. The claim `watched` states that these rules apply to every instruction, with no code exempt as handling public data, and that the files keep to a [list of forms](../TCB/Forms.lean), without floating-point arithmetic, SVE, shifts of general registers by a register or `cmov` from memory. The following rules apply to instructions in this library.

| rule | what leaks |
|---|---|
| `reload` | the value that a plain load brings into a general register: a 32- or 64-bit `mov`, or a `movzx` of a byte, from a base register plus a displacement |
| `vectorMul` | the sources and the accumulator of vector multiplications on x86-64, when MXCSR is not 0x1fbf |
| `bitMask` | the masks of compress instructions and of `pext` |
| `accessMask` | the mask of a masked memory access, except where the instruction always reads its whole operand |
| `fmov` | the source of an `fmov` between a general and a vector register, which Arm does not list as having data-independent timing under PSTATE.DIT |

Plain loads leak, since on Ice Lake their timing can depend on whether the loaded words repeat ([note 000002, chapter 13](../../../000002-fast-p521-p384/writeup/13-constant-time.md#reload-timing-on-ice-lake)). The leakage of an instruction does not depend on whether DIT is set. The tests on this page compare values and do not show that timing is independent of the operands that the rules leave out; where the vendors guarantee it, the tables [x86.tsv](x86.tsv) and [a64.tsv](a64.tsv) say so.

## Running the tests

By a *line* we mean an instruction as written in an assembly file. A *form* is a line up to the renaming of registers (and, on x86-64, up to the address of its memory operand as well). In a differential test, the [programs of note 000015](../../../000015-processor-model/test/README.md) execute an instruction on pseudo-random states and compare all registers, the flags, memory, the next address and faults. Any result left unspecified by the model is excluded from the comparison. Every test is paired with a control in which planted errors must be detected. Run from `lean/`:

```sh
bash models/x86.sh processor assemblers extensions table   # on x86-64
bash models/a64.sh processor assemblers extensions table   # on AArch64
RUN='qemu-aarch64 -cpu max,sve=off' bash models/a64.sh processor
lake exe cache get; tests/seam.sh 20 avx2; COVER=1 tests/seam.sh 40 avx2; python3 tests/tokens.py   # or another target
tests/seam.sh 0; python3 tests/cerberus.py record neon sha3 v2 apple   # on AArch64; copy .lake/seam/{neon,sha3,v2,apple}-*.json to the x86-64 machine
tests/cerberus.sh DIR; tests/seam.sh 0; PATH=DIR/inst/bin:$PATH CERB_INSTALL_PREFIX=DIR/inst python3 tests/cerberus.py
```

The scripts run under Linux, given the tools listed in [REQUIREMENTS.md](../../REQUIREMENTS.md). DIR is the folder in which cerberus.sh builds Cerberus. Any failing test or control makes its script fail. A control on changed forms fails if more than one change in twenty is missed.

## x86-64

### Manual

[x86.tsv](x86.tsv) has a row for each of the 186 mnemonics in the assembly files, counted without size suffixes, giving the operand shapes found by [used.py](used.py) and the page of the Intel SDM. The model and the manual agree on every one of them. [tables.py](tables.py) checks that the rows coincide with the instructions of the files and that the columns for leakage and for unspecified results describe the model.

### Processors

On the 736 forms in the files, each tried on 100 states, the model agrees with Granite Rapids, Emerald Rapids, Sapphire Rapids, Ice Lake, Zen 4 and Zen 5. The agreement extends to the 18,365 distinct lines of those files with displacements reduced modulo 64, each line tried on 12 states. Cascade Lake, Zen 3 and Zen 2 agree with the model on everything they support, which is 729 of the forms on Cascade Lake and 437 on the other two. The model is stricter than the processors in two cases: it counts a masked access as an access to all of its operand, and it gives `ldmxcsr` no meaning for bit 17, although AMD processors accept that bit.

A control runs the model on 703 forms, each changed in one place. A difference turns up for 676 of them. Of the rest, 14 have no meaning in the model and 13 are equivalent to the original on the states tested.

### Assemblers

The files go through GNU as (ELF) and LLVM (ELF and Mach-O) as well as through the model's assembly parser, whose output is compared to theirs. All 26,309 instructions and 107,392 bytes of data match. [extensions.py](extensions.py) assembles the routines reachable from each target and restricts the assembler to the extensions that target tests for. The only addition is `endbr64`, the landing pad of the routines called from C, and processors without CET execute it as a no-op.

## AArch64

### Manual

[a64.tsv](a64.tsv) lists the 132 kinds of instruction that [a64_classes.py](a64_classes.py) identifies, one to a row, and names for each the page of Arm's A64 instruction set. The script tables.py checks it in the same way. The model agrees with the pages; for `cmeq` the reference is [sail-arm](https://github.com/rems-project/sail-arm), itself derived from Arm's specification, and [A64Pages.lean](../Witness/Models/A64Pages.lean) proves that `sqdmulh` and `sqrdmulh` compute the results their pages specify. An instruction leaks its source operands in the model if its page does not list it for PSTATE.DIT, except that `cmeq` on two registers is backed by a [measurement](../../bench/results/forms.tsv) in place of the listing.

### Processors and QEMU

The model matches Neoverse V2 and QEMU 8.2.2 on the 2,078 forms in the files (100 states per form) and on their 20,734 distinct lines (12 states per line). With Neoverse V1 and Neoverse N1 it agrees on the subset of forms each core supports: 2,077 on V1 and 2,017 on N1. V1 lacks the speculation barrier SB; N1 lacks SB, SHA3 and DIT. The model faults on a few hundred states on which QEMU does not, making it the stricter of the two.

A control runs the model on 2,073 forms, each changed in one place. A difference appears for 2,050 of them; the other 23 are equivalent to the original on the states tested.

### Assemblers

Output from the parser is compared with what GNU as assembles from the files (26,166 instructions and 45,584 bytes of data). The output of GNU as is compared [with that of LLVM](a64_formats.py) for ELF and Mach-O. Neither comparison turns up a difference. The routines of the neon target assemble for Armv8.0-A, those of the other targets for Armv8.2-A with SHA3.

## C

The proofs work from the C code of the nine targets, `api.c` and `sha3.c` as clang's preprocessor emits it with empty system headers. The one exception is the function with which the portable (C only) target fills buffers with zeros, which is copied from `api.c`. All this code is read with the [parser in `lean/base`](../base/README.md#c-model). GCC's preprocessor produces the [same tokens](../tests/tokens.py).

### Compilers

[seam.sh](../tests/seam.sh) checks all nine targets against compiled code. For each target, it executes all 63 of its functions in the C model and compares their return values and output bytes with those produced by the compiled functions.

In the eight assembly targets, each call of an assembly routine is executed on the processor, or under an emulator that `CROSS` and `RUN` name, and tested against the routine's signature (the buffers and values in its contract).

- The call receives no inputs beyond those that the signature names; random bytes fill everything else.
- It must leave memory unchanged outside its outputs and any areas that the signature permits it to overwrite. Bytes in those areas, some 5% of the results, are excluded from the comparison.
- A second call follows with the same inputs and other random bytes everywhere else, including the unused registers and the bytes that a routine may read past the end of a string. Both calls must give equal results and leave each overwritten byte equal in both or unchanged in both, as [`Local`](../TCB/Left.lean) assumes.
- Routines that write addresses or copy memory are run alongside the [C functions](../TCB/Standins.lean) that model them.

A second run forces the ML-DSA samplers to fail on some inputs; when a call fails, the comparison covers its return value only. All eight assembly targets agree: those for x86-64 on an Intel Xeon, with the library compiled by GCC 13 and by clang 18, and those for AArch64 under QEMU, with GCC 13. The runs leave 5 to 14 of a target's roughly 2,200 to 2,580 statements unexecuted, all in the part of ML-DSA signing that schedules mask generation. Fifteen mutations placed in the signatures, the C text, a structure and a modelling function are all detected.

For the portable target, the model [links](../TCB/Link.lean) the six C files and runs the routines too, so that nothing except `memcmp` is external. It agrees with the compiled code for both compilers, also when the samplers fail, and all bytes of the results are compared, except for a failed call in the second run. The runs execute all 771 statements of the routines and all but 38 of the 3,628 in the top-level file. Five mutations of the C text are all detected.

The script also [compares](../tests/layouts.py) every structure's sizes and offsets with clang's (282 values for neon, 276 for every other assembly target); every one matches.

### Cerberus

[Cerberus](https://www.cl.cam.ac.uk/~pes20/cerberus/) is an executable semantics of C11 that reports undefined behaviour. [cerberus.py](../tests/cerberus.py) runs the same calls in the model and in Cerberus (5062197, memory model PNVI-ae-udi with strict pointer arithmetic). Wherever the model gives a result, Cerberus must give the same value and the same bytes (compared by one 64-bit hash per 256), must leave undefined the first and last byte of each stretch that the model leaves undefined, and must report nothing undefined. The rule holds for every call ([record](results/c-cerberus.txt)). Since the model reads the files of Gen/Text and Cerberus reads those of `code/c` as clang's preprocessor emits them, the test also covers the changes that [expand.py](../tools/expand.py) makes. In the table, a call is *stricter* if the model gives no result and Cerberus has reported nothing undefined, and *overflow* counts edits that make a portable routine overflow.

| calls | outcome |
|---|---|
| the 63 functions of each assembly target, also with failing samplers | 2,496 equal |
| the 63 functions of the portable target with its routines, once for each return value, also with failing samplers | 166 equal |
| the 71 routines of the portable target, on arguments taken from such calls | 934 equal |
| the functions of `api.c` for both architectures and of `sha3.c`, for each target and for values of `cpu` that name none | 1,674 equal |
| [random functions](../tests/fuzz.py) | 7,570 equal, 1,658 refused by both, 24 stricter; the parser rejects 916 of the 4,000 functions |
| the code with one edit | 225 equal, 160 refused by both, 31 stricter, 17 overflow; 4 are stuck in the model and do not end in Cerberus within ten minutes |
| [104 undefined functions and 10 defined ones](../tests/undefined.txt) | 62 refused by both, 9 stricter, 32 rejected by the parser, 1 stuck in the model and without an answer from Cerberus; 10 equal |

The model is stricter on pointers that leave a member or a row of an array, on the use of undefined values, on null or dangling pointers that are copied or passed with length zero, and on calls that do not match a routine's signature. As a control, 37 faults are placed singly in the semantics and the parser. Under the random or the undefined functions, each of them shows as a difference from Cerberus.

Cerberus runs no assembly, so calls of assembly routines, and the calls out of `api.c`, are replayed with the results of the model's run. Cerberus prints the routine, its integer arguments and the bytes of its inputs, which must match those of the model's call, and checks that each buffer is aligned and lies within an object. A pointer argument is compared as a place in the caller's buffers or as a distance from an earlier argument in the same object, and otherwise only through the bytes that pass through it.

The text and the tool are adapted as follows.

- Empty `asm` statements, attributes and unused declarations are removed. The files of the portable target are joined into one text, with the headers supplied by the model.
- `memcpy`, `memmove`, `memset` and `__builtin_ctzll` are short functions over those of Cerberus that add our overlap check; `__builtin_alloca` is `malloc`.
- [cerberus.sh](../tests/cerberus.sh) gives `size_t` the rank of `unsigned long` and, to save time and memory, patches Cerberus to index dead objects, drop their bytes and keep no trace.

In this setting Cerberus follows one order of evaluation, takes either branch of an `if` on an undefined value, does not check effective types or `restrict`, and has no leakage trace; signed integers do not wrap under it. In these calls the code does not overflow. Edits that make a portable routine overflow, which clang's sanitizer confirms, are counted separately.
