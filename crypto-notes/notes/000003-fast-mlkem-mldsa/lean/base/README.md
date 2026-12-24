# The model of C

This directory contains an operational semantics for a subset of C with a leakage model, a parser that translates C text into it, and proof rules and tactics for it. It is adapted from the model in [note 000002](../../../000002-fast-p521-p384/proofs/NistP), on P-384 and P-521, with the [differences](#differences-from-note-000002) listed below. [../models](../models/README.md) describes how this model and the processor model of [note 000015](../../../000015-processor-model) are tested on this library.

We wrote the semantics ourselves because the claims need a definition in Lean, with a leakage trace and with external functions described by contracts. The established semantics of C are written for other systems, Cerberus in Lem and OCaml and CompCert's Clight in Rocq. The parser and the semantics are [tested](../models/README.md#cerberus) against Cerberus as the reference.

## Trusted files

The [claims about our ML-KEM, ML-DSA and SHA-3 library](../../SOUNDNESS.md#claims) depend on the files listed below, 1,941 lines in total. They are the files that [Challenge.lean](../Challenge.lean) imports from this directory, plus the headers the parser reads, less the compiled parser in `Edge/{Cpp,ReadC,Switches,Include}`, whose results are [proved](#c-model) to be those of its copy in `Read/`, a form that the kernel runs. The parser is trusted to read the text as the compiler does.

| files in `NistP/` | content |
|---|---|
| `Edge/Core` | syntax, memory model and operations of C |
| `Read/Copy/`, `Read/{Basic,Out}` | lexer and parser, over strings, arrays and tables that a kernel can run |
| `Read/Text`, `Edge/{System,Texts}`, `Edge/include/` | files as strings, system headers |

None of the other files is trusted. They are the compiled C parser, checkers with their soundness proofs, searches for certificates, and tactics.

### Differences from note 000002

- *Semantics.* Objects carry an extra field, in which external functions may record earlier calls, and addresses and integers cannot be converted into one another. The semantics without a step bound is defined as a relation in [TCB/Big.lean](../TCB/Big.lean); note 000002 defines a least fixed point in `Edge/Core`.
- *Parser.* It takes its input from clang's preprocessor, while the parser of note 000002 includes its own preprocessor. It accepts casts between pointers to structures that contain no pointers, unless the cast raises the alignment; it also restricts narrow integers at the boundary of a file.

## C model

The parser translates preprocessed C for LP64 little-endian targets into a small imperative language that makes all conversions, widths, sizes and offsets explicit. `Edge/Core` defines the operations and a step-bounded interpreter. The claims are stated with the big-step relation of [TCB/Big.lean](../TCB/Big.lean), which is built from the same operations but is not limited in the number of steps.

Memory is made up of objects, each a block of bytes, and a pointer carries the bounds of the object or member array it was derived from. The null pointer is the only conversion between pointers and integers. Local scalar variables whose address is not taken lie outside memory. Allocation never fails.

Because undefined behaviour is left without semantics, a theorem that a call terminates excludes out-of-bounds or misaligned accesses, loads of uninitialised bytes, signed overflow, division by zero, out-of-range shifts, overlapping `memcpy`, and the use of dangling pointers. There are three qualifications to this.

- The model ignores effective types. For types that contain no pointers, the parser accepts conversions to byte or `void` pointers and casts between pointers to structures that do not raise the alignment, and it rejects any other change of pointer type except adding `const`.
- `restrict` is [removed](../tools/expand.py) before the text is parsed; as a result its conditions are not checked.
- The C files containing portable versions of the assembly routines are [interpreted](../TCB/Link.lean) with wrapping semantics for signed overflow, as `-fwrapv` selects. Division overflow remains undefined.

The model follows gcc and clang in the choices the standard leaves to the implementation: conversion to a signed type is reduction modulo 2ⁿ, the right shift of a negative number is arithmetic, and structures are laid out with natural alignment. The parser rejects plain `char`, mutable static objects, initialisers of local objects that have padding, and text whose result could depend on an unspecified order of evaluation. `memcpy`, `memmove`, `memset`, `__builtin_alloca` and `__builtin_ctzll` are built-in operations of the language. An `asm` statement must be empty and changes nothing; its effect as an optimisation barrier is thus not modelled.

A caller leaves the upper bits of a narrow argument unspecified, so the parser rejects integers narrower than 64 bits as parameters of exported functions and in the prototypes of called external functions other than `memcmp`. Parser options set in [Gen/Text](../Gen/Text) accept the parameters `domain` (the first byte of ML-DSA's M′) and `cpu` (the target to run), which the claims bound by 2³², as well as the calls out of `api.c`.

An external function is any partial function of its name, its arguments and the memory, subject only to the hypotheses of a theorem. Every object has a field that no C operation reads or changes; it lets the results of external functions depend on earlier calls.

The parser has two forms. `Edge/{Cpp,ReadC}`, running as compiled code during elaboration, defines each program as a literal term. [copy.py](NistP/Read/copy.py) copies its text, with `Edge/Switches` and the five types of `Edge/Core` that hold strings, into `Read/Copy/`, where strings, arrays, hash tables and ranges are those of [Read/Basic.lean](NistP/Read/Basic.lean), built from numbers, lists and trees. Besides dropping the printing instances, the script makes seven edits, which it lists; one of them makes a loop that uses up its bound refuse the text. The claim `reading`, which the kernel checks by evaluation, states that the copy produces the stored term of each file's text. As the audit also compares each term with a fresh run of the compiled parser, the two kinds of strings, arrays and tables give the same program for all 17 files. [Read/Out.lean](NistP/Read/Out.lean) converts between the two kinds of strings.

### Leakage

A call's trace records branch directions (including those of `&&`, `||` and `?:`), the locations and sizes of memory accesses, both operands of divisions and remainders, shift counts, the results of comparisons, the operand of `ctz`, the sizes of new objects, and calls by name. A location consists of an object and an offset. All other arithmetic, including multiplication, leaks nothing.

A call to an external function also puts its arguments in the trace, together with further events determined by its name, its arguments and the memory. Each of the [two halves](../../SOUNDNESS.md#assembly-targets) of the claim on an assembly target fixes these events for each routine. In `Proved`, the half that replaces the Keccak permutation with an arbitrary function, they are the memory areas of its signature (the buffers and values in its contract), its public inputs and the leakage of its contract; in `Joined`, the half that treats C and assembly together, they consist of a number that stands in for the arguments and, along with the addresses, determines its trace on the machine.
