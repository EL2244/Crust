# Proofs

These Lean 4 proofs span the mathematics of [this note](../README.md) on P-384 and P-521 and its implementations, from the standards in Lean to the instructions of the assembly. The implementations are the [C and Rust implementations](../code/small/README.md), which use one shared assembly, and the [Go implementation](../go/README.md). The shared assembly is a [bytecode interpreter](../code/small/MACHINE.md) with a *backend* for each kind of multiplier, and with [routines](../code/small/MACHINE.md#routines) that run a whole scalar multiplication on some cores.

The proofs on assembly show, for the calls and builds named below, that a call returns the specified result and is memory-safe. On keys and nonces, they also show that the call has the same trace of instructions and addresses for all values of those keys and nonces (constant time in the model) and, except in Go, that the call clears the registers and memory listed in its statement. The proofs on C, Rust and Go stop at the source code, or at LLVM IR for part of the C and Rust implementations. The machine code that compilers produce is only tested.

The theorems on assembly are stated in the model of x86-64 and AArch64 given in [note 000015](../../000015-processor-model/README.md), and this model includes the vector extensions. The model is a set of definitions; it is not a theorem. It is backed by tests against processors and by a proof that it refines patched versions of two public Sail models, sail-arm and sail-x86, on the encodings that its decoders read. [The folder `sail`](sail/README.md) transfers the results for our assembly to those models. Neither step extends to timing or to [some state](sail/README.md#what-is-not-proved), so the constant-time claims are stated only in the model.

All theorems on the C, Rust and Go implementations are checked by Lean's kernel, which assumes only its three standard axioms. Other programs bring the code into the statements. Compiled Lean code [parses](#method) the C and LLVM IR of the C and Rust implementations, and the text named by the theorems on a routine by itself. Charon and Aeneas translate the crate of the Rust implementation, and Go's tools and two printers of ours read the Go code.

In *compiled evaluation*, `native_decide` has compiled code perform a check, and Lean's compiler is trusted. Five [headline theorems](#where-to-start) (theorems marked `STATUS:`) depend on it, and none of them is about an implementation. Three of them concern the exact step count of the inversion for 384 bits, and the other two run models or a definition of timing on sample inputs. No proof uses `sorry`. The record of `sail` comes from [two builds](sail/README.md#checking), and one of them cuts proofs out of copies of modules that the other proves. [SOUNDNESS.md](../SOUNDNESS.md) gives each claim and the conditions it holds under, and [chapter 14](../writeup/14-assurance.md) sets out the method.

## What is proved

Two terms recur in the rows on C and Rust. A *stand-in* is a function used in place of each call of the assembly. A [listed case](../SOUNDNESS.md#c-and-rust-as-text-or-ir) on text or IR fixes compiler switches, target, digest length, processor features and alignment.

| subject | proved | not proved | checked by |
|---|---|---|---|
| [mathematics](../SOUNDNESS.md#mathematics) | the curves and their orders, 659 formulas with their costs, lower bounds, recodings and exceptional scalars, step counts of the constant-time inversion by divsteps | arguments by hand and computer searches, which the chapters mark as such | Lean's kernel; the compiler is trusted for the exact step count for 384 bits and for one run of models on sample inputs |
| [C and Rust](../SOUNDNESS.md#c-and-rust-implementations), their shared assembly | each run that a main call (key generation, ECDH, signing, verification) makes, on all thirteen backends in one ELF build for each architecture and for listed values of the [public settings](../code/small/MACHINE.md#assembly-interface): result, memory and calling convention; on keys and nonces, a single trace and clearing; on a digest, a single trace | other builds; [limits](../SOUNDNESS.md#limits-for-the-c-and-rust-implementations) | Lean's kernel |
| its [routines](NistP/Routines/README.md) | each of the sixteen by itself, for scalars from 1 to n − 1 and finite points in canonical coordinates, and with the result apart from the inputs: the multiple and the memory. The fourteen on secrets: also the calling convention and a single trace. The two routines in floating point, whose inputs are public: only zeros and normal numbers occur. For every set of routines that [`fastp_init`](../code/small/C.md#choosing-the-backend) can choose, the runs that call them meet the claims above | clearing, which is the interpreter's; values of MXCSR and of the mask register K0 that are not listed | Lean's kernel |
| its [further calls](../code/small/C.md#further-calls) and [other methods](../code/small/C.md#other-methods-and-layouts) | their programs meet specifications on numbers and points (on all [backends](../code/small/MACHINE.md#backends)), and in C the specifications of the further calls, except those of stored multiples and batches, are tied to SEC 1. Runs on the assembly: for the further calls on every backend except mulx on P-521, for the methods on AArch64 (on neon and words, for the text with its SVE instructions replaced by traps), and for other layouts on ifma. Results in C: mostly with a stand-in, partly for all processor features and partly in [listed cases](NistP/Small/README.md#state). Results in Rust: on the translation and for all inputs; for the further calls, under other layouts and under a method on x86-64, the contract of the assembly is left as a premise | the [stricter statements](NistP/Machine/README.md#the-stricter-statements); timing outside listed cases; on AArch64, the claims about the frame and the return address; batches in C; runs of the further calls on mulx for P-521 and runs under a method on x86-64; a method combined with a layout. Under a method, in C: all calls except ECDH and `fastp_init_with`, and the backends avx2, ifma128, sve, words and mulx on P-521. Under another layout: the further calls and, in C and on the assembly, verification, ECDH without stored tables, tables for keys, the backends other than ifma, neon and portable, and the runs on neon | Lean's kernel |
| Rust implementation | results for all inputs, on the translation by Aeneas and under [listed premises](NistP/Small/Aeneas/README.md). Timing and clearing on LLVM IR: around the assembly, with a stand-in, for calls that return and digests of up to 72 bytes ([values taken as known](../SOUNDNESS.md#timing-and-clearing-in-c-and-rust)), and in listed cases inside the portable [bytecode interpreter](../code/small/MACHINE.md), which does the work on secrets without assembly | compiled code; timing and clearing in other cases; on the translation, CPU feature detection, formatting and `store_bypass` | Lean's kernel |
| C implementation | on the text or on LLVM IR. Results over the assembly: with a stand-in, for all processor features, digest lengths and alignments (`fastp_init` with routines at one alignment), under one compiler's switches and with the output not overlapping the inputs; over the processor model, in listed cases. Timing and clearing: with a stand-in and the output apart, for calls that return and digests of up to 72 bytes ([values taken as known](../SOUNDNESS.md#timing-and-clearing-in-c-and-rust)). The portable C: mostly in listed cases | compiled code; other cases; [parts of the portable C](../SOUNDNESS.md#limits-for-the-c-and-rust-implementations) | Lean's kernel |
| [Go implementation](../SOUNDNESS.md#go-implementation) | assembly routines as they are linked (except two that identify the processor core), on listed arguments; its Go code on machine words. Most exported functions, in the default Linux build outside FIPS mode and for digests of up to 128 bytes, with verification up to its fallback to the standard library and key generation within [three draws](../SOUNDNESS.md#t8-step-bounds-fuel). Results are joined across the [layers of the proof](NistP/GoSmall/README.md#four-layers-and-their-join), and timing is proved layer by layer | compiled Go; one trace for a whole call; [some calls](../SOUNDNESS.md#limits-for-the-go-implementation) | Lean's kernel |
| [example Schnorr scheme](../examples/schnorr/SPEC.md) | two security bounds on its specification, with a random oracle; its SHAKE256 in C, on the text, under [named switches](NistP/Edge/README.md#shake256) | timing; the rest of its C, which is tested | Lean's kernel |
| [our assembly on Sail's models](sail/README.md) | on the shared assembly of C and Rust (all backends, with routines, the further calls except on mulx for P-521 and, on AArch64, other methods) and on Go's assembly (except one loop of zero stores): results, saved registers, accesses and most clearing hold for Sail's run on the machine code | timing; on AArch64, the bits above 128 and, except in one setting, the claim [that authentication reverses the signing of return addresses](sail/README.md#signed-return-addresses); other layouts; the layers above the assembly | Lean's kernel, in [two builds](sail/README.md#checking) joined by hashes that compiled code compares; the second build uses modules whose proofs were cut out or left to compiled evaluation |

Theorems about results link one layer of the proof to the next in the Go implementation, in the translated crate of the Rust implementation and, in listed cases, in the C implementation. The argument trusts that real calls are among the runs that these theorems admit, and that the remaining stand-ins do what the assembly does (trusted item [T11](../SOUNDNESS.md#t11-interfaces-in-the-c-and-rust-implementations)). For the Go implementation it trusts that its stand-ins are faithful and, for timing, that a table correctly ties the layers together ([T12](../SOUNDNESS.md#t12-interface-between-layers-in-the-go-implementation)). The theorems say nothing about the security of ECDH or ECDSA as schemes.

## What we wrote and what we took

| part | origin | standing |
|---|---|---|
| Lean's kernel, Mathlib (the group of points) | others' | trusted; the separate checks of the C, Rust and Go implementations add [three other kernels](tools-machine/second/README.md#the-c-rust-and-go-implementations), and [`REPLAY.txt`](REPLAY.txt) records what each has accepted |
| clauses of SEC 1, FIPS 186-5, SP 800-186, SP 800-56A, RFC 2104, RFC 6979, X.690, FIPS 180-4, FIPS 198-1 and FIPS 202 as definitions | ours, from [note 000014](../../000014-standards/README.md), through [these terms](NistP/Protocol/Standards/README.md) | trusted to mean the clauses |
| the specification on bytes | ours | for points, ECDH, ECDSA, nonces and hashes tied to those definitions by theorems; evaluated on about 15,400 test vectors |
| processor model and its observer, which records what timing is assumed to depend on; parsers of assembly; statements on calls | ours, from [note 000015](../../000015-processor-model/README.md) | trusted; tested and in part proved against Sail, except for the observer |
| symbolic executor (note 000015); checkers for arithmetic, formulas and [layouts](../writeup/06-exceptions.md#the-layout-checker) (the arrangement of digits, tables and additions in a scalar multiplication) | ours | proved sound |
| semantics and parsers of C and LLVM IR; semantics of Go on go/types and go/ssa | ours, on Go's own front end | trusted; [tested](../SOUNDNESS.md#t7-parsers-of-c-llvm-ir-and-go) ([Go](NistP/GoSmall/README.md#tests-of-the-interpreter-and-the-parsers)) |
| translation of the Rust implementation's crate | [Charon and Aeneas](tools-aeneas/README.md), with a change of six lines, Aeneas's Lean library as we ported it and a few models of ours | trusted; run against compiled code with whole calls on the portable interpreter only and, under another method or layout, with one round of the main calls for each |
| sail-arm, sail-x86, Sail's translation to Lean | others', with [patches](../../000015-processor-model/lean/sail/README.md#what-is-trusted) | trusted where claims are carried over |
| generators of code and of proofs, schedulers, searches for certificates (lists of steps that a checker replays) | ours | not trusted, except where their output [stands in a statement](#tools) |

[Related work](../writeup/14-assurance.md#related-work) proves such code in other ways. The proofs here form one chain, from assembly text up to the group, for code using IFMA, byte shuffles, exact double-precision arithmetic and incomplete formulas.

## The processor models

[The model](../../000015-processor-model/README.md#what-the-model-is) gives a meaning to a list of instruction forms. Our code draws them from BMI, ADX, AVX2, FMA and AVX-512 with IFMA and VBMI2 on x86-64, along with mask registers and MXCSR, and from the integer, NEON and SVE2 instructions on AArch64, along with DIT and the barriers. The definitions take [2,090 lines, and 1,310 more for AArch64](TRUSTED.txt). The two architectures share a small representation of instructions and an *observer*, a list of [rules](../../000015-processor-model/README.md#the-rules) that name what timing is assumed to depend on, so the symbolic executor and the arithmetic checker are proved sound once for both. All our statements in the model are for the standard observer. Forms that are not listed have no meaning, and no property of code that runs one can be proved. [`NistP/Machine`](NistP/Machine/README.md) describes what this note adds and where the model's choices affect our code.

- *On hardware.* Individual instructions and entire calls are executed on hardware, and each step is compared to the model: [form by form](../../000015-processor-model/README.md#what-is-tested) in note 000015, and here [on linked code](tools-linked/README.md) of the C implementation and of Go, across seven x86-64 and three Neoverse cores, with each core running only the forms it supports. Above 128 bits, SVE2 has been exercised only under qemu.
- *Against Sail.* For each encoding that the decoders of note 000015 read, it is [proved](../../000015-processor-model/lean/sail/README.md#what-is-proved) that whenever the model steps, sail-x86 or sail-arm steps on the bytes to a related state. This holds for some choice of the values that the model leaves unspecified and, on AArch64, on the low 128 bits of vector registers. It assumes pages that allow the access, a processor that has the instruction, user mode on one core without interrupts and faults, and [further conditions on the system](../../000015-processor-model/lean/sail/README.md#assumptions). sail-arm is a translation of Arm's specification, and sail-x86 is independent of the vendors. Both are patched: some of the patches correct semantics, and others fill in sail-x86's memory, MXCSR and arithmetic on doubles. The proofs [here](sail/README.md#what-is-proved) tie the text of the shared assembly and of Go's proved assembly routines to their bytes, and restate the results of calls for Sail's run.
- *Outside both checks.* It is [an assumption](../SOUNDNESS.md#a3-equal-traces-take-equal-time) that the observer captures everything on which timing depends, and [chapter 13](../writeup/13-constant-time.md) sets out ways in which real cores depart from it. Tests on processors are the only evidence for the forms that we use whose meaning sail-x86 takes from a patch (`vpshufb` under a mask, the fused product of doubles).

## Method

Most proofs about code work by reflection. Lean parses the code's text, or receives Go source already parsed by Go's tools, and hands the result to a *checker*, a Lean function that comes with a soundness theorem saying that anything it accepts is true. Searching is left to untrusted programs, which emit *certificates* for the checker to replay. Composing a handful of these checkers takes the argument from instructions all the way to the group law. Most proofs that target Aeneas's translation, and some that target C and Go, such as the proofs of SHAKE256 in the example Schnorr scheme and of Go's DER code, instead step through the code with tactics.

Some compiled Lean code is trusted all the same. In the proofs of the C, Rust and Go implementations it elaborates the statements and splits assembly text into lines for Lean's kernel. In the proofs for the C and Rust implementations it also computes the values below, to which the statements refer by name:

- programs parsed from C and LLVM IR, with their drivers (the surrounding code that represents the caller); the IR is the output of clang and rustc after inlining and a handful of simplifying passes;
- some lists of cases;
- the words that storage holds in the theorems on decompression for every count, the lines of the stubs under the stricter statements, the words of the further programs in the theorems on the crate's IR, and the dumps of other layouts for the portable C.

The other programs and tables that the code writes to files (*dumps*) are broken into words by compiled code and then read in Lean's kernel. The theorems on a routine by itself name a text; a script cuts this text out of the assembly, and compiled code parses it. A checker then finds its instructions and data in the text that Lean's kernel reads, so that the theorems on calls do not depend on that parse.

## Where to start

| topic | page |
|---|---|
| the claims, what they assume and trust, and which definitions to read | [SOUNDNESS.md](../SOUNDNESS.md) |
| what is claimed of a function in assembly | [the statement](NistP/Machine/README.md#the-statement-about-a-function), in five points; the routines on secrets, [with each call written out](NistP/Small/Routine/Stated.lean) |
| the main theorems | [a selection](HIGHLIGHTS.md) |
| all theorems | [the list of theorems](THEOREMS.md) and its pages under `theorems/` |
| the statements outside `Small` and `GoSmall` that stand over `partial` definitions and `while` loops | [`BASIS.txt`](BASIS.txt) |
| line counts of the trusted model, parsers and macros (scope below) | [`TRUSTED.txt`](TRUSTED.txt) |
| the statements on the C and Rust implementations and on Go, with our definitions under them (scope below) | [`Small/statements.txt`](NistP/Small/statements.txt) (continued in `statements-2.txt` and so on), [`GoSmall/statements.txt`](NistP/GoSmall/statements.txt) |

The list of theorems gathers the *headline theorems*, which are the theorems whose docstring begins with `STATUS:`. A script extracts the list from a build and shows each theorem with its docstring (a statement of the theorem in words) and the axioms it depends on; its first page gives the counts. The rows are in the same order as in the source file, and a short row can continue the statement of the row above it; a short row that opens a module continues the rows of its family instead (in `Small/Steady`, `…Peer` and `…Sign` continue `…x0` to `…x7`, listed after them). Where theorems of a family share a docstring, each states only the case (count, digest length, stamp or call) that its name gives. A row of `Small.Across` that reads "as `Clang.…`" or "as `Init.…`" has the form of those families, which do not have a theorem of that name for every `cpu`.

In the refusals on LLVM IR, "change nothing" is said of the curve, the key or peer and the output, not of the work area or the other inputs. A theorem tagged *standard* depends only on Lean's three usual axioms. In a theorem tagged *compiler*, some check was evaluated by compiled code (`native_decide`), which brings Lean's compiler into the trusted base. If step bounds (limits where a definition gives up), `partial` definitions or values that compiled code wrote out sit under a statement, they are missing from its axioms, but [the trusted list](../SOUNDNESS.md#trusted-base) names them. In the docstrings under `NistP/Routines`, `@name` denotes the position of the comment `#@ cut name` in the text of a routine, while in statements on LLVM IR it names a function.

For Go, `TRUSTED.txt` also counts statements, drivers and scripts. From the files that belong only to the C and Rust implementations, it counts only the IR parser, the reader of dumps, the code that writes out parsed programs, the statements on the routines and the models for the crate of the Rust implementation. The two files of statements omit the translation, the programs that are read, and whatever is reached only from the lemmas in each folder's `basis.txt`. Statements that tie a program to its text, and one lemma on certificates of an inversion (`Lag.long_of`), appear in them cut or by hash only.

## Layout

The proofs form one Lean project that depends on Mathlib, on the Lean library of Aeneas and on packages of two notes, which must be located next to this one: [`Isa`](../../000015-processor-model/lean) of note 000015, and the [definitions](../../000014-standards/lean) and [theorems](../../000014-standards/theorems) of note 000014. Its modules are under `NistP`, and the translated crate of the Rust implementation is under `Fastp`. Most modules under `NistP/Small`, `NistP/GoSmall` and `NistP/Routines` are written by generators, one for each case. They are stored in the archives in `generated/`, except for [the modules that the pages link and those with statements that others use](tools-machine/plain.txt). Running `python3 tools-machine/modules.py unpack` unpacks them, and the checks below do the unpacking themselves. The proofs against Sail belong to a separate project, [`sail`](sail/README.md), which has its own check.

### Mathematics

The specification is in the first two directories. Twelve modules of `Protocol` (`Rare*`, `Undecided*`, `Vartime*`) import [models of variable-time sums](NistP/Cores/README.md#models) and use them to state what such code decides and how rarely it fails to decide. Two modules of `Field` import the model of double-precision arithmetic. No other module in these six directories imports anything from the later sections.

| directory | content |
|---|---|
| `NistP/Spec` | the curves: parameters, primality of p and n, the group of points (Mathlib's) and its order, the twists, a computable model, checkers for tables of multiples |
| `NistP/Protocol` | encodings, ECDH, ECDSA, specifications on byte strings and [their tie to the standards](NistP/Protocol/Standards/README.md), variable-time checks, the example Schnorr scheme, batches |

The remaining four directories correspond to the chapters of the note.

| directory | content |
|---|---|
| `NistP/Formulas` | one generated file for each formula of [the formula catalogue](../formulas); by hand: points over a common denominator, [levels](../writeup/03-addition.md#levels-and-trees) of any width, lower bounds on multiplications, reductions and rounds of independent multiplications ([overview](../formulas/catalogue/doubling/LOWER-BOUNDS.md)) |
| `NistP/Scalar` | recodings, windows, combs, the additions that can be exceptional, and the layout checker ([format](tools-schedule/SCHEDULE.md)) |
| `NistP/Inversion` | divsteps: step counts ([searches](tools-divstep/README.md)), steps on words, the inverse, the Legendre symbol; three models of a whole inversion on words (`portableInverse`, `AsmInv`, `LanesInv`) that underlie no implementation |
| `NistP/Field` | limbs, reductions, bounds, multiplication in double-precision floating point, addition chains |

### Models and checkers

The code is given its meaning in four ways. The processor model defines the semantics of assembly. C, LLVM IR and Go's code on words are translated into one small language. The top layer of the Go implementation has a separate semantics, defined on the form produced by go/ssa, and the crate of the Rust implementation has another, given by its Aeneas translation. The checkers work on each of these semantics. On the Aeneas translation they handle only the bytecode programs for [the interpreter of the C and Rust implementations](../SOUNDNESS.md#c-and-rust-implementations): those that the crate writes, and those that its portable interpreter runs.

| directory | content |
|---|---|
| [`Isa`](../../000015-processor-model/README.md#what-the-model-is), in note 000015 | the processor model, parsers of assembly, the symbolic executor, the statements on calls, the core of evaluation in Lean's kernel |
| [`NistP/Machine`](NistP/Machine/README.md) | what this note adds: the stricter statements on x86-64 with their checkers, and copies of the instruction parsers for Lean's kernel |
| [`sail`](sail/README.md) | a separate project with a separate check: the results of the assembly calls hold for the runs of sail-x86 and sail-arm on the machine code |
| [`NistP/Edge`](NistP/Edge/README.md) | a small language with a semantics, into which C, LLVM's IR and Go's code on words are translated; the theorems on SHAKE256 in the example Schnorr scheme |
| [`NistP/Word`](NistP/Cores/README.md#word), `NistP/Arith`, [`NistP/OverScript`](NistP/OverScript/README.md) | checkers for functions on words, for arithmetic modulo p and n and in double-precision floating point, and for points over common denominators |
| `NistP/Kernel`, with `Isa/Kernel` | evaluation in Lean's kernel (below) |

`Kernel` provides tactics that split a long evaluation into pieces, which compiled code finds and Lean's kernel checks one by one, and versions of the checkers adapted to this. It also has the trusted code (`Written`, `Quote`) that writes out parsed programs for the statements concerning the C and Rust implementations, and a command (`Generalise`) that restates theorems on the translation of the Rust implementation's crate with five of its six opaque constants made into variables. The proofs of the three implementations use these directories, and the proofs for the routines use them through [a script](tools-kernel/README.md) that rewrites generated modules.

### Our implementations

In these directories the checkers are run on the files of each implementation.

| implementation | directory | theorems about |
|---|---|---|
| [C and Rust](../code/small) | [`NistP/Small`](NistP/Small/README.md) | their bytecode programs, each call of their shared assembly with each routine inserted at its place, the C code as text and as LLVM IR, and the Rust code as LLVM IR and [in Aeneas's translation](NistP/Small/Aeneas/README.md) |
| | [`NistP/Routines`](NistP/Routines/README.md) | each routine by itself, by certificates |
| | `Fastp` | that translation of the crate, written by [Charon and Aeneas](tools-aeneas/README.md), a table (`Steps`) that a script copies from the crate, and our hand-written models of what it leaves out, inside the crate and in `core`, with six opaque constants, the assembly and detection among them ([list](NistP/Small/Aeneas/README.md#what-is-trusted)) |
| C, Rust and Go | `NistP/SmallBase` | shared: combs on lists and points, trees of additions; specific to the C and Rust implementations: windows and chains of the other methods, the expected trees of conditions and results with which a checker compares the code, numbers in words |
| [Go](../go) | [`NistP/GoSmall`](NistP/GoSmall/README.md) | its assembly as linked, its Go in the forms that go/types and go/ssa give it |

The remaining directories provide what these proofs share, and models of methods that the chapters cite. They are described on [one page](NistP/Cores/README.md).

| directory | content |
|---|---|
| [`NistP/Models`](NistP/Cores/README.md#models) | models of scalar multiplications as computations in the field, proved to return the multiple, and [a checker](NistP/Models/Link/README.md) for the steps read from a routine ([generators](tools-models/README.md)) |
| [`NistP/Cert`](NistP/Cores/README.md#cert), [`NistP/Cores`](NistP/Cores/README.md#cores) | specifications, checkers and lemmas for arithmetic on limbs, inversions, tables, digits and lookups, and for joining the parts of a routine |
| [`NistP/Entries`](NistP/Cores/README.md#entries) | what a scalar multiplication promises, witnesses that the premises of a call can be met, and faulty functions that the checkers refuse |
| [`NistP/Vartime`](NistP/Cores/README.md#vartime) | recoding and lattice reduction of public scalars |

## Build

    bash tools-aeneas/library.sh
    lake exe cache get
    bash tools-machine/verify.sh

The first command downloads Aeneas's Lean library at a pinned commit and [ports it](tools-aeneas/README.md) to the Lean version we use. Every Lake target requires it. The tools to install are listed in [REQUIREMENTS.md](../REQUIREMENTS.md). For the cost, and for smaller checks, see [Running the checks](../SOUNDNESS.md#running-the-checks). When a module fails to build, because memory runs out for example, `verify.sh` retries that module in isolation for up to three passes, and `verify.sh rebuild` resumes the run. The full run leaves out [`sail`](sail/README.md#checking) and consists of seven stages:

| stage | what it does |
|---|---|
| `match` | uses `../code/small` and `../go` to write again the texts, dumps and IR that the proofs read, and checks that they are unchanged; it needs AVX-512 IFMA. It leaves to `NistP/Small/check.sh` the writing and comparing of `A64/inline.S`, the files `head*.txt`, `Rust/tuned-*.txt` and `Layouts/stamp-*.txt`, and the texts cut out for the routines other than the three with IFMA on P-521 |
| `build` | unpacks the generated modules from `generated/` and the contracts, [word functions](tools-machine/STAGES.md) and certificates of the routines from `generated.tar.xz` and builds the project and what it imports of other notes from scratch on the downloaded Mathlib |
| `replay` | replays in Lean's kernel the project's modules and the modules of other notes that they import (Mathlib's modules and the compiled evaluations are not replayed) |
| `aeneas` | checks that `Fastp/Types.lean` and `Funs.lean` are the translation of the Rust implementation's crate in `../code/small` and that `Steps.lean` is the table that `steps.py` copies from it ([tools](tools-aeneas/README.md)), and replays `Fastp` and the modules of Aeneas's library that the proofs import; needs x86-64 Linux |
| `audit` | audits the build, together with the modules of other notes that it imports. For the C, Rust and Go implementations it does so by scanning the Lean sources and by the stage `report` of the two scripts [below](#parts), which checks what their theorems depend on. It rereads the texts that the other modules name, compares those in C with what gcc and clang read, and writes `THEOREMS.md`, `theorems/`, `HIGHLIGHTS.md`, `BASIS.txt` and `TRUSTED.txt` |
| `vectors` | runs the test vectors, [published and generated](../code/small/testdata/README.md), and [further edge cases](../vectors/README.md) on the specification |
| `verdict` | compares what each stage recorded |

Different machines can run the stages, provided the toolchain is at the same path on each. `build I N` and `replay I N` each handle the I-th of N parts. A module built twice can differ in its bytes, so once the parts are copied together, `rebuild` recompiles everything that depends on them. The final stage compares hashes. It needs, on one machine, `.lake/record`, `.lake/match`, `.lake/aeneas`, the unpacked archives, and the build of `Fastp` and Aeneas's library on which `aeneas` ran. Where one disk does not hold the build, `part I N` does the I-th share of the report on `NistP/Small`, and in that case `audit` needs `.lake/basis.I.json`, `.lake/again.I` and the records of all parts. `AUDIT_PARTS` shares the audit (not the two reports) out among processes of about 8 GiB each.

### Parts

The proofs of the C, Rust and Go implementations can also be checked independently, with `bash NistP/Small/check.sh` and `bash NistP/GoSmall/check.sh`. Each script:

- rereads the code (all of it except `Fastp`, which the `aeneas` stage checks) and builds its modules from scratch;
- reports the axioms and definitions behind the headline theorems (`scripts/basis.py`);
- replays those modules, and the modules of `NistP` and of other notes that they import, in Lean's kernel and two others, and checks the headline theorems in [a fourth](tools-machine/second/README.md);
- runs injected faults, which must be refused.

Both need a core with AVX-512 IFMA, and their replay needs further tools ([requirements](../REQUIREMENTS.md)). A script stops at the first stage that fails, even one in which a kernel [gives no verdict](tools-machine/second/README.md#the-c-rust-and-go-implementations), and the later stages then have to be run by name.

To build just the mathematics, run `lake build` of `NistP.Formulas.All` and the modules under `Spec`, `Protocol`, `Scalar`, `Inversion` and `Field`.

### Optional runs

Three optional runs are provided to reduce the trust in Lean's kernel or compiler ([scope of each](../SOUNDNESS.md#reducing-trust-in-lean)); no pass is recorded for any of them:

- a replay in [two other kernels](tools-machine/second/README.md) (`verify.sh second`);
- the headline theorems in `NistP/Small` and `NistP/GoSmall`, and everything below them, in [a further kernel](tools-machine/second/README.md) (`verify.sh third`, after `audit`);
- re-evaluation of the compiled evaluations [by two other programs](tools-eval/README.md) (`verify.sh again`).

### After a change

Lake does not see changes to the assembly, C, Rust, IR, dump or certificate files that modules read. If any of them is edited, run `python3 tools-machine/fresh.py` and only then `lake build`, as `verify.sh` does.

The modules read the C, Rust and Go implementations by way of generated files, and these must be rewritten first. Of this code, only the C of the C implementation, except `cpu.c`, is also read directly as text. The files for the C and Rust implementations come from `NistP/Small/check.sh read`. Those for the translation of the Rust implementation's crate come from `tools-aeneas/translate.sh ../code/small`, which has to run before it. Those for Go come from `NistP/GoSmall/check.sh go` and `lean`. The generators write more families of cases than are built, and `NistP/Small/omit.py` removes every family that `omitted.txt` lists. `check.sh read` also writes the certificates of the routines, which `tools-machine/certificates.sh pack` moves into `generated.tar.xz`; `tools-machine/modules.py pack --drop` writes the archives of generated modules anew.

## Tools

The programs in `tools` and `tools-*` make certificates, test the model on our code and translate the Rust implementation's crate. Lean checks the certificates, and the programs' output is [trusted](NistP/Machine/README.md#what-is-trusted) only when it is part of a statement, which is the case for the texts, dumps and IR taken from the code and for [the translation `Fastp`](../SOUNDNESS.md#t13-charon-and-aeneas).

`scripts` holds `theorems.py` and `highlights.py`, which write `THEOREMS.md` and `HIGHLIGHTS.md` (`theorems.py` also compares a hash of each statement with `statements.txt`), together with `Basis.lean` and `trusted.py` (for `BASIS.txt` and `TRUSTED.txt`) and `basis.py` with `basis.txt` (the report on the C, Rust and Go implementations, which lists axioms, statements, and the recursions and definitions of [T8](../SOUNDNESS.md#t8-step-bounds-fuel) and [T9](../SOUNDNESS.md#t9-definitions-that-lean-does-not-unfold)). The other files there are `basis_controls.py` (theorems that this report must refuse), `Again.lean.txt` (with which the stage `report` computes the written values again), `DumpFormulas.lean` (for `../formulas/tools/compare_lean.py`), `primecert.gp` (certificates of primality) and `lb`, which runs `lake build` quietly.

The executables under `tools` are not default targets. Once `certificates.sh unpack` has run, the first two lines below build them and add them to the path, which is where the `regen.sh` and control scripts expect to find them. The next four lines run controls (checks of the checkers, injected faults among them), which live outside the library and require a build. The last line needs only PARI/GP.

    lake build $(sed -n '/lean_exe/{n;s/name = "\(.*\)"/\1/p}' lakefile.toml)
    export PATH=$PWD/.lake/build/bin:$PATH
    lake env lean tools-divstep/size_controls.lean       # the tables of sizes
    lake lean tools-divstep/search_controls.lean         # the backward searches
    lake lean tools-machine/lanes_controls.lean          # the checker of look-ups in lanes
    bash tools-machine/controls.sh                       # faults injected into code, parsers and models; after a complete build and its audit
    gp -q scripts/primecert.gp < /dev/null               # the steps in NistP/Spec/Cert384.lean and Cert521.lean

`tools-divstep/tree_main.lean`, whose opening lines explain how to build it, runs the search from `Inversion/Tree.lean` as a program.
