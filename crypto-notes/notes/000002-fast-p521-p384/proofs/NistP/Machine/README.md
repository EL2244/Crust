# The processor model and statements about the assembly

The theorems on the assembly of [this note](../../../README.md), which concerns P-384 and P-521, are stated in [the processor model of note 000015](../../../../000015-processor-model/README.md), a single Lean model of x86-64 and AArch64 together with its parsers, an observer of timing and a symbolic executor that is proved sound. That note describes the model, [what it is proved against](../../../../000015-processor-model/lean/sail/README.md), [how it is tested](../../../../000015-processor-model/test/README.md) and [its limits](../../../../000015-processor-model/SOUNDNESS.md#limitations). Its modules are named `Isa` below. This page explains how the proofs of this note use these modules and what this directory adds for them: two stricter statements about calls together with their checkers, and copies of the parsers for Lean's kernel. Two other pages describe how the model applies to our [x86-64](X86/README.md) and [AArch64](A64/README.md) code.

Each step of the model yields an event, which records what an [observer](../../../writeup/14-assurance.md#the-correctness-statement) sees: the addresses and values on which timing is assumed to depend. Constant time is stated in terms of the *trace* of these events, for [the standard observer](../../../../000015-processor-model/README.md#the-rules). We assume that this observer sees everything on which timing depends. The model is single-threaded and has no interrupts or speculation.

Three groups of proofs are built on the model: [`../Small`](../Small/README.md) covers the calls of the assembly that the [C and Rust implementations](../../../code/small/README.md) share, [`../Routines`](../Routines/README.md) covers the [routines](../../../code/small/MACHINE.md#routines) in that assembly, each of which computes a whole [k]G or [k]P, and [`../GoSmall`](../GoSmall/README.md) covers the assembly routines of the [Go implementation](../../../go/README.md). [`sail`](../../sail/README.md) transfers results to two public models written in Sail.

## From text to points

Neither the assembly nor the programs that generate and schedule it are trusted. Lean parses the text of the files, and checkers whose soundness is itself proved in Lean then accept or reject it. The executor turns code into *word functions* (functions of 64-bit words), and the arithmetic checker shows that these remain within stated ranges and compute polynomial programs modulo p or n.

~~~
 .S text --parser--> program --executor--> word functions --arithmetic--> residues mod p --formulas--> points
          Isa.Text             Isa.Sym         Isa.IR         ../Arith        ../Formulas, ../Scalar, ../Models
~~~

| step | what is shown | where |
|---|---|---|
| parser, model | nothing; they are the definitions, and tests compare them with processors and assemblers | [note 000015](../../../../000015-processor-model/README.md#what-is-tested); for our code, [X86](X86/README.md#tests) and [A64](A64/README.md#tests) |
| symbolic executor | a piece of code terminates, accesses no memory outside the regions named in its *contract* (which also gives the state before and after it and the public inputs), reveals to an observer only addresses and the inputs named public, and computes a specified function of 64-bit words (`Valid`) | `Isa.Contract`, `Isa.Sym` |
| calling convention | the properties in the row above, for a whole function and for every placement of the stack and the buffers (`SysV`, `Aapcs`) | `Isa.Abi`, `Isa.A64.Abi` |
| placement | a contract that is valid for a piece of code is valid in a larger program that contains its instructions and data | `Isa.Reloc` |
| arithmetic | a word function stays within stated ranges and computes a polynomial program modulo p or n | `../Arith/Check.lean` |
| formulas | that program chains formulas taken from the [formula catalogue](../../../formulas/README.md) | `../Arith/SlpEquiv.lean` |
| linking | the ranges and field elements of consecutive pieces fit together | `../Arith/Net.lean`, `../Cores/Glue` for the routines; `../Small/Check/Net.lean` for the bytecode programs |
| bits | recodings, table lookups, bytes, comparisons, divsteps | `../Word`, `../Cert` |

## The statement about a function

In `SysV env p sig spec` ([`Isa/Abi.lean`](../../../../000015-processor-model/lean/Isa/Abi.lean)), `env` is the loaded code and the *signature* `sig` gives the entry, the buffers and the bytes of stack. The hypotheses are that the program `p` is loaded, that the constant data is in place, that the stack is aligned as at a call, that the stack and the buffers are disjoint (if `sig.alias` is set, an output may overlap an input in any way) and that MXCSR and the mask register K0 hold the values that the signature names, if it names any. Its conclusion is that, whatever else registers and memory contain, the call

* returns to its caller, leaving `rsp`, `rbx`, `rbp`, `r12` to `r15` and MXCSR as the System V convention prescribes, except for any that the signature names as lost;
* modifies nothing but its output buffers and `sig.stack` bytes of stack, and reads nothing beyond these, its inputs and constant data;
* satisfies `spec` as a relation between its inputs, status and outputs;
* executes a sequence of instructions, memory addresses and operands of variable-time instructions that depends on nothing but the stack pointer and the pointer arguments;
* if `sig.clears` is set, leaves the registers other than `rax`, and the stack, in a state determined by the registers and the stack at the call.

With `sig.clears`, MXCSR is also assumed to be below 2^16 at the call. The signatures of the routines in integers and of the [stubs](#the-stricter-statements) name no register as lost. Stack bytes are counted from below the return address. `SysV.two_runs` and `SysV.nothing_left` recast the last two items as comparisons between two calls. `Aapcs` is the counterpart for AArch64.

### Branches

Whether a branch is taken is not recorded in the sequence. The sequence determines it nonetheless for a call from outside the program, in which every instruction is at a distinct address and no other code is present, provided no conditional branch has the next instruction as its target (`ways_eq`, `SysV.same_ways` and `A64.Aapcs.same_ways` in [`Isa/ForksSound.lean`](../../../../000015-processor-model/lean/Isa/ForksSound.lean)). Such a branch leaves the same sequence either way. The x86-64 and AArch64 texts of the shared assembly (`../Small/X86/Forks.lean`, `../Small/A64/Forks.lean`), including their routines, and the Go implementation's assembly routines (`../GoSmall/Asm/Forks.lean`, `Slow.lean`) are shown to be free of such branches.

### Forms of the statement

The theorems use this statement, or variants of it, according to the kind of code. "Parts" are the five items of the list above.

| code | form |
|---|---|
| calls of the shared assembly on keys and nonces | a contract of the executor with the same five parts, in which the output may lie on the inputs and the sequence may also depend on public words of settings (`SecretOver` in `../Small/Over.lean`; `Keeps` in `../Small/X86/Main.lean` and `../Small/A64/Whole.lean` states it for the stored [bytecode programs](../../../code/small/MACHINE.md)) |
| calls that [read a digest](../../../code/small/MACHINE.md#bytecode-programs) or only clear | `Valid`, for disjoint buffers, with what the call leaves (`QuietCall` in `../Small/Over.lean`, `Cleans` in `../Small/Served/Joined.lean`; `Runs` in `../Small/A64/Whole.lean`) |
| calls of the shared assembly on public data | on x86-64, the first three parts (`PublicCall` in `../Small/Call.lean`, built on `ValidR` of `Isa.Reach`); on AArch64, `Valid` with the inputs public |
| routines in integers | `SysV` or `Aapcs` without clearing, for disjoint buffers and, on x86-64, for the values of MXCSR and K0 that each signature names, with the result a function of the input words (`Layer` in `Isa.Layer` and `Isa.A64.Layer`; [the calls written out](../Small/Routine/Stated.lean)) |
| the two routines in floating point | `Valid` without clearing, for MXCSR = 0x1fbf, for public arguments and for a result disjoint from them, with `rbx`, `rbp` and `r13` not preserved (`Open` in `../Routines/Doubles`) |
| stubs that call the x86-64 assembly | `SysV` with clearing and overlap, without results, as part of [the stricter statements](#the-stricter-statements) |
| Go's assembly routines | [contracts of their own](../GoSmall/Asm/README.md#theorems), under Go's convention |

## The stricter statements

Two additional statements, `Strict` and `Ordered`, add rules to `SysV` that the model on its own does not see. They say nothing about results; the statements on calls give those. They are proved for *stubs* (`../Small/Check/Stub.lean`): short functions that act as the caller and call the x86-64 [bytecode interpreters](../../../code/small/MACHINE.md) of the shared assembly on keys and nonces. A stub puts the work area (the scratch memory supplied by a caller) and a copy of the tables on its stack. After the call it clears that copy and the field elements that it placed in the work area.

A *backend* is the interpreter for one kind of multiplier, and the *CPU feature word* encodes as bits the processor features that the caller passes to `fastp_init`. The theorems (`strict_*` in `../Small/X86`) hold for one such word per backend and curve, and for listed values of the public word PACE, which sets widths and fences. The programs on secrets that call routines have their own stubs for each set of routines that `fastp_init` can choose, with the feature word of their backend and listed values of PACE (`../Small/X86/sets.txt`, `../Small/X86/Parts/Strict*`). So do the programs on secrets that a set leaves alone (`../Small/X86/Parts/Alone*`, `../Small/X86/SetsAlone.lean`). These statements do not cover other calls: those on public data, those that read the message digest or only clear, the [further calls](../../../code/small/C.md#further-calls), and the [other methods and layouts](../../../code/small/C.md#other-methods-and-layouts).

`Strict` (`Strict/Rules.lean`) lets other parties write, between any two steps, to free stack below the red zone, to memory that does not belong to the call, and to its inputs. Even when such writes take place:

* the call ends as an ordinary call would on inputs whose bytes each hold either their value at the call or a value that another party wrote;
* returns go to the instruction following their call, and stack pages are never skipped;
* none of the upper halves of ymm or zmm 0 to 15 is left dirty, and the last instruction that can change ZF (in the model these include all that change PF or AF) is an `xor` of a register with itself, which sets PF and is taken to clear AF;
* each byte of a buffer is loaded at most once per input that contains it and stored at most once per output that contains it.

Nothing in these rules addresses a byte that two inputs share, the frame the operating system writes for a signal, or indirect branch tracking.

`Ordered` (`Strict/Order.lean`) combines two rules. Under the first, an `lfence` separates a write of MXCSR from the instructions that depend on it (vector multiplications and floating point), and separates those instructions from the next write. Under the second, no word loaded into a general register, the flags or a mask register reaches the address of a load or store ahead of an `lfence`. The second rule ignores loads into vector registers, memory, branches, return addresses and prefetches.

Code that these statements do not cover (other calls on x86-64, Go's assembly routines, AArch64) has no theorem for these rules as a whole. On x86-64 the executor refuses code that accesses memory below the red zone and forgets a word that has been there (`Isa.Sym.GuardTest`). This is a property of the checker, not of any statement. The pages on [x86-64](X86/README.md#the-machine) and [AArch64](A64/README.md#the-machine) name the individual rules that are proved for a text.

## What is trusted

The theorems on assembly trust Lean's kernel, the definitions in their statements, the model with its observer and parsers, the scripts that write the texts which the proofs read, the assembler and the linker, and the processor's agreement with the model, both in its results and in its timing. The full list is in [SOUNDNESS.md](../../../SOUNDNESS.md#trusted-base), and [TRUSTED.txt](../../TRUSTED.txt) gives the line counts of the model, the parsers, the macros and [some of the statements](../../README.md).

*Definitions.* Trusting a statement means trusting every definition it unfolds to. In `Isa` these are the model and [the statements](../../../../000015-processor-model/SOUNDNESS.md#trusted-base), together with `Layer`, `Reach` and `Forks`. Here they are `Strict/Rules` and `Strict/Order`. The others are the ones that [`../Small`](../Small/README.md), [`../Routines`](../Routines/README.md) and [`../GoSmall`](../GoSmall/README.md) list. `run env n` carries out exactly `n` steps, and each statement asserts the existence of such an `n`. The checkers of `Strict` and `Ordered` take a bound on steps, and that bound appears in no statement.

*Texts.* The proofs read each assembly file in a normal form that a script writes ([x86-64](X86/README.md#the-text), [AArch64](A64/README.md#the-text)), with the macros in `include/`. Lean's kernel checks that the programs in the theorems on calls are the programs of these texts (`../Small/Reading`, `../GoSmall/Asm/Text.lean`). For that check, compiled code splits the files into lines, trusted definitions of this note read labels, data and macros (`../Small/Check/Reading.lean`, `../GoSmall/Check/Dump.lean`), and copies of the instruction parsers, proved equal to the originals (`X86/Twins.lean`), read the rest. Compiled code parses the pieces in `../Routines`, which are cut from the texts, and a theorem on a piece applies to a call only after the kernel has found the piece in the whole program.

*Annotations.* The parser takes two comments on trust. `#@ vl` declares the SVE vector length of an AArch64 file, and all our AArch64 texts with SVE instructions declare `any`, [a reading for all lengths](A64/README.md#vector-length). `#@ public-code` exempts the plain loads of a function from observation, and it occurs in none of the texts of the implementations. A third comment, `#@ x18`, only admits that register, and it occurs in no text.

*Evaluation.* Lean's kernel evaluates the checkers, and no theorem on the assembly of the implementations uses `native_decide`. Compiled code runs the searches, and a proof writes out the value that was found, for the kernel to check (`foundOk` in `Isa.Found`; [for the routines](../../tools-kernel/README.md)). `Compiled.lean` lets generators and [controls](#injected-faults) evaluate certificates by compiled code, but [the audits](#tools) reject any theorem on the implementations that rests on it.

## How it is checked

The executor and the arithmetic checker, which are the two main checkers, do not depend on the instruction schedule, the register allocation or the stack slots used. So scheduled code is proved unchanged, with [certificates](../../../writeup/14-assurance.md#verified-checkers) (lists of steps that a checker replays) specific to it.

The executor keeps, for each register and each word of memory, a constant, an address relative to a base, or a node of a straight-line program over words. The check fails on an access outside the named regions. It also fails on an address that is not relative to a base and on a branch on a value other than a constant, unless they depend on inputs that the contract declares public. In whole calls on secrets, the only such input, if there is one, is PACE. Loop counts are public. Loop bodies and called functions are executed once, and from that point on each is used through its contract. Moves, shifts by constants, masks and shuffles reduce to slices of words, for which no arithmetic reasoning is needed.

Each node receives from the arithmetic checker a polynomial in integer unknowns and an interval. Carries, high halves and shifts each bring in an unknown `h` such that `x = l + 2^k h`. Some bounds cannot be read off the intervals, for instance the top carry of a chain or a difference in Karatsuba's method; these are derived from a combination in which the unknowns cancel. Every search is carried out [outside the checker](../Arith/Hint/README.md), and the checker is confined to replaying a list of steps.

Two parts of this directory have no role in the theorems on the implementations. `Safe/` holds another checker, for code whose branches and loop counts depend on data. This abstract interpreter tracks intervals, residues, possible bits and a small number of relations between named words. It follows both outcomes of a branch and uses a graph of invariants with a rank that decreases along each edge. Any code that it accepts terminates and is memory-safe on all inputs within stated bounds (`Safe.check_sound`); its variant for the rules of `Strict` (`Strict/SafeCheck.lean`) has no proof of soundness. `A64/Dit.lean` states, for wrappers around whole functions, an order in which the write of DIT, its barrier and the rest of a call happen.

## Injected faults

The checkers have proofs of soundness. Whether the model, the parser and the statements express what is intended is another matter, one we test by fault injection. The statements themselves are proved false, in the files `../Entries/Refused.lean` and `RefusedStrict.lean`, for small functions that contain one fault each (23 such functions for `SysV`, nine for `Strict`, three for `Ordered`).

The controls below run the checkers. Every control makes one change and names the outcome it expects, besides running the unmodified files, which must be accepted. The first two change `tools/add.S`, a function that adds modulo n and that nothing else uses.

| control | what it changes |
|---|---|
| `tools/sysv_faults.py` | the rules of `SysV`, `Strict` and `Ordered`, with the search for certificates repeated: 102 cases, each with the expected reason; 20 have to be accepted, one is rejected only by `Strict`, and four are rejected only by `Ordered` |
| `tools/strict_faults.py` | the rules of `Strict`: 15 changes, two of which violate no rule and have to be accepted |
| `tools-machine/seeded_audit.py`, `stages_controls.py` | the new reading of the files by [the audit](#tools), its independence from the modules it reads, and the records that link the stages into which `tools-machine/verify.sh` splits a build |
| the stage `refused` of `../Small/check.sh` and `../GoSmall/check.sh` | the code of the implementations and the joins of their proofs, mostly with compiled evaluation in place of the kernel ([C and Rust](../Small/README.md), [routines](../Routines/README.md), [Go](../GoSmall/README.md)) |
| `../Word/Controls.lean`, `tools-machine/lanes_controls.lean` | the functions that the comparisons of word functions are given |
| [mutants of note 000015](../../../../000015-processor-model/test/README.md) | the meaning of an instruction, the parsers and the rules of the observer |

After a build and its audit are complete, `bash tools-machine/controls.sh` in `proofs/` runs the scripts of the first four rows and other controls, and fails if any outcome is not the one expected; the mutants are run by `./check.sh mutants` in note 000015. On a machine other than x86-64 it skips five scripts, including both stages `refused`, which also hold the faults in AArch64 code.

## Tools

| tool | what it does |
|---|---|
| `tools-machine/verify.sh` | comparison of the texts with the code, clean build, replay by `leanchecker`, check of the translation by Aeneas, audit, `THEOREMS.md`, test vectors; also run in stages on several machines, with hashes of the compiled modules and of the checkers connecting the stages |
| `tools-machine/audit.py`, `Audit.lean` | the audit described below |
| `tools-machine/fresh.py` | deletes the compiled modules whose input files have changed; Lake does not notice such changes |
| `tools-machine/stage.py` | ranges and formulas for fragments of code, built from [a short description](../../tools-machine/STAGES.md) |

The audit looks for `sorry`, for other axioms, for compiled evaluation outside a list of modules, for replaced implementations, for duplicate definitions of a name, for conditional branches to the next instruction and for programs, tables and texts that differ from a new reading of their files. It keeps a list of the modules that run programs during elaboration, and rejects any such program found in another module. Of `../Small`, `../GoSmall` and the modules that import them it reads only the sources. `scripts/basis.py` audits the compiled modules under the headline theorems of those two folders, excluding the controls. The audit protects against mistakes, yet a source written to mislead it can slip past, and the statements have to be read all the same.
