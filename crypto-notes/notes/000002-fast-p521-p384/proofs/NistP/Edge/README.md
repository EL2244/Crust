# Semantics of C, LLVM IR and Go on words

One Lean semantics, given in this directory, covers the C and LLVM IR of the implementations of [this note](../../../README.md) on P-384 and P-521, and those parts of their Go code that work on machine words. The semantics also defines a [trace](../../../writeup/14-assurance.md#the-correctness-statement), the list of what an observer records and timing is assumed to depend on: branches, addresses, operands of divisions and of counts of zero bits, shift counts, outcomes of comparisons other than those of vector lanes, and calls. Parsing maps source text into one small language. [`Sym/`](Sym/README.md) executes programs of this language symbolically. A checker (`Quiet.lean`) establishes `Quiet`, the property that what an execution shows an observer does not depend on secrets. Both come with proofs of soundness. The curves appear nowhere in the semantics, the executor or the checker.

The language and its parsers are our own work and are trusted; they support the subsets that our implementations use, and are [tested against compilers](#relation-to-other-semantics). The theorems concern the source text or the IR and are silent on the machine code that a compiler produces from it.

Three bodies of code are read into the language:

* The [C implementation](../../../code/small/C.md), except for `cpu.c`, passes through the C parser of this directory. The LLVM IR of the Rust implementation, of `cpu.c` and of some of the other C code passes through `../Small/Check/Llvm.lean`. [`../Small`](../Small/README.md) contains the theorems.
* The code of the [Go implementation](../../../go/README.md) that works on machine words passes through `../GoSmall/Check/ReadWords.lean` in the form in which Go's parser and type checker deliver it. The theorems are in [`../GoSmall`](../GoSmall/README.md). In that directory `Seam` joins the layers of those proofs and transfers their results to the callers, with listed exceptions and without timing.
* [`shake256.h`](../../../examples/schnorr/shake256.h), the hash function of the example Schnorr scheme, passes through the C parser. [Its theorems](#shake256) are in this directory.

In the theorems on C and Rust, each call of the shared assembly is replaced by a [stand-in](../../../SOUNDNESS.md#c-and-rust-implementations), a function that takes the place of a call in a theorem. The exceptions are the listed cases in which `../Small/Across` assumes that the call is a run of the [processor model](../../../../000015-processor-model/README.md). The results of the Rust implementation have a second proof, on [its translation by Charon and Aeneas](../Small/Aeneas/README.md), which does not pass through this language.

## The language

The semantics of the language is defined in `Core.lean`, over fixed-width integers, pointers confined to the object from which they were derived, memory modelled as blocks of bytes, calls, and the trace.

Undefined behaviour in C receives no semantics: any execution that reaches it is stuck. So a theorem that a call terminates also implies that the call meets no undefined behaviour. Strict aliasing, which is not modelled, is one exception, and programs parsed from LLVM IR have others.

Wherever the IR text promises flags, attributes and lifetimes, the LLVM IR parser tests them, barring [the exceptions listed for it](../Small/README.md#assumptions-in-the-ir-model). Rather than getting a run stuck, most broken promises call an external function, which need not return. A theorem that a call terminates for every such function rules these cases out too.

`Quiet` (`QuietDef.lean`) states that the trace of a terminating call is a function of its pointer arguments, its public integer arguments and the number of blocks in memory, and that the call leaves the program only for listed functions. The soundness theorem of the checker assumes that these functions are `Tame`: they do not change the number of blocks, they change only objects that their pointer arguments name, and, where listed, they return a value independent of the contents of memory.

## SHAKE256

A *reading* is the program that the parser produces from `shake256.h` under one set of macros. Each setting in the table is read under gcc 13's macros for x86-64, once with optimisation and once without (`Slow`).

| theorems (`Sponge/Cert.lean`) | statement (`Spec/Shake.lean`) | readings (`Text/Shake.lean`) |
|---|---|---|
| `shake256`, `shake256Slow` | `Shakes`: `init`, `absorb`, `finish` and `squeeze` terminate, write only the state and the output, take a message in pieces and give its hash in pieces, each shorter than 2^62 bytes and apart from the state | no `SHAKE256_TARGET` or `SHAKE256_WIDTH` |
| `shake256_many4`, `shake256_many8`, each also with `Slow` | `ShakesMany`: `shake256_many` pads in place 4 or 8 strings of one length below 2^32 (each with room to the end of its last block and not overlapping the other strings or the arrays of pointers) and writes up to 136 bytes of the hash of each | `SHAKE256_TARGET="avx2"`, 4 or 8 lanes, vectors read lane by lane |

SHAKE256 is taken from `../Protocol/Keccak.lean`. Lean's kernel checks the six theorems. `Sponge/Witness.lean` proves that the premises can be met for the readings with optimisation, runs all six on sample strings, and tests that the same programs result with gcc 14, with clang and, for `Shakes`, on AArch64. The builds that put one state in vector registers (`SHAKE256_WIDTH`) are tested (`test/run.py`) but have no theorem. There is no theorem on the timing of `shake256.h` or on the rest of the example's C.

## What is trusted

* The definitions that the statements use: `Core.lean`, `QuietDef.lean`, `System.lean`, `Memory.lean`, `Ran` and `Call` in `Wp.lean`, `Sym/Rel.lean`, `Sum` with `Param`, `Shape` and `width` in `Sym/Exec.lean`, `shaped` and `Job` in `Sym/Check.lean` and `Sum.Gives` in `Sym/PathSound.lean`; for SHAKE256, `Spec/Shake.lean` with `Holds` and `writes` in `Call.lean` and `Buf` in `Spec/Buffers.lean`; for feature detection on x86-64, `Isa/Features.lean` in this directory, which defines what CPUID reports and what each instruction needs.
* The C parser (`Cpp`, `ReadC`, `Known`, `Switches`; `Texts`, `Include`), its readings of inline assembly (`assembly` in `ReadC`: empty statements and barriers do nothing, the 64 stores of `drain` are one store of zero, and accesses to DIT are calls of functions outside the program), and the files in `include/`, which replace system headers and built-in functions.
* Compilers, linkers and the calling convention. The statements do not address the timing of compiled code, how long multiplications, copies, fills and the built-in functions for carries take, or the size and clearing of stacks.
* 64-bit little-endian targets, and that there is enough memory for local objects.

The macros in `Switches.lean` and the ones that each statement adds determine which builds are read. The C implementation is read with optimisation and `zero_call_used_regs`, but never in a build for macOS or in one with `__AVX512F__` (which adds the clearing of further vector and mask registers), and `shake256.h` is never read in a build with `-mbranch-protection=bti`.

### Forms that the parser rejects or skips

The C parser rejects files named like a header in `include/`, calls to functions that have not been declared, and functions sharing a name with a library function (`Known.lean`). The unit `driver.c` is the C that a statement places around the code to act as its caller; it may nonetheless call functions of earlier units without declaring them, and it may reuse such names. The parser also restricts names: a function that is not static must have a name that starts with `fastp`, contains 384 or 521, or is `f` or `g` followed by digits. It skips a function body only when a switch names the function and its text equals a copy that the parser stores (`pinned`); in the C implementation this is `burn`, which clears the stack.

### Step bounds

Statements describe executions through two relations, `Runs` and `Ran`; `Ran` is `Runs` without the trace. Both are phrased in terms of `means`, the least solution of the equations for code, loops and calls. `means` has no step bound (fuel), and an execution that does not terminate is stuck under it. Nothing under `Runs` is `partial` or `opaque`. Proofs and checkers use the bounded `run`, which agrees with `means`, as `runs_iff` (`Sim.lean`) shows. `Shakes` and `ShakesMany` assert that the call terminates, while `Quiet` speaks only of executions that terminate.

### Parsers in statements

The parsers in this directory and the parser for IR are total functions, with bounds on nesting and on length. When a bound is reached they reject the text or produce code that is stuck. By contrast, a few loops of the C parser simply stop at their limit (such as 16 attributes, 32 specifiers, 64 adjacent strings, 2^16 operators), and these files do not reach those limits.

The programs in the statements come from the parsers in three ways.

* The statements on SHAKE256 name programs written out by `c_program`, which runs the parser as compiled code at elaboration time. [The audit](../../tools-machine/audit.py) reads the file again in the same manner and compares.
* Statements on the C and Rust implementations refer to programs that `written%` (`../Kernel/Written.lean`) has written out as values. There the parsers for C and IR run as compiled code, and `../Small/check.sh report` recomputes each value in that same manner.
* For Go, Lean's kernel evaluates the total function `ReadWords`.

### Relation to other semantics

We compare the language and its parsers with compilers and, for IR, with [LLVM's interpreter](../Small/Rust/test/README.md). The [tests](test/README.md) of the C parser run on the C implementation, `shake256.h`, a list of syntactic forms and random programs, with the compilers as the reference. For C, `test/cerberus.py` also runs the parser and semantics against Cerberus, an independent semantics of C, as patched by `test/cerberus.sh`. In [its record](test/cerberus.txt), on source without vectors and assembly, no call differs; no claim of this note depends on it. We do not compare the parsers of IR and Go with any other formal semantics.

`Time/Leaks.lean` is a control on the trace. It collects 23 short C functions that leak through each kind of event in the trace and proves that none of them is `Quiet`. The proof executes each function through [compiled evaluation](../../../SOUNDNESS.md#t2-compiled-evaluation) and produces either two distinct traces or a call outside the text. It is the only use of `native_decide` in the modules of this directory (`test/shake.py` also uses it, to submit its faults to the proofs), and no theorem about code depends on it. No test shows that a compiler preserves the trace of the source text.
