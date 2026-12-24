# Re-evaluating the compiled evaluations

A module of the Lean proofs of [this note](../../README.md) on P-384 and P-521 has an axiom `e = true` added whenever it uses [compiled evaluation](../../SOUNDNESS.md#t2-compiled-evaluation), by which `native_decide` delegates a check to compiled code. Any replay of the module in Lean's kernel assumes that axiom. [`audit.py`](../tools-machine/audit.py) lists the modules that may do so: the ten parts of the search for the exact step count of the inversion by divsteps at 384 bits, and eight modules that run models and definitions on sample inputs as witnesses and controls. None of these modules is part of the proofs of our [C and Rust](../../code/small/README.md) and [Go](../../go/README.md) implementations.

Two programs re-evaluate these expressions `e` on a smaller trusted base. The first runs Lean's interpreter. The second, written in Rust, evaluates the kernel-checked terms and the code of partial definitions without using Lean's compiler. They give a cross-check rather than a proof, and the note's claims [do not count this optional run](../../SOUNDNESS.md#reducing-trust-in-lean).

| | input | avoids | still trusts |
|---|---|---|---|
| [`Interpret.lean`](../tools-machine/Interpret.lean) | the intermediate code in the modules | the C compiler and the linker for the Lean package of the proofs, the lookup of its symbols | Lean's compiler up to the intermediate code, its interpreter, whatever its library marks as `extern` or initialises, the initializers of the imported modules |
| the Rust program in this directory | kernel-checked terms, and the code of partial definitions | Lean's compiler and runtime, `csimp`, `implemented_by`, `extern`, GMP | this program and its primitives (`prim.rs`), the Rust compiler, the proofs and the code of partial definitions |

Both programs follow internals of Lean 4.34.1: the first is linked with a wrapper around the interpreter's lookup of symbols ([symbols.c](../tools-machine/symbols.c)), and `prim.rs` reimplements primitives of Lean's runtime. For `String.hash` and `mixHash`, which are opaque to the kernel, it takes two simple functions in place of Lean's: a verdict that depended on hash values could differ between the two programs. The Rust program reads compiled modules directly. It evaluates two functions, `WellFounded.Nat.fix` and `checkOrderAt` (our check for the statement [`Ordered`](../NistP/Machine/README.md#the-stricter-statements)), by proved equations instead of their definitions; the equation for `checkOrderAt` is also one of our `csimp` lemmas. Beyond that equation, nothing specific to this project is built into the program. Without proof, and besides its primitives, it runs `WellFounded.extrinsicFix` as `opaqueFix`, the `partial` loop by which Lean's library implements it, and gives an opaque constant the meaning of its own value, of its partial code or of a library definition of the same type.

## Running

    sh tools-machine/verify.sh again      # on a complete build; in parts: again interpret I N, again evaluate I N, again verdict

Run in parts, `again interpret I N` and `again evaluate I N` each handle the I-th of N parts. A run is not time-limited. It records the evaluations that come out true and prints the rest. The interpreter omits the long search, which is in `Inversion/Exact384`. `again verdict` fails if any evaluation is missing the record of either program, with only the Rust program's record needed for that search, or if the build does not match the one recorded by `verify.sh audit`, the audit stage of the complete check of the proofs.

`again controls` exercises both programs on true and false equations and on evaluations in which one literal has been changed.
