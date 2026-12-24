# Running translated code from its checked objects

This folder serves tests. No theorem imports it. Recompile.lean drives the compiler of [Lean 4](https://github.com/leanprover/lean4) 4.34.1. At marked places in it and in Replay/Prim.lean, cut.py puts in lines of the compiler's source and of Aeneas's library, read from the toolchain and from the library's folder and tested against cut.sha256.

`build.sh TOP OUT` makes a program from a module that defines main. Recompile.lean loads the checked objects, drops the code that was stored with them, and compiles again, under the same names, all that main reaches outside Lean's own library: the translation, its models, Aeneas's library and Mathlib. It reads the kernel's terms, and for a recursive definition the twin that Lean's elaborator stores for its compiler (OUT/twins.txt). Twins.lean compares the types and has the kernel check that each such definition equals the body of its twin. So the program runs the definitions that the theorems speak of, up to the trusted parts below. Run it with an unlimited stack.

The library holds slices as linked lists and words as numbers, which is too slow for a whole run. Replay/Words.lean and Replay/Boxes.lean give faster forms, each proved equal to the library's. The tool stops unless each proof of a replacement outside Lean's own library, and each of the four equations by which it drops a word's round trip through a number, rests on the three standard axioms alone. The same holds for each safe declaration of the modules that build.sh builds itself.

These parts are trusted. OUT/trusted.txt names the forms of items 2 to 4 that a program uses, and any other definition outside Lean's own library that is external, unsafe, partial or implemented by another.

1. The tool: Lean's own compiler passes, driven from outside; cut.py; its choices of what to inline and to specialize; words of 64 bits; constants formed at their first use; functions into bytes kept as values. It folds literals, holds results as objects of their own, and refuses code that builds or takes apart a sealed type, or that an initializer sets. A declaration without code stops the program if the run reaches it (OUT/stubs.txt), and an opaque constant runs as its witness (OUT/opaque.txt). Objects that LEAN_PATH names must come from the present sources, which the tool does not test.
2. Results run as values of R in Replay/Prim.lean: ok', fail', div', vis', bind', match', and never, at which the program stops. Each is implemented by a function whose name ends in Impl.
3. Lists of known length run as arrays or as windows on arrays (replay.h, replay.c): toList, fromList, get, set, lend, push, append, window, copy, shrink, blit, settle and replicate. lend leaves a hole that the next set fills.
4. Words: lo, hi, up, up2 and mulhi, which read and write the runtime's large numbers in place.
5. link.py, which parts the C into files; the C compiler; Lean's runtime, the stored code of its own library, and GMP.

replay.c holds two more forms for programs whose models keep hash streams as functions. One reads the value that a closure holds, and one writes the points that a run asks to a file.

`test.sh` makes the comparison of [run.sh](../run.sh), on the crate model-test, in this way, with controls. It tests the tool and the trusted forms.
