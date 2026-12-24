# The text under the statements

A theorem means only as much as the definitions its statement reaches. The scripts in this folder print those definitions for the main statements on Moulin on a quorum, so that they can be read and counted together. [The proof file](../../proofs/machine-code.md#8-assumed-trusted-and-owed-by-the-caller) classes them as trusted parts (T2 to T4).

[reach.py](reach.py) begins at named roots and walks through types, constructors and the values of definitions. It halts at theorems and at Lean's own library. It prints the source lines of everything it has reached, except the definitions of notes [000014](../../../000014-standards/README.md) and [000015](../../../000015-processor-model/README.md), for which it reports just a line count per module. Among all these it flags each axiom and each definition that is opaque, partial or unsafe. It reads the sources and objects of a build, taking them from `WORK`, the program's folder in the work folder of [build.py](../build.py).

    python3 reach.py WORK MoulinBinary.Stmt,Processor.Image \
      Threshold.Moulin.SecureOn,Threshold.Processor.written,Machine.x64,Machine.a64

The second argument is the list of modules to import, and the third is the list of roots. Roots given in a fourth argument have their text left out. Nothing is printed for lines that open namespaces or declare variables. The bytes of the binaries and the heads of the entries, which the final theorems pass as arguments, are not printed either.

From builds of quorum-65 and quorum-87, `bash all.sh WORK65 WORK87` ([all.sh](all.sh)) produces these files.

| File | Content |
|-|-|
| [quorum-65-secure.txt](quorum-65-secure.txt), [quorum-87-secure.txt](quorum-87-secure.txt) | static, classical forgery on the binaries, the two targets, and how a binary is written down |
| [quorum-65-calls.txt](quorum-65-calls.txt) | the statements on single calls, beyond the first file |
| [quorum-65-caller.txt](quorum-65-caller.txt) | the statements on the tests of the calling program and the game with calling programs, beyond the first file |
| [quorum-65-verify.txt](quorum-65-verify.txt) | the verifier of the games alone |
| [counts.out](counts.out) | roots and line counts of these runs, and of runs for forgery on the program, for function (Theorem 4), for the leakage transformers and for the solvers |

[quoted.py](quoted.py) compares the sizes that the pages quote with these files, with [claims.txt](../claims.txt) and with the sources: lines under the statements, theorems and modules of each folder, and lines of named files. It leaves out most rounded sizes and the sizes of binaries. `python3 quoted.py write` puts the figures into the pages.
