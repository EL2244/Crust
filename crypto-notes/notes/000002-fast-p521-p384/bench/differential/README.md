# Differential test

[diff.c](diff.c) gives the same inputs to the [C and Rust implementations](../../code/small/README.md) and to AWS-LC, and compares every status and every output byte. It covers all 18 calls that compute: key generation, ECDH, signing, verification, the forms of these calls that use stored tables, and the [further calls](../../code/small/C.md#further-calls). For the further calls, AWS-LC computes its answers with its point arithmetic ([ref.c](ref.c)).

Random inputs rarely expose a fault in a carry or in an exceptional case, so most inputs are chosen near an edge ([inputs.h](inputs.h)): numbers next to 0, $p$, $n$ and powers of two, limbs of all zeros or all ones in the widths of every backend, the sign patterns of combs, points whose $x$ or $y$ has such a form ([points.py](points.py)), keys constructed so that a result or a table entry has such a form, and signatures for which the multiples in verification are equal or opposite or meet inside a comb. Some inputs are then spoilt, and these must be refused.

    make -C .. aws-lc.so
    bash run.sh 900        # seconds; prints the totals and fails on a difference
    bash run.sh plant      # planted faults

[run.sh](run.sh) compiles the C code with gcc and with clang and builds the Rust crate ([shim.rs](shim.rs)), in each case with assembly and without it. Eight processes test the code that is selected on the core, four test all [CPU feature words](../../code/small/C.md#choosing-the-backend) that the core can run, and three test the [other methods and layouts](../../code/small/C.md#other-methods-and-layouts).

## Results

Runs on thirteen server cores and on Apple's M2 and M4 gave 103 million inputs and 659 million results. Each result is one call of one build under one CPU feature word and method. All results agree with AWS-LC 5.12. [differential.txt](results/differential.txt), produced by [sum.py](sum.py), counts them by core, backend, build, call and kind of input. Six cores ran twice as many processes of each kind. The Macs ran six each, without gcc and without the other methods.

## Planted faults

[plant.py](plant.py) plants one fault at a time. In the assembly, a fault is a dropped carry, a conditional move or select fixed to one outcome, or a deleted instruction, at a line drawn from the handlers of the bytecode interpreter and the [routines](../../code/small/MACHINE.md#routines). The faults in C and Rust are the missing checks, reductions and fallbacks given in [faults.py](faults.py). The differential test is given at most six minutes for each fault, and the faults that it does not detect are passed on to the tests of [code/small](../../code/small/CHECKS.md).

| | [x86-64](results/planted-x86_64.txt) | [AArch64](results/planted-aarch64.txt) |
|---|--:|--:|
| planted | 536 | 423 |
| seen by the differential test | 490 | 387 |
| fail a test of `make check` | 26 | 14 |
| fail a test of the generator on the text (`make check-gen`) | | 15 |
| leave results unchanged | 20 | 7 |

The faults were planted on Zen 4 and Neoverse V2. About half of the faults that only the tests detect are in carries and corrections that whole calls rarely or never exercise, and most of the others are in steps of paired inversions on x86-64 and in the operands of handlers on AArch64.

The last row is based on our reading of the code. Six of its faults are the same on both architectures: the digest need not be reduced before signing and verification (four faults, which the tests detect only as a change in the programs), the square roots of decompression may be grouped differently, and the check for $s = h = 0$ in a claim $[s]G=R+[h]A$ is repeated later. Seven of the other fourteen on x86-64 change an instruction before which the carry flag is clear, two set the [pacing](../../code/small/MACHINE.md#settings-by-core) of IFMA products, one concerns a redundant mask, two concern results that are overwritten or masked away, one clears a lane that is already zero, and one concerns a sum with a zero term. The one remaining fault on AArch64 is a selection on a count that is never zero, and a test of the generator detects it as well.
