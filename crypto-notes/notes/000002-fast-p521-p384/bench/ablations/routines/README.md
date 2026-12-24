# Pieces of the shared assembly

These programs time the field multiplications, doublings, additions and column steps in the [shared assembly](../../../code/small/MACHINE.md) of the C and Rust implementations of [this note](../../../README.md), one piece at a time, on x86-64. Results are stored for Ice Lake, Granite Rapids, Zen 4 and Zen 5, and the times for Ice Lake come with bounds from operation counts. Chapters [9](../../../writeup/09-field-scalar.md) and [10](../../../writeup/10-field-vector.md#measured-cost-per-multiplication) discuss them. They need Linux on x86-64, a C compiler, binutils and Python 3.9.

    sh run.sh MACHINE        # five minutes; WINDOW, the probe's reading on an unshared core: see ../turns.h

A *handler* is the code for one instruction of the [bytecode programs](../../../code/small/MACHINE.md#bytecode-programs): MUL and SQR on field elements, TWICE for doublings in the [slope plane](../../../writeup/02-doubling.md#the-slope-plane), and STEP for the column step [through a parabola](../../../writeup/03-addition.md#addition-through-a-parabola). The [backends](../../../code/small/MACHINE.md#backends) are mulx, avx2, ifma and ifma128, and *512 bits* marks the wide forms in ifma.

| form | piece |
|---|---|
| handlers | the handler of MUL or SQR on one vector of elements (or on sixteen elements), from memory to memory; in mulx, the product that the handlers call |
| routines | the product that [routines](../../../code/small/MACHINE.md#routines) call, which in mulx on P-384 leaves its result in registers |
| doubles | four products in floating point, for verification on P-384 |
| one alone | P-521 in mulx, where a product ends inside the next one: the handler on a single element, which begins and ends it |
| plane, parabola | TWICE and STEP, or the loop of doublings in the slope plane of a routine, for one turn |
| across lanes | the chain of a routine for $[k]P$, with one element across the lanes: doublings that [store the previous line](../../../writeup/02-doubling.md#variants-and-related-work) (P-384, *last line*) or take [seven multiplications](../../../writeup/02-doubling.md#seven-multiplications) (P-521), in runs of 64; the addition (on P-521, together with the doubling before it, which forms only the point and not the values for a further doubling) |

[replay.c](replay.c) compares a call (key generation, ECDH or verification) with the portable code on 32 inputs (a build with spoilt carries must fail) and single-steps it as far as the entry of a piece. From there it runs the piece over and over, with the registers and data of that moment. [routines.txt](routines.txt) names each piece by its label and gives the [CPU feature word](../../../code/small/C.md#choosing-the-backend) that leads to it, which is the same on every core. Every piece is timed on every core that can run it, including cores on which detection does not choose it, and without the [fences](../../../code/small/MACHINE.md#settings-by-core) that some cores switch on.

`../results/MACHINE/routines.csv` gives the cycles for one multiplication, doubling or step over repeated calls, as the median of five processes. Each timing includes a call and the setting of fifteen registers, most of which overlaps with the piece. The column `chained` gives the cycles from operand to result, measured with each call reading the result of the previous call. Doublings, additions and steps depend on one another in any case, and products of the form *one alone* do so to some degree. The column `spread` is the range of the repeated calls over the processes, and a single process can widen it.

Four remarks concern single rows.

- All cores share one order of instructions. TWICE and STEP in 512 bits are ordered for Zen 5, the one core that selects them. Each begins with a fence, and on P-384 the loop of TWICE holds 320 moves of a register to itself, which slow it on the other cores.
- The ifma and avx2 handlers for P-384 square by means of their multiplication.
- On Zen 4, the times of the ifma and ifma128 handlers that square on P-521 fall into two groups that differ by a quarter, so their medians are not very informative.
- The doubling and addition across lanes on P-521 takes a sixth to a fifth longer on each of two Ice Lake hosts than on the other cores; the cause has not been determined.

## Operation counts

The option `-t` makes replay.c step through a piece once and print the addresses that it executes. [count.py](count.py) sorts these instructions by the vector ports that they use on Ice Lake, taking the ports from the port model of the [test kernels](../vector/emit.py), and gives the [port bound](../../../writeup/01-problem.md#execution-ports-and-latency).

    sh count.sh              # five minutes; any processor with AVX-512 IFMA

[counted.txt](counted.txt) lists parts of multiplications and whole routines that are counted but not timed. [operations.csv](../results/operations.csv) has the counts for one call of each piece in routines.txt and in counted.txt. Its column `items` gives the number of multiplications, doublings or steps that the call performs. [routine-bounds.csv](../results/ice-lake/routine-bounds.csv) gives, for one item, both the bound and the cycles on Ice Lake. The bound covers only vector operations, so it excludes pieces with word products, and it does not count moves between registers. If the moves of a register to itself are counted, TWICE in 512 bits on P-384 is 13% above its bound.
