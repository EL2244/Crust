# Changes to the routines that their test misses

[`make check-mutants`](../../code/small/CHECKS.md#long-runs-and-further-tools) measures one test of our [C and Rust implementations](../../code/small/README.md): the test of the [routines](../../code/small/MACHINE.md#routines). It works on the loaded code and makes one change at a time. It drops each instruction run by the routines and [divisions](../../writeup/07-inversion.md#division) that one [CPU feature word](../../code/small/C.md#choosing-the-backend) selects, alters its operands or single bits of its encoding, and flips a bit in each word of their constants. A change is *left* if 300 cases for each routine and four whole calls still give the right results. [Chapter 14](../../writeup/14-assurance.md#mutation-testing) discusses the method.

    sh run.sh 40 > list.txt       # one word for each set of routines, 40 processes; needs AVX-512 IFMA or SVE2
    python3 count.py list.txt     # totals; also reads the stored lists

## Results

The lists for [x86-64](results/x86_64.txt.xz) come from a Sapphire Rapids core, and the lists for [AArch64](results/aarch64.txt.xz) come from a Neoverse V2. Both sets were made with gcc 13. Their totals for each word are in [counts.txt](results/counts.txt). Words share code, so one change can count under several of them. Which bit is flipped in a constant depends on the constant's address, so the count of constants left depends on how the code is linked.

| | x86-64 | AArch64 |
|---|--:|--:|
| lists (one per word; for Zen 2 and 3 a second for the routines in floating point) | 11 | 5 |
| changes tried | 451,549 | 879,385 |
| left | 13,440 (3.0%) | 46,838 (5.3%) |
| left, by word | 1.7 to 3.5% | 4.7 to 7.6% |

[count.py](count.py) sorts the changes left by the form of the instruction alone, and puts each one under the first of its forms that fits.

| form | x86-64 | AArch64 |
|---|--:|--:|
| a bit in a field that umulh and smulh do not use | | 7,314 |
| a fence that spaces out multiplications, or the test before it | 1,283 | |
| an addition or subtraction that did not set the flags now does | | 8,340 |
| signed for unsigned, or the reverse, in a vector product or shift | | 7,528 |
| an address computed by lea | 2,801 | |
| a load or a store | 1,623 | 3,707 |
| a register set to a fixed value | 1,098 | 2,845 |
| a word of a table of constants | 1,387 | 4,625 |
| an addition or subtraction with carry; on AArch64 also flags no longer set | 383 | 2,006 |
| any other | 4,865 | 10,473 |

A change of the first form leaves the product as it is on Neoverse V2, and a change of the second form concerns only timing. For the other forms, the form does not determine what a change does. Such a change may have no effect, break a property that results do not show, such as a cleared register, or give wrong results on inputs that the cases do not include. The lists are not sorted further. Changes to carries are the likeliest to be of the last kind. Other tests aim at them, and these tests are not part of this measure: [carry_test.c](../../code/small/tests/carry_test.c) on x86-64 and the tests of [the generator](../../code/small/gen/README.md) on the AArch64 text. [Planted faults](../differential/README.md#planted-faults) show on a sample what these tests add.

The lists also name the instructions that the first case for each routine and division does not run. There are 168 to 531 of them for each word. These are not changed. More than three in four of them are in the [handlers](../../code/small/MACHINE.md#bytecode-programs) that enter the routines, which several words share.
