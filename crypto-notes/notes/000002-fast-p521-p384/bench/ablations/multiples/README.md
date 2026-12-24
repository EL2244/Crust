# Tables of odd multiples

This experiment times ECDH on P-384 and P-521 with six-bit windows over one table of the odd multiples $P, 3P, \dots, 63P$, and varies the program that makes the table. The call takes 2 to 3% longer with co-Z additions of $2P$ (344 multiplications) than with a plan [in levels](../../../writeup/03-addition.md#tables-of-odd-multiples) (215 multiplications). The plans of 215, 212 and 211 multiplications give times within 1% of each other. A table made as a comb, from signed sums of $P, 2P, \dots, 32P$, takes 2 to 4% longer. The experiment is one of the [ablations](../README.md) of [this note](../../../README.md).

    CORES=0-7 sh run.sh my-machine   # Linux; three minutes

Each entry is a time divided by the time with the plan of 215, for calls back to back, and is given as a range over [Ice Lake](../results/ice-lake/multiples.csv), [Granite Rapids](../results/granite-rapids/multiples.csv) and [Zen 4](../results/zen-4/multiples.csv). Entries are medians of nine processes; their ratios range over less than 0.02 in most rows and up to 0.07.

| table | ECDH: mulx, P-384 | P-521 | portable, P-384 | P-521 | table alone, all four |
|---|---|---|---|---|---|
| co-Z additions | 1.03 | 1.02 to 1.03 | 1.02 to 1.03 | 1.02 | 1.33 to 1.42 |
| [212](../../../formulas/catalogue/common/table-32-chain-212.formula) | 1.00 | 1.00 | 1.00 | 1.00 | 0.99 to 1.00 |
| [211](../../../formulas/catalogue/common/table-32-chain-211.formula) | 1.00 | 1.00 to 1.01 | 1.00 | 1.00 | 0.99 to 1.01 |
| comb | 1.03 to 1.04 | 1.02 | 1.03 to 1.04 | 1.03 to 1.04 | 1.27 to 1.64 |

The call is ECDH of the [C implementation](../../../code/small/C.md#other-methods-and-layouts) with the method SEVEN (one table, doublings in seven multiplications), which runs as [bytecode](../../../code/small/MACHINE.md#bytecode-programs).

[lists.py](lists.py) turns [the plan of 215](../../../formulas/catalogue/common/table-32-chain-215.formula), the two other plans and [the co-Z chain](../../../formulas/catalogue/common/table-16-coz.formula), extended to 32 entries, into lists of instructions, one for each product, sum and difference in the order of the formula, and it checks the counts. [multiples.h](multiples.h) executes a list on the point at its [random scale](../../../writeup/04-variable-base.md#random-scale), which adds eight multiplications to each list. The lists have 609 instructions for the co-Z chain, 470 for the plans of 215 and 212, and 485 for the plan of 211, whose extra sums use up what it saves.

The row *comb* is the table that the method makes itself, with the program that ECDH uses for the six bases of its comb (387 multiplications counting the scale). *Table alone* includes the check of the point, the scale and the writing of the entries, which all forms share.

[test.c](test.c) compares ECDH under each list with ECDH by the default method on every backend that the processor runs, and [the reader](../../../code/small/tests/follow.h) of the implementation's tests checks the programs. A list in which the operands of one difference are swapped must fail.

## Limits

- The doublings and additions of the windows incur the cost of the interpreter for each sum and product, as the tables do. In a [routine](../../../code/small/MACHINE.md#routines) both take less time.
- A window costs six doublings and an addition, which are 6·7 + 11 = 53 multiplications. Counted without the inversion, the co-Z chain adds 129 multiplications to 63·53 + 215 = 3,554 on P-384 (3.6%) and to 86·53 + 215 = 4,773 on P-521 (2.7%).
- The check of the point also enters the [slope plane](../../../writeup/02-doubling.md#the-slope-plane), which only the row *comb* uses.
- Lists work on one element at a time, so backends with lanes are tested but not timed.
