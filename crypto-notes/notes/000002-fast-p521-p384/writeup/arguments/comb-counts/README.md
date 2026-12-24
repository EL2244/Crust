# Counts for combs and windows

The operation counts in this directory underlie the comparison of combs, their [columns](../../05-fixed-base.md#signed-combs) (one entry from each table of a comb) and windows in chapters [3](../../03-addition.md#alternatives), [4](../../04-variable-base.md#alternatives) and [5](../../05-fixed-base.md#summing-a-column) and in [appendix C](../../C-dead-ends.md#3-addition) of [this note](../../../README.md) on fast P-384 and P-521. The cycles and percentages in sections 3, 4, 5 and 8 of [out/counts.txt](out/counts.txt), the output of counts.py, are estimates: they put prices of single kernels on counted operations. Section 3 gives the cost of one way of spreading, over the lanes of vector registers, a [doubling as two sums](../../03-addition.md#doubling-as-two-sums), which evaluates $2R+A+B$ as $(R+A)+(R+B)$. It provides no lower bound. In section 2, columns are compared by cost per bit covered, with the first and last columns left out. None of the [layouts](../../04-variable-base.md#additions-on-and-off-the-chain) (arrangements of a comb's tables, teeth and columns) in sections 1 to 3 is checked here for exceptional scalars.

Running `sh run.sh` produces both files in [out](out/).

| file | content |
|---|---|
| [counts.py](counts.py) | the counts in [out/counts.txt](out/counts.txt), from the [formula catalogue](../../../formulas/README.md), the programs below, the text of the [shared assembly](../../../code/small/MACHINE.md) and [stored timings](../../../bench/ablations/results/) of test kernels |
| [forms.py](forms.py) | six ways to add up the columns of a comb with one multiplier, each run as a whole [k]G on P-384 and compared with the curve; the four tables are taken from [a routine](../../../code/small/gen/base384x.go), and counts.py compares that routine's count |
| [kernels.py](kernels.py) | operations of vector kernels written by the [generator](../../../bench/ablations/vector/README.md) of the [ablations](../../../bench/ablations/README.md) (timed comparisons of versions that differ in one choice), each tested against its formula ([out/kernels.csv](out/kernels.csv)) |
| [lanes.py](lanes.py) | a comb in eight lanes, with a tree in each lane or with one doubling done as two sums, run on points of P-384 |
| [catalogue](catalogue/standard/) | two pairs of field products used only here, in the format of the formula catalogue |
