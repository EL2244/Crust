# Test kernels for AArch64

These programs compare ways to multiply modulo the primes of P-384 and P-521 on 64-bit Arm, for chapters [9](../../../writeup/09-field-scalar.md#64-bit-arm) and [10](../../../writeup/10-field-vector.md#neon-and-sve2) of [this note](../../../README.md). Each program that run.sh times, other than row.py, writes test kernels in assembly (single products or doublings), tests them against integers, with words and limbs at the ends of their ranges, and times them in a loop. They use none of the note's other code.

    sh run.sh "Neoverse V2" 3      # a name for the rows and a processor number; five minutes; prints rows of ../../results/tuning/arm.csv
    python3 table.py               # fails if the table below differs from arm.csv; --write replaces it
    for i in $(seq 12); do taskset -c 3 python3 limbs48.py | sed "s/^/Neoverse V2,$i,/"; done      # rows of arm-spread.csv

They need AArch64 Linux, a C compiler and Python 3.10. run.sh first checks that the tests fail on planted faults; scalar384.py also drops, one by one, each carry of Montgomery's reduction and of the products built from 27 and from 18 word products. In the names of rows, `apart` denotes independent products and `chain` denotes products that depend on each other. A *word product* is the product of two 64-bit words, computed with `mul` and `umulh` or `smulh`; a *fold* replaces a multiple of $2^{384}$ by shifted copies of its high words ([chapter 9](../../../writeup/09-field-scalar.md#reduction-for-p-384)).

| file | what |
|---|---|
| scalar384.py, words.py | P-384 in six words: products and a doubling ([dbl-lagged-4m4s](../../../formulas/catalogue/doubling/dbl-lagged-4m4s.formula)) with [36, 27 or 18 word products](../../../writeup/09-field-scalar.md#six-words-for-p-384) in each multiplication, reduced by two folds or by Montgomery's method in steps of one word, by shifts and additions (s2n-bignum also forms the quotient by shifts) |
| limbs48.py | P-384 in eight limbs of 48 bits: word products in general registers, folds and carries in NEON; the same doubling, and a second doubling with seven multiplications ([dbl-tangent-uvf-4m3s](../../../formulas/catalogue/doubling/dbl-tangent-uvf-4m3s.formula)) |
| neon384.py, limbs28.py | P-384 in fourteen limbs of 28 bits: a doubling ([dbl-six-2m6s](../../../formulas/catalogue/doubling/dbl-six-2m6s.formula)) done entirely in NEON, or shared, with two of its eight multiplications in general registers |
| words521.py | P-521 in nine limbs: products with 81, [54](../../../writeup/09-field-scalar.md#three-way-splitting) and [36](../../../writeup/09-field-scalar.md#further-reductions-in-the-number-of-word-products) word products, and squarings |
| row.py | one row of a product: 12 multiply instructions beside 13 additions in two carry chains |
| emit.py, timer.py | dependences, instruction order, register allocation and text; cycles by a chain of additions |

The orders of instructions come from rules or a model, and the name of a row ends with the settings of its order. In six words the carry chains of a reduction alternate with those of an independent product (`weave`; single products are left as written). In eight limbs the vector work is spread over the next product. In fourteen limbs the order comes from list scheduling on a model of Neoverse N1 or V2 (`arrange`), and a row of arm.csv gives the fastest of six orders.

## Results

The table gives cycles for one doubling on P-384 from [arm.csv](../../results/tuning/arm.csv); each row of the file is the median of three processes on one shared host per core. The table reports the fastest order timed, chosen from three orders in six words and in eight limbs and from 192 (32 rows of six) in fourteen limbs. In fourteen limbs the median row is up to 9% slower than the fastest, so this choice favours the last two lines over the others.

<!-- table -->
| | Neoverse N1 | Neoverse V1 | Neoverse V2 | Neoverse N3 |
|---|--:|--:|--:|--:|
| six words, 36 word products, folds | 1,598 | 486 | 467 | 607 |
| six words, 27 word products, folds | 1,355 | 496 | 468 | 586 |
| six words, 18 word products, folds | 1,103 | 558 | 516 | 608 |
| six words, 36 word products, Montgomery | 1,601 | 567 | 520 | 663 |
| six words, 27 word products, Montgomery | 1,359 | 567 | 519 | 650 |
| six words, 18 word products, Montgomery | 1,138 | 625 | 566 | 662 |
| eight limbs, eight multiplications | 2,357 | 461 | 448 | 471 |
| eight limbs, seven multiplications | 2,103 | 421 | 402 | 445 |
| fourteen limbs, NEON alone | 842 | 501 | 484 | 801 |
| fourteen limbs, shared | 610 | 421 | 406 | 585 |

- *Word products.* On P-384, fewer word products save time on N1, whose multiplier takes seven cycles per word product. With folds, 27 word products add 2% to the time on V1, leave it unchanged on V2 and save 3.5% on N3, while 18 word products add 15% on V1 and 10% on V2 and leave the time unchanged on N3. The code for 27 and for 18 word products is the fastest of several arrangements timed on these cores, but the code for 36 was not chosen in this way.
- *Reduction.* On N1, Montgomery's reduction is as fast as the folds at 36 and at 27 word products, counts at which the multiplier bounds both, and it is 3% slower at 18. On the other cores it is 9 to 17% slower.
- *P-521* (rows of arm.csv). Its limbs have spare bits, and a product in 36 word products takes from 0.46 of the time of a product in 81 on N1 to 0.82 of that time on N3.
- *One row of a product* (row.py). On V1, V2 and N3 it takes 9.3 to 9.4 cycles, while its multiplications on their own take about 6 cycles and its additions on their own take 5 to 6.

In twelve processes of limbs48.py, one order of the doubling in seven multiplications varies by 5.5% on V2, while the other rows on V2 vary by at most 1.4% and all rows on V1 and N3 vary by at most 0.3% ([arm-spread.csv](../../results/tuning/arm-spread.csv)).
