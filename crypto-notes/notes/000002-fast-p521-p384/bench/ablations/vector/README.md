# Vector kernels from formulas

The generator in this directory builds test kernels for comparing the formulas and field representations of [this note](../../../README.md) in vector code on P-384 and P-521. A kernel is a loop without calls, and all kernels are given equal search effort. The generator takes a formula from the [formula catalogue](../../../formulas/), makes it the body of a loop, and emits it for a *field engine*, which consists of a prime, a multiplier (IFMA, 32-bit integer or double-precision), limbs and an assignment of elements to lanes. The operation graph that a kernel computes is its *form*. All forms use identical multiplications, carry propagation, planner and schedule search. The planner assigns every multiplication a lane and a round, that is, a set of mutually independent multiplications performed simultaneously. The assembly of the [C and Rust implementations](../../../code/small/README.md) cannot be used for such comparisons, since each of its loops is written and ordered for the one formula that it runs.

The results, for Ice Lake, Granite Rapids, Zen 4 and Zen 5, are discussed in chapters [2](../../../writeup/02-doubling.md#comparison-and-measurements), [3](../../../writeup/03-addition.md), [10](../../../writeup/10-field-vector.md) and [12](../../../writeup/12-search-measure.md#operation-counts-as-predictors). Forms separated by less than roughly 5% are [not ranked](#limits). There are tests for the kernels but no proofs.

The table below draws its doublings from chapter 2. [Tangent coordinates](../../../writeup/02-doubling.md#tangent-coordinates) add the numerator of the tangent slope to the Jacobian ones. The seven-multiplication forms are doublings in these coordinates that cost [seven multiplications](../../../writeup/02-doubling.md#seven-multiplications). The [five-round double doubling](../../../writeup/02-doubling.md#four-lanes) computes two doublings in five rounds of four lanes. The [slope plane](../../../writeup/02-doubling.md#the-slope-plane), a representation suited to long chains of doublings, needs two rounds of four multiplications per doubling.

| comparison | forms |
|---|---|
| doubling, family | textbook (with modified Jacobian), tangent coordinates (with the five-round double doubling), seven multiplications, the [2M + 6S forms](../../../writeup/02-doubling.md#two-lanes) and the slope plane, on one chain of dependent doublings and in the lane assignments that suit each best; *doubling* has a row for each of these five kinds, *family* for each [family](#comparability) of formulas |
| points, additions | the doublings of the first row, without the five-round double doubling and the slope plane, and five additions (mixed Jacobian, XYZZ, [sequential](../../../writeup/03-addition.md#sequential-additions), [levels](../../../writeup/03-addition.md#levels-and-trees) of two sums, complete), on eight independent points |
| fields | P-384 with folding or Montgomery reduction; P-521 in ten, eleven or twelve limbs, with or without Karatsuba levels; one element per lane |
| chains | multiplications, independent and dependent, for each lane assignment |
| squarings | P-521 on eleven limbs in 66 limb products and in [56 limb products](../../../writeup/10-field-vector.md#scaling-carries-squaring-and-the-limit-of-the-method), and on [ten limbs](../../../writeup/10-field-vector.md#p-521-in-ten-52-bit-limbs) in 55 limb products |
| merges, bounds | the [merge](../../../writeup/10-field-vector.md#operand-bounds-and-port-assignment) of the low and high sums of a column: on P-521 by a shift and an addition, by starting the low sum from the shifted high sum, or by a multiply-add; on P-384 by a multiply-add in as many columns as the bounds of the factors allow |
| folds | P-384 with [fold and carry in one step](../../../writeup/10-field-vector.md#p-384-in-eight-48-bit-limbs) or with the fold by multiply-adds |
| across | dependent P-521 squarings with an element across lanes, by [limb windows](../../../writeup/10-field-vector.md#p-521-with-limb-windows) (four neighbouring limbs cut from two registers), by broadcast limbs or as halves of five limbs in adjacent lanes (cycles for a register of two), and with one element per lane |
| integers | P-521 on [eighteen limbs of 29 bits](../../../writeup/10-field-vector.md#eighteen-29-bit-limbs) in 162, 216 and 324 limb products, and the squaring in 135 limb products |
| open | four more seven-multiplication doublings for eight independent points on P-521, two written so that squares are summed before they are carried and two written so that nearly all terms are added, compared with the second seven-multiplication form |
| splits | products and squarings in floating point, with one element per lane. On P-384 the limb products are split by [two constants](../../../writeup/10-field-vector.md#splitting-with-two-constants), in [chained columns](../../../writeup/10-field-vector.md#chained-columns) or on [offset limbs](../../../writeup/10-field-vector.md#offset-limbs), with two, one or no levels of Karatsuba, and the cross products of a squaring are doubled by lower constants or by a doubled factor. On P-521 there are chained columns with up to two Toeplitz levels, and 29-bit integers alongside them. Dependent products use two lanes per element (cycles for four). |
| orders | five kernels, each in the generator's order, after list scheduling, after annealing on a model, and after the timed search, which chooses the order, registers and encodings of the instructions by timing |

    sh run.sh MACHINE        # SEEDS=3 SECONDS_EACH=150; one search to each core that the process may use; 27 core-hours

Running it requires Python 3 with numpy and scipy, gcc, binutils and x86-64 Linux. Results are written to `../results/MACHINE/vector.csv`, with one row per form (reporting whichever of that form's kernels has the lowest median time across seeds), and to `vector-kernels.csv`, with one row per search. Cycle counts are given per operation, that is, per element or per point.

## Comparability

Within a comparison, every plan comes from a search of equal effort that uses the costs of Ice Lake and the engine options for Intel cores, whichever core the plan then runs on. For doublings, points and additions, the search runs 7,000 steps for each formula of a family (a group of related formulas in races.py) and up to 24,000 steps for the two best formulas. Both numbers are counted per eight multiplications of the formula. Single multiplications are searched for 2,000 steps, and each doubling of *open* has two searches of 7,000 steps. The [schedule search](../search/README.md) finds the schedules, spending for each seed 20 seconds on list schedules, ranked by timing, and 150 seconds on timed search (45 for single multiplications). Finally, all kernels of a comparison, curve and width are timed together, interleaved, in five processes that start from fresh copies; samples taken while the SMT sibling thread is not idle are discarded.

## Limits

- Three to five seeds (column `runs`) are not enough to rank forms that differ by less than about 5%, because the standard deviation of a single search is around 2%. It ranges from 1.5% on Zen 5 to 2.2% on Ice Lake and is 3.4% in the setting [AVX2](../../../writeup/01-problem.md#multipliers-and-backends). The file [spread.csv](../results/spread.csv), written by spread.py, has these figures for the 226 kernels of the first four rows of the table. One of those kernels, a mixed addition for P-521 in IFMA-512, has no timing on Granite Rapids.
- Some kernels have a larger spread (column `spread`), and a form searched in two comparisons can differ between them by 8 or 9%. The product on 29-bit integers on Ice Lake takes 52.1 cycles in *integers* and 56.3 cycles in *splits*. The squaring by limb windows on Zen 4 takes 45.4 cycles in *chains* and 49.5 cycles in *across*.
- Equal search time for all forms gives the shorter loop an advantage.
- Since no loop contains an entry into its coordinates, an exit from them or a table, costs arising from the rest of a call are missing: the slope plane has no addition, and the textbook forms need the curve's constant.
- Dense kernels may reduce the clock speed on Intel cores. When the timer (loops.c) has no cycle counter, it reads the frequency from a clock probe, which is a chain of additions timed right after each sample as in the [benchmark program](../../README.md), and if the clock drops there, cycle counts may be wrong by one frequency level. For that reason each form's ratio to its baseline (the form it is compared with) is computed from time, and the column `ratio_cycles` gives the ratio in cycles. Time has the opposite fault when two forms run at different levels. On Ice Lake, the squaring on offset limbs in AVX-512F (*splits*) has the ratio 0.78 in time and the ratio 0.95 in cycles.
- The search may split and join sums of integers, so in *merges* the form by a shift and an addition and the form that starts the low sum from the shifted high sum turn into each other.
- XYZZ additions have no row for P-521, where the allocation of registers fails.

## Tests

When they are written, the kernels are tested against their formulas in the field, each with a control that must fail (on hosts with IFMA), and they are tested again after scheduling. A failure ends the run. Interval arithmetic shows that the ranges of the kernels are invariant over the loop.

## Files

The head of each script gives its command.

| file | content |
|---|---|
| program.py, more/catalogue | a formula written as products of linear forms and unrolled across the iterations of the loop; five field operations in the format of the catalogue, used only here |
| plan.py, moves.py, moves.c | the round and lane given to each multiplication, the sums that are carried, and the moves of operands between lanes; annealed on modelled costs |
| engine.py, engines.py, ifma\*.py, rows521.py, ten521.py, mont384.py | the IFMA engines |
| int29\*.py, halves58.py; fp.py, doubles.py, bands.c, fma\*.py, pairs.py | engines built on 32-bit multiplications; engines in double-precision floating point |
| circuit.py, circuit.c, circuits.json | short programs of additions for the columns of a product |
| ssa.py, emit.py, alloc.py, realise.py, solve.py | instruction graphs that track a range for each lane; their text, port bounds and a simple allocation of registers; the starting constants of accumulators |
| races.py, sweep.py, fields.py, plans.jsonl | the formulas and engines under comparison; the searches for plans; the plans those searches found |
| gen.py, show.py, native.py, loops.c, run.py | a kernel from the command line; a plan printed readably; the test; the timer; the complete run |
| spread.py, gains.py, carried.py | the scatter of the searches; the gains that a search records against the gain it makes; schedules searched on one machine and timed on another. The stored gains.csv and carried.csv cover the four IFMA kernels of `orders`, which run.py's `--only` selects, on Ice Lake, Granite Rapids and Zen 4 |
| jumps.py | searched kernels with and without their [jumps to the next instruction](../../../writeup/11-machine.md#instruction-decoding); jumps.csv covers twelve doublings, two searches each, on Ice Lake, Sapphire Rapids and Granite Rapids |
| heat.py, burst.c | searches aimed at a share of the [threshold of the clock](../../../writeup/11-machine.md#scope-of-the-rule), and the clock after a call of each kernel, on Ice Lake, Sapphire Rapids and Granite Rapids |

The rows of heat.csv hold medians over five processes. The share 9, which is nine times the threshold, is a search without an aim. `count` is the weighted count for a turn of the loop, `cycles` is the number of cycles that a turn takes in a long loop, and `count_over_threshold` is their ratio over the threshold. `call` and `lost` are [cycles at the scalar clock](../../../writeup/01-problem.md#timing-settings), where `lost` counts the cycles lost by the work after the call. `level` is the mean of the low readings as a fraction of the full clock, or 1 if the clock did not fall, and `low_until_us` is the time of the last low reading.
