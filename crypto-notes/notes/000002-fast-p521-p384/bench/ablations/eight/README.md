# Eight ECDH calls, one point per lane

This program runs ECDH on P-384 and P-521 for eight keys and eight points in one call, with [one point in each lane](../../../writeup/04-variable-base.md#eight-way-batches), and compares its time with the time of single calls of [the C implementation](../../../code/small/C.md). With the [comb](#forms) and IFMA at 512 bits, the time of one result is 0.70 to 0.81 of the time of a single call on Granite Rapids and Zen 5, and 0.85 to 0.94 of that time on Ice Lake and Zen 4. At 256 bits, one result takes 0.88 to 1.05 of that time on Ice Lake, Granite Rapids and Zen 4, since a single call already keeps four lanes busy.

It is one of the [ablations](../README.md) of [this note](../../../README.md). The file [eight.c](eight.c) writes [bytecode programs](../../../code/small/MACHINE.md#bytecode-programs) for the interpreter of the C implementation, without adding any assembly.

    sh run.sh my-machine   # Linux; ten minutes; writes ../results/my-machine/eight.csv

## Results

Each entry gives the time of one result divided by the time of a single call, back to back, on [Ice Lake](../results/ice-lake/eight.csv), [Granite Rapids](../results/granite-rapids/eight.csv), [Zen 4](../results/zen-4/eight.csv) and [Zen 5](../results/zen-5/eight.csv). In ifma, the widths are those of the programs for eight; the single call uses the settings and [routines](../../../code/small/MACHINE.md#routines) that detection chooses, with 512-bit loops on Zen 5. In the other [backends](../../../code/small/MACHINE.md#backends), the single call runs no routine, and avx2 is timed only on AMD's cores.

| backend | form | P-384: Ice Lake | Granite Rapids | Zen 4 | Zen 5 | P-521: Ice Lake | Granite Rapids | Zen 4 | Zen 5 |
|---|---|--:|--:|--:|--:|--:|--:|--:|--:|
| ifma, 512 bits | comb | 0.94 | 0.72 | 0.87 | 0.70 | 0.90 | 0.81 | 0.85 | 0.75 |
| ifma, 512 bits | windows in seven | 1.08 | 0.84 | 1.00 | 0.83 | 1.07 | 0.93 | 0.96 | 0.87 |
| ifma, 512 bits | windows in eight | 1.03 | 0.79 | 0.97 | 0.80 | 1.00 | 0.89 | 0.93 | 0.83 |
| ifma, 256 bits | comb | 1.03 | 0.92 | 0.92 | 1.17 | 0.96 | 1.05 | 0.88 | 1.25 |
| ifma, 256 bits | windows in seven | 1.21 | 1.07 | 1.04 | 1.36 | 1.13 | 1.22 | 1.00 | 1.42 |
| ifma, 256 bits | windows in eight | 1.16 | 1.02 | 1.00 | 1.30 | 1.07 | 1.15 | 0.96 | 1.37 |
| avx2 | comb |  |  | 0.87 | 0.85 |  |  | 0.77 | 0.75 |
| avx2 | windows in seven |  |  | 0.88 | 0.87 |  |  | 0.80 | 0.78 |
| avx2 | windows in eight |  |  | 0.91 | 0.90 |  |  | 0.81 | 0.79 |
| mulx | comb | 1.06 | 1.05 | 1.04 | 1.03 | 1.05 | 0.99 | 1.05 | 1.00 |
| mulx | windows in seven | 1.14 | 1.13 | 1.10 | 1.11 | 1.06 | 1.00 | 1.04 | 1.00 |
| mulx | windows in eight | 1.14 | 1.13 | 1.11 | 1.11 | 1.10 | 1.04 | 1.09 | 1.05 |
| portable | comb | 0.98 | 0.92 | 0.97 | 0.96 | 0.98 | 1.01 | 0.98 | 0.98 |
| portable | windows in seven | 1.10 | 1.01 | 1.09 | 1.07 | 1.01 | 1.03 | 1.00 | 1.01 |
| portable | windows in eight | 1.07 | 0.99 | 1.07 | 1.06 | 1.02 | 1.04 | 1.02 | 1.02 |

## Forms

The doublings and the chain are written for one point, using the functions of the C implementation. Each instruction is then widened to eight neighbouring elements. Each point has its own table of 32 entries, which is built and read as in a single call. The entries are read for one band of adjacent columns at a time and gathered into lanes. All results share one inversion, and the [random scale](../../../writeup/04-variable-base.md#random-scale) of all tables is derived from one seed. If a key or a point is refused, all eight results are refused.

- *comb*: [one sign per base](../../../writeup/04-variable-base.md#one-sign-per-base), as in a single call: 320 doublings on P-384 or 435 on P-521 in the [slope plane](../../../writeup/02-doubling.md#the-slope-plane), each taking eight multiplications, and 64 column steps 2R + T on P-384 or 87 on P-521, each taking 17.
- *windows*: [six-bit windows over one table](../../../writeup/04-variable-base.md#single-table-windowed-method), using the chains of the methods [SEVEN and EIGHT](../../../code/small/C.md#other-methods-and-layouts), whose doublings take seven and eight multiplications respectively.

The additions are those of the single calls, applied to the multiples of one point, so the arguments in [curve.c](../../../code/small/c/curve.c) and [windows.c](../../../code/small/c/windows.c) that no addition fails hold in each lane.

## Tests and timing

Each form is compared with eight calls of the portable code on 100 sets of inputs. These include the keys at both ends of the range, a single point used eight times, and, in each lane, a key or a point that must be refused. [follow.h](../../../code/small/tests/follow.h) comes from the tests of the C implementation. It reads each program before the program runs, checks the bounds of the interpreter and checks that no secret is left in an element. As a control, two of the multiples from which the tables are built (the teeth) are swapped, and the comparison must then fail. The programs are not proved, and they were not part of the [timing tests](../../ct/README.md).

The forms are timed in alternation in nine processes by [turns.h](../turns.h). Each form is timed after 3 ms of its own calls, so that it runs at the clock frequency that those calls produce.

## Limits

- Every sum and product is an instruction with its own loads, stores and carry, while the single call runs each doubling and each column step as one instruction (the handlers TWICE and STEP), or as a routine. That overhead weighs most on sums. So in vector backends the comb, which needs three subtractions per doubling, is faster than windows that need fewer multiplications, and in ifma the doubling in eight multiplications is faster than the one in seven. The [test kernels](../vector/README.md) compare the formulas on independent points without that overhead.
- In the backends without lanes (mulx and portable), the comb is no more than 6% above and no more than 8% below a single call.
- In avx2 on P-521 the single call runs no routine, so the gain is given relative to the [shared method](../../../writeup/01-problem.md#implementations). The routine for [k]P, with which ECDH [takes 1/1.35 of the time of the shared method](../shapes/README.md#routines-against-the-shared-method), is as fast as one of the eight results.
- On Granite Rapids the single call on P-384 has [fences](../../../code/small/MACHINE.md#settings-by-core) in TWICE, which cost it [6%](../orders/README.md#settings-of-other-cores). The programs for eight have none.
- The keys are read once for each band, so they must not change during a call.
- On Ice Lake, 512-bit products lower the clock. Counted in cycles, one result of the comb takes 0.75 of a single call on P-384 and 0.74 on P-521.
- On Zen 4, whose units are 256 bits wide, the ratios at 512 bits on P-384 vary from process to process over a span of about 0.15 of their median.
