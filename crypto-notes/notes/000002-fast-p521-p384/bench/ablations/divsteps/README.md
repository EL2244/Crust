# Divsteps in the C implementation

These programs time the inversions of [chapter 7](../../../writeup/07-inversion.md) of [this note](../../../README.md) on P-384 and P-521, in the [C implementation](../../../code/small/README.md). They compare forms of the divstep in a loop by themselves and inside the inversion of the [backend](../../../code/small/MACHINE.md#backends) ifma, and they run a variable-time inversion whose result is checked by one multiplication. Running them requires Linux on an x86-64 core with IFMA, a C compiler, binutils and Python 3.9, and Go for [the generator](../../../code/small/gen/README.md).

    CORES="2 3" sh run.sh MACHINE        # writes ../results/MACHINE/divsteps.csv; five minutes, half an hour if orders are searched

When the instructions of every form are ordered by [the same searches](#forms-of-the-step), an inversion by [half-delta](../../../writeup/07-inversion.md#divsteps) steps takes 1.16 to 1.19 times as long as one by [period-three](../../../writeup/07-inversion.md#the-period-three-rule) steps on Ice Lake and Granite Rapids. On Zen 4 it takes 1.03 to 1.05 times as long, a difference only slightly larger than the scatter of the searches (up to 3%). The vector instructions, which [update the multi-word values](../../../writeup/07-inversion.md#interleaving-the-update) between the steps of the next batch, add at most 7% to the cycles of a batch in the stored assembly; in the best orders that the searches found, they add at most 8% under period three and at most 11% under half-delta.

## Forms of the step

Four forms of the step are written by [forms.py](forms.py). Two follow the [half-delta rule](../../../writeup/07-inversion.md#divsteps), one in ten instructions and one in thirteen without `bzhi`. The other two follow the [period-three rule](../../../writeup/07-inversion.md#divsteps-with-public-signs). One of them holds the counter and its negative in one word, and the other, like the shared assembly, has the counter in a byte. To place a form in the inversion, the script replaces the steps in the text written by the generator under `PLAIN=1`, in the generator's own order. It retains the vector instructions and the [hand-overs](../../../writeup/07-inversion.md#packing-the-matrix) between inner batches, and spreads the vector instructions evenly among the steps. The byte form keeps the last step of each batch, which caps the counter so that it fits the byte. All forms run batches of 51 steps: 20 on P-384 and 27 on P-521 under period three, 18 and 24 under half-delta.

The order of the instructions matters as much as the form, so the same searches are run for every form on the core. A local search shifts instructions within six steps, and the order it finds for those steps then repeats. It runs three times on just the steps and three times on the whole batch. Starting from the best of these, [the search that ordered the code](../../../code/small/tools/order/) then runs twice for four minutes, free to move any instruction of the loop. The eight orders that the searches found are in [orders/](orders/). A row for a form gives the best order of that form on that core. For the comparison *step*, this is the best of the first three; otherwise, it is the best of all eight orders and of the order as written.

The two searches of the whole loop end within 3% of each other, and within 4 to 12% for the step in thirteen instructions. They always include the vector instructions of the loop, so a batch without them can be the slower one. The rows named *the code* time the loop in [asm/](../../../code/small/asm/machine_x86_64.S), which has the same order on every core. On the Intel cores it takes 1% longer than the best order of the byte form, and on Zen 4 it takes 10% longer.

## A checked candidate

[checked.h](checked.h) inverts a [public number](../../../writeup/07-inversion.md#square-roots-and-public-values) modulo $p$ or $n$ by a binary GCD in blocks of 62 halvings. The GCD makes each decision from the top and bottom words and from nothing else, and its state and matrices are those of [VartimeDefs.lean](../../../proofs/NistP/Inversion/VartimeDefs.lean) ([theorems](../../../proofs/NistP/Inversion/Vartime.lean)). A wrong comparison spoils the result. One multiplication checks it, and a candidate that the check refuses is replaced by the result of the portable inversion. This inversion is compiled C except for one line of conditional moves. The comparison is with divsteps that leave their loop at $g=0$. With the check counted, it takes 0.5 to 0.6 of their time in portable, 0.8 to 1.0 of their time in mulx, and 1.4 to 1.7 times their time in ifma (Ice Lake, Granite Rapids and Zen 4).

## Rows

| comparison | rows |
|---|---|
| step | six steps in a loop, cycles for one |
| rule | for each form, the inversion of ifma modulo $p$ with that form, over the code |
| batch | one turn of its loop, from the difference between two counts of turns, with and without the vector instructions |
| gain | half-delta over the better period-three form, as run and computed for batches that fit half-delta (17 batches of 52 steps on P-384, 24 batches of 50 steps on P-521); the step in thirteen instructions over the step in ten |
| scatter | of the two searches of the whole loop, the slower over the quicker |
| order | the generator's order over the stored order, for each inversion in assembly, and the generator's order over the best order found on the core |
| pair, divide | pair: two inversions, modulo $p$ and modulo $n$, one after the other and [jointly](../../../writeup/07-inversion.md#paired-inversions) in 256 and 512 bits, the way signing runs them without a routine (in 256 bits P-384 has eight limbs here and eleven in a single inversion); divide: a [division](../../../writeup/07-inversion.md#division) |
| backend, call, share | backend: one inversion in a chain of ten, for each backend; call: whole calls, for each backend; share: the first over the second (signing has two inversions). *ifma* has the [routines](../../../code/small/MACHINE.md#routines) of the core, and the other backends run no routines |
| power | as many dependent squarings as the prime has bits (a chain of `SQR` on one element) over the inversion; each `SQR` carries the cost of decoding, loads and stores, and in the vector backends it uses one lane |
| public, refused | public: on random numbers, the full count of steps, leaving the loop at $g=0$, and the checked candidate; refused: how many candidates the check refused |

Each figure is the median of five runs, which report the first decile of their samples and time the forms one after another. Core cycles come from the time-stamp counter, scaled by a chain of dependent multiplications, and on cores with two threads only samples taken on an unshared core are included ([cycles.h](cycles.h)).

## Tests

Before timing a loop of steps, [steps.c](steps.c) tests that the loop follows its rule, and requires the loop to differ from the other rule. [time.c](time.c) compares every inversion, except the forms without vector instructions, with the portable inversion, modulo $p$ and modulo $n$, on powers of two, their negatives, zero and random numbers, and requires a run with half the batches to fail. Pairs and divisions are tested on random numbers. The checked inversion is compared on 200,000 inputs for each modulus. For the negatives of powers of two, whose top words equal the top words of the modulus, some candidates must be refused, and for random numbers it may refuse at most 20 (it refuses about one in 100,000).
