# Round counts for four lanes

A four-lane vector unit carries out four field multiplications in parallel. On such a unit, the cost of a chain of doublings and additions reduces to the number of *rounds* of four multiplications that the chain needs. Schedules of that sort make up most of the family `lanes` in the [formula catalogue](../../README.md) of [this note](../../../README.md) on P-384 and P-521. Let R be an accumulator in [tangent coordinates](../../../writeup/02-doubling.md#tangent-coordinates), which add the numerator of the tangent slope to Jacobian coordinates, and T an affine table entry. Whenever k is at least 3, outside the [exceptional cases](../../../writeup/06-exceptions.md#reduction-to-integers) (inputs on which a formula fails, among them equal or opposite operands), the window 2^k R + T admits a schedule of ⌈5 k / 2⌉ + 2 rounds for any curve coefficient a, and of one round fewer when k is odd and a = -3. For 16 R + T this gives twelve rounds. None of these schedules is specific to P-384 or P-521.

For each window, the tables give the smallest round count attained in the formula catalogue, by a schedule [proved in Lean](#the-counts-reached). They also give the outcome of asking a constraint solver (CP-SAT) for a schedule one round shorter. A "none" entry means that no choice from [one of two lists of alternatives](#the-solver-runs) admits such a schedule. The list *chords* appends one or two chord additions to the doublings, and the list *parabola* fuses the last doubling with the addition, making one step through a parabola. A "none" entry is not a lower bound.

Unless a cell says otherwise, each "none" in a chords column holds for any a, for a = -3 and, for affine entries, for a = -3 c^2 (-3 times a square), with either one chord or two. In the parabola runs for the steps 2 R + T and 2 R + B, the state that each step passes to the next keeps no tangent, and the results hold for any a. A blank cell means that the solver was not run for that case.

## Affine entry T

| window | rounds reached | by | one round less: chords | one round less: parabola (a = -3) |
|---|---|---|---|---|
| 2 R + T | 5 | `step-5r4` (any a, no tangent), `dbladd-5r4-full` (a = -3) | none in 4 | none in 4 |
| two steps R <- 2 R + T | 9 | `step2-9r4` (any a) | | none in 8 |
| 4 R + T | 7 (a = -3 c^2), 8 (any a) | `quad-add-7r4`, `win4-sub-7r4`, `win4-sub-7r4-twice` (a = -3); `win4-add-8r4-w` | none in 6; none in 7 for any a | none in 6 |
| 8 R + T | 9 (a = -3), 10 (any a) | `win8-add-9r4`; `win8-add-10r4-twice` | none in 9, also for a = -3 | none in 8; none in 9 for a = -3 c^2 with c not 1 |
| 16 R + T | 12 | `win16-add-12r4` (any a), `win16-sub-12r4` (a = -3 c^2) | none in 11; none in 12 with one chord | none in 11 |
| 32 R + T | 14 (a = -3), 15 (any a) | `win32-add-14r4`; `win32-add-15r4-open`, `win32-add-15r4-twice` | none in 14, also for a = -3 | none in 13; none in 14 for a = -3 c^2 with c not 1 |
| 64 R + T | 17 | `win64-sub-17r4-twice` (any a), `win64-sub-17r4` (a = -3) | none in 16 with two chords; none in 17 with one chord | none in 16 |
| 128 R + T | 19 (a = -3), 20 (any a) | `win128-add-19r4`; `win128-full-20r4-twice` with the entry's denominator 1 | none in 19 (any a, a = -3) | none in 18 |
| 256 R + T | 22 | `dbl2-alternating-11m6s` twice, then `win16-add-12r4` (any a; [Lean](../../../proofs/NistP/Formulas/Windows.lean)) | none in 21 with two chords; none in 22 with one chord (any a, a = -3) | none in 21 |
| 16 R + T1 + T2 + T3 | 18 | `win16-add3-18r4` | none in 17 (any a) | |

In the case of any a (no assumption on a), the chords list offers no five-round schedule for a doubling and a chord that also updates the tangent. `dbladd-5r4` reaches five rounds for any a, but it leaves its denominator as two separate factors: a loop built from it has 21 multiplications, one more than five rounds hold.

## Entry B with a denominator of its own (its square and cube given)

| window | rounds reached | by | one round less: chords | one round less: parabola (a = -3) |
|---|---|---|---|---|
| 2 R + B | 6 | `join-6r4`, `join-squares-6r4` | none in 5 | none in 5 |
| two steps R <- 2 R + B | 11 | `join2-11r4` | | none in 10 |
| 4 R + B | 8 | `win4-full-8r4`, `win4-full-8r4-twice` | none in 7 | none in 7 |
| 8 R + B | 10 | `win8-full-10r4-twice` | none in 9; none in 10 with one chord | none in 9 |
| 16 R + B | 13 | `win16-full-13r4` | none in 12 | none in 12 |
| 32 R + B | 15 | `win32-full-15r4-twice` | none in 14; none in 15 with one chord | none in 14 |
| 64 R + B | 18 | `win64-full-18r4` | none in 17 | |
| 128 R + B | 20 | `win128-full-20r4-twice` | none in 19 | |
| 256 R + B | 23 | `win256-full-23r4` | none in 22 | none in 22 |

## Rounds, multiplications and squarings

These schedules complete two doublings, beginning and ending in tangent coordinates, in five rounds (`dbl2-alternating-11m6s` in [doubling](../doubling/README.md)). Any window that starts from these coordinates, without overlapping iterations (each window finishing before the next begins), therefore grows by two bits for every five rounds. Applied to the rows for 8 R + T and 16 R + T, this gives the counts stated at the top for every k of 3 or more, all of them without overlapping iterations ([Lean](../../../proofs/NistP/Formulas/Windows.lean)). A chord following an even number of doublings adds three rounds, giving 8 for 4 R + T and 4 R + B and 13 for 16 R + T and 16 R + B. Replacing the last doubling with a second chord, or with the step through a parabola, saves one round for some k.

The shorter schedules have more multiplications: 16 R + T takes 39 multiplications in 15 rounds, 41 in 14, 44 in 13 and 47 in 12 (`win16-add-15r4`, `-14r4`, `-13r4`, `-12r4`).

If squarings cost less than general multiplications, the number of rounds made up of squarings alone also counts. 16 R + T admits a thirteen-round schedule with six such rounds for any a (`win16-add-13r4-sq6`), and thirteen-round schedules with seven for a = -3 (`win16-add-squares-13r4`) and for a = -3 c^2 (`win16-sub-13r4-sq7`, with halvings). For a = -3 there is also a fifteen-round schedule of 32 R + T with eight (`win32-sub-15r4-sq8`). These counts come from `tools/check.py` rather than from Lean.

Each occupied lane of a round costs something in machine code, since its operands must be moved into place and carried. Hence the schedule with the fewest rounds is not always the fastest. The column "status" of [the table](README.md) shows which schedules our code runs.

## The counts reached

Each count is derived from a formula of the family `lanes`, or, in one row, from a sequence of formulas. None of the counts depends on the solver. Lean proves both that each formula is correct (in the file named after it under [Lanes/](../../../proofs/NistP/Formulas/Lanes/)) and that its multiplications can be arranged into the stated rounds (`rounds`, in [Schedules.lean](../../../proofs/NistP/Formulas/Schedules.lean); [RoundsSound.lean](../../../proofs/NistP/Formulas/RoundsSound.lean) proves what follows from a successful check of the round marks, the comments that assign lines to rounds). Each of these formulas returns its output in the same coordinates as its input, up to free factors (small constants that cost no multiplication: `win16-sub-12r4` reads Y and returns 2 Y), so that the formula can be iterated. Some formulas give the negative of 2^k R, of the entry or of both. The count for a loop whose iterations overlap is its period. No lane of a round is spent on additions, or on multiplications and divisions by small numbers.

## The solver runs

The solver gets a list of alternative expressions for every quantity. Here N = 2 Y and g = N^2, L is the numerator of the tangent slope, and D = L^2 - 3 X g. Among other things, the alternatives let it choose between N' = 2 L D + g^2 and N' = 2 L^3 + g (g - 6 L X), between a general multiplication and a squaring, and, for a = -3 and a = -3 c^2, between computing the tangent from a line and computing it from the curve equation. The solver picks one alternative for every quantity it needs and assigns all multiplications to rounds of up to four, within a loop whose iterations may overlap.

In the tables, "none" says that no choice from the list has a schedule with start times in the range the solver's model allows. Such an entry is no lower bound on the count, as the solver and its model are both unverified and no list is complete. The chords list described below has no nine-round schedule for 8 R + T and no fourteen-round one for 32 R + T, yet the parabola list has both for a = -3.

The two lists live in [search/](../../search/). The chords list (`chords.py`, `chords_many.py`) follows the doublings with one chord or with two chords that compute (2^(k-1) R + T) + 2^(k-1) R. The parabola list (`parabola.py`) merges the last doubling and the addition into one step, modelled on `step-5r4`. Both lists omit the [slope plane](../../../writeup/02-doubling.md#the-slope-plane), the representation in which a doubling takes two rounds. The command behind every cell is in [runs.txt](../../search/runs.txt), and [answers.txt](../../search/out/answers.txt) lists the answers with their times. [cells.py](../../search/cells.py) checks the tables against them.

## Earlier work

Parallel point formulas for prime fields have been published by Aoki, Hoshino, Kobayashi and Oguro (ISC 2001, cited through Longa), Izu and Takagi (ICICS 2002), Fischer, Giraud, Knudsen and Seifert (ePrint 2002/007, whose ladder step takes ten rounds of two), Mishra (ePrint 2004/191, on pipelined overlap of operations) and Longa (ePrint 2008/100, where a doubling fits in three rounds and a mixed addition in four on four multipliers).
