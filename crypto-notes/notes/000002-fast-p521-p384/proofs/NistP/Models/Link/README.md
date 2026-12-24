# From field operations to points

`Link` is a checker, proved sound in Lean's kernel, that lifts a scalar multiplication from field operations to points. In [this note](../../../../README.md) on P-384 and P-521, it is applied to the [routines](../../Routines/README.md) for P-521 in the shared assembly of the C and Rust implementations, and to models of further ways of multiplying in the directories next to this one.

Seen modulo p, a routine that computes [k]P or [k]G for valid inputs is a list of steps (`Arith.Net.FStep`). A step is a program on field elements, a digit of the scalar or a selection. The checker is given α, β and an interval, and any list that passes the checker computes (αx + β)P for every scalar x in that interval except those listed as exceptional. Here x is the [recoded scalar](../../../tools-schedule/SCHEDULE.md#json), the number whose bits select the table entries. An exceptional scalar is one at which some point operation meets a case that its formula excludes, for example equal, opposite or infinite operands.

The checker makes numbered *statements* about elements and points, such as "these elements are Jacobian coordinates of this point", and *rules* link these statements. The modulus, n and the rules are parameters of the checker. The result assumes the following.

* The relation that each step asserts between its inputs and outputs holds.
* The rules and the facts given about the inputs (for instance, which point or which bits of the scalar they hold) are true.
* P is nonzero and of order n.
* `Laws` is true: the checker's modulus equals the field modulus, statements [0 to 2](#numbers-of-statements) have their listed meaning, the statements declared to imply a nonzero point do imply it, and a multiple of a nonzero point is zero only if n divides the factor.

Some of the checker's searches and reductions count down a step bound, and soundness is proved for every value of that bound. [Lean's kernel](../../../tools-kernel/README.md) runs the checker on the steps derived from the assembly of the routines. On two models of variable-time sums (`../P521Avx2/VtModel`) it is run instead by [compiled evaluation](../../Cores/README.md#compiled-evaluation).

## Method

A program becomes equations between polynomials, one line at a time. Next, a formula from the [formula catalogue](../../../../formulas/README.md) (our formula files, each with its program, cost and theorem) is evaluated on polynomials, and linear elimination and lists of factors match its multiplications to the multiplications in the code. This matching leaves the code free to scale, fuse and reorder its multiplications. An untrusted script gives the *acts* to try at each step. The act `Act.auto` finds sums of points over common denominators automatically.

The checker treats points as integer combinations of *registers*, which are the points defined by earlier table lookups and sums. It outputs the routine's *layout*, the arrangement of its table lookups, sums and combinations that must not vanish. The [layout checker](../../../../writeup/06-exceptions.md#the-layout-checker) `Scalar/ScheduleCheck` then decides this layout for all scalars. It is a verified checker that either lists the exceptional scalars of a layout or rejects the layout.

## Files

* `Rule.lean`: statements ("these elements are Jacobian coordinates of this point", "this element is picked by these bits") and the rules connecting them.
* `Defs.lean`: definition of the checker.
* `AlgSound`, `PointSound`, `Sound`: the soundness proof (`Job.accepts_sound`, `Spec.check_sound`). The proof places no trust in scripts or searches.
* `Interp`, `Laws`, `Rules`, `Picks`, `Windows`, `Gather`, `Lemmas`, `Odd`: statements and rules for a curve of prime order.
* `../Specs`: the rules for the formulas of the formula catalogue and for lemmas, output by `proofs/tools-models/gen_spec.py`.
* `Code`, `Stage`, `Flatten`, `Run`, `Build`: packaging of lists of steps.
* `NetFile`: a parser that reads a list of steps from a file. It is trusted in the statements about the five models that take their steps from four files (`../P521Ifma512/mul.net`, `../Vartime/half*.net`). These steps model methods and are not read from code.
* `Replay`, `ReplaySound`, `Record`, `Fast`, `Write`, `Kernel`: the checker stripped of its search, meant for evaluation in Lean's kernel. Untrusted compiled code records the commands that this replay follows. `passes_sound` shares its hypotheses and its conclusion with `accepts_sound` and `check_sound`.
* `Undecided`: statements and rules for sums on public data, which may end with a zero denominator.

## Numbers of statements

| number | statement |
|---|---|
| 0, 1, 2 | equal; nonzero; a point that is not zero |
| 3 to 9 | those of `Rules.lean`: number, pick, conditional negation, selection, base point, mask, raw pick (by bits read as a binary number) |
| 50 | names of picked points (`Gather`) |
| 70 to 72 | sums of lanes, where each lane is a slot of a vector register (`Undecided`, on statements that hold unless a denominator vanishes) |
| others from 10 to 99 | those of individual routines and models |
| 1024 or above | a coordinate system; the number is a checksum of its name (`Specs/Rep`) |

`twId` adds 2^21 for the point taken with a sign. `E.alias`, the same statement under another number, adds 2^22, and `E.cond` adds 2^23. Under `E.cond` the statement holds unless a denominator is zero.
