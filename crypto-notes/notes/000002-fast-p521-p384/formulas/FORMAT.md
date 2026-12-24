# The format of the formula catalogue

Each file `catalogue/FAMILY/ID.formula` in the [formula catalogue](README.md), appendix B of [this note](../README.md) on P-384 and P-521, stores one formula. ID is the formula's id, and FAMILY is one of the catalogue's seven groups of formulas (`doubling` or `lanes`, for example), each tabulated on its own page. The file contains a single straight-line program over a field in which 2 and 3 are nonzero. Alongside the program is a statement of what it computes on the curve y^2 = x^3 + a x + b, of the cases in which it fails, and of what it returns in those cases. The statement, the exactness of its list of cases and most of the cost are proved in Lean; numerical tests cover [the remainder](#what-lean-proves-and-what-is-tested). Readers need the sections from [Proofs](#proofs) onward only when adding a formula.

~~~
formula madd-jac-7m4s
title   Jacobian plus affine
note    Free text: the idea, why it works. Indented lines go on.
cite    Prior work.
status  background
curve   any
cost    7M + 4S
in R : jac X Y Z
in T : aff x y
program X Y Z x y -> X' Y' Z'
  zz = Z^2
  h = x zz - X
  ...
end
out R + T : jac X' Y' Z'
unless R = +-T
case R = T -> X' = 0, Y' = 0, Z' = 0
case R = -T and R != T -> O : jacO X' Y' Z'
identity Z = 0 -> Z' = 0
proof
  via S = R + T
end
~~~

## Expressions

A name begins with a letter, goes on with letters, digits and `_`, and may end in primes. The names `half`, `third`, `O`, `Pt`, `Rep`, `IsAff`, `Slp`, `Over`, `key` and `poly` are reserved. Juxtaposition denotes multiplication, and `+ - ^ ( )` mean what they usually mean. A division like `/ 2` or `/ 12` divides the product before it by a number of the form 2^i 3^j. `[u v + w z]` is a sum of single products, reduced once for the whole sum. `a` and `b` stand for the curve coefficients. A program that reads either of them lists it as an input. `O` is the point at infinity. A comment starts with `#`.

When a line takes a list of expressions (the arguments of a coordinate system, or the `nonzero` line), blanks separate them and compound ones go in parentheses. Outside the program, a line that ends in `,` or `|` continues onto the next line. Keywords and `end` go at the start of a line. `formula`, `title`, `status`, `cost`, `program` and a statement are required (`gen_all.py` checks `status`).

## Header

| keyword | meaning |
|---|---|
| `formula ID`, `title`, `note`, `cite` | the file name gives the id; `note` and `cite` can occur more than once. A formula with no `cite` is textbook material, a variant of another formula, or one for which we know no source |
| `status` | one of the three values listed below, with an optional `; remark` after it |
| `curve any`, `curve a = -3`, `curve a = -3 c^2` | the expression can use inputs or ghosts (variables that occur only in the statement, defined below) |
| `cost 1I + 4M + 4S + 1D + 2C` | see "Cost" |
| `leaves 1M` | the products (squarings included) left unevaluated in the arguments of the `out` lines (see "Cost"); required whenever there are any |
| `const c t` | inputs or `given` values (roots that a `given` line defines, see "Program") such that multiplying by them counts as C, just as multiplying by a or b always does; they are not point coordinates. A `given` constant counts as 1R (one root) although it is computed just once per curve |
| `unused v w` | computed values that nothing reads. Such values occur only in the family `shipped`, whose programs have the form in which code runs them. These values are counted in the cost |
| `test` | the formula is a test of a relation, such as `test-abscissa` of whether a point has a given x-coordinate: its `claim` lines say that it refuses (there, h != 0), and `unless` lists the cases in which it accepts |
| `mask o` | inputs the hypotheses limit to 0 or 1 |
| `lanes 4`, `rounds 12`, `rounds 7 periodic` | the width and the number of rounds, for use with round marks, the comments `# k` that assign a line to round k (see "Program") |
| `in P : REP args` | an input point given in a coordinate system; points that share a denominator name it with the same variable |
| `nonzero c (u + v)` | a list of values, none of them 0 |
| `where zz = Z^2, d = x1 - x0` | inputs that depend on other inputs through an equation; when the defined variable is not the left side, `... for v` names it |
| `let A = P + 2 Q` | names an integer combination of the input points |
| `macro NAME(u, v) -> r, s` ... `end` | lines expanded wherever `r1, s1 = NAME(e1, e2)` occurs; a local `w` becomes `w_r1`, and `_` leaves a result without a name |
| `rare REASON` | the checker (`tools/check.py`) may never reach the condition of some `case` line in this file; if `rare` is absent, a case that is not reached fails the check |
| `generator TOOL` | the tool that writes the proof, when this is not `gen_lean.py` |
| `import MODULE` | an extra import in the Lean file, used by `lean` steps |

The `in`, `nonzero`, `where` and `curve` lines state hypotheses on the inputs and cannot mention computed values. An input constrained by no hypothesis is free. A variable in these lines that is not an input of `program` is a *ghost*. It appears only in the statement, like a denominator the program never uses. An input can be listed and never read. It can also be read by a `given` line alone, and then it determines which root is meant.

### Status

| status | meaning |
|---|---|
| `in the code: PARTS` | PARTS is `small` (our [C and Rust implementations](../code/small/README.md)), `go` (our [Go implementation](../go/README.md)) or both. Those implementations compute the formula, either as written or up to signs, scaling, order and what the remark names |
| `not in the code` | no implementation runs this program, although parts of it, or a related form, may occur in the code; its cost is counted |
| `background` | a known formula, included for comparison |

A remark says where the formula runs: in a function of the [main calls](README.md#formulas-in-the-c-rust-and-go-implementations), in a [routine](../code/small/MACHINE.md#routines), named by a file of `code/small/gen`, in a [further call](../code/small/C.md#further-calls), or in one of the [other methods](../code/small/C.md#other-methods-and-layouts), named in capitals. "As" and "inside" name the formula in whose form it runs, and "see" names a related one. "A rule" is a formula whose theorem proofs apply to programs that do not run it as written. Every formula, whatever its status, is compiled to a bytecode program, which [bench/ablations/catalogue](../bench/ablations/catalogue/README.md) runs, tests and times on each backend of the interpreter.

`tools/check_status.py` compares the status lines with [the tables](README.md#formulas-in-the-c-rust-and-go-implementations) that pair code with formulas. A formula in the tables has the names that the tables give it. Any other formula marked `small` or `go` must name, in its remark, a formula that has the mark from the tables. The functions, methods and files that are named must exist. A method or file in a remark must have the formula, or a formula that the remark names, in its row. Each method's row must hold the formulas of its chain. A formula that the code names in a comment, or that the proofs about the code import directly, is either in the tables, or names a formula that is in the tables, or is a rule. An id in a remark that has a digit or two hyphens must be a formula. Any other matching of names and remarks is done by reading.

## Program

A program begins with `program INPUTS -> RESULTS` and ends with `end`, and every value in it is defined by a line `v = expression`. Lines of the following forms have a special meaning.

| line | meaning |
|---|---|
| `v = e   # 3` | the line's multiplications and squarings are carried out in round 3 and must be independent of one another. Once any line is marked, every line containing an M, S or D must be marked too. Each M or S takes one lane, each D two and each C none |
| `ghost z' = h z` | the line is neither computed nor included in the cost; the statements and other ghost lines may use its value |
| `i = inv(t)` | the inverse of t, or 0 when t = 0 |
| `r = sqrt(t)`, `given r : r^2 t = 1` | an arbitrary solution of a condition in r of degree two or less, which counts as one exponentiation. The line acts as a hypothesis: if no solution exists, no claim is made |
| `m = iszero(t)` | 1 when t = 0, else 0 |
| `sel(m, u, v)` | the value m u + (1 - m) v, where m has to be a mask (an `iszero` value, a `mask` input, 0, 1, or a `sel` or `1 - m` applied to masks) |
| `r, s = call ID(e1, e2)` | the lines of another formula, inserted as a macro, with its hypotheses and statements left out |

With a periodic schedule, a mark may be any integer and is reduced modulo the period. In that case the results are the first inputs, primed and in the same order; the input `v` is the result `v'` of the previous iteration.

When the condition of a `given` line is linear in r (one that fixes the sign of a root), a `claim` of degree two in r over values occurring in the program must accompany it and state what r is a root of. The tools check the degree but not whether the condition has two solutions.

## Cost

The counters are I for inversions, R for roots (`sqrt` and `given`), M for multiplications, S for squarings and C for multiplications by a constant. D is the number of sums of two products that share a reduction, and D3 the number of sums of three; within `[..]` a square is counted as a product. Nothing is counted for additions, for multiplications or divisions by literal numbers of any size, for `iszero`, for `sel`, for ghost lines, or for products of constants. Counting goes by the text exactly as written: `u^2` counts as one squaring, `u u` as one multiplication and `u^3` as one of each, and an expression that appears twice counts twice. The arguments of `sqrt` and `iszero` may contain no operation that counts (no M, S, D or C).

Products inside the arguments of an `out` line lie outside the program. Each of them is counted once by the `leaves` line, unless it involves a ghost or an input point has it in the same form (`Z c` on the input side, `Z' c` on the output side). Every coordinate that is not computed appears, as "not made", in the table on the page of the formula's family.

## Names

Within an id, `dbl` stands for a doubling (`dbl2` for two doublings), `tpl` for a tripling, `add` for an addition, `madd` for a mixed addition (one point affine, or affine over a common denominator), and `dadd` or `dbladd` for the operation 2 R + T. `coz` marks co-Z points (inputs or results), and `neg` or `minus` marks a negated result. A loop is entered by `start`, `first` and `entry`, and left by `last`, `end` and `exit`. `7m4s` covers M, S and D, leaving out I, R and C (in `reframe-5m`, a change of common denominator, the squaring is counted as a multiplication), and "n products" means the total M + S + 2 D. The `out` lines give the sign of the result, which an id does not always show. Any other words are explained in their family, and the same word may carry different senses in two families.

## Statements

| keyword | meaning |
|---|---|
| `out 2 R + T : REP args` | the arguments are expressions in the inputs, results and ghosts, and represent this point; there may be any number of such lines |
| `claim ZZ' = Z'^2, h != 0` | additional equations |
| `unless R = T \| R = -T \| 2 P = 2 Q and P != Q` | the exact list of exceptional cases. The statements all hold unless one of them occurs, and at least one statement fails whenever any of them occurs. Repeating the line is allowed. An item that ends in `= +-B` is treated as two cases |
| `excluding A = B` | a case in which the result is right on some inputs and wrong on others. Indented lines give witnesses of both (see below) |
| `exactly 3 x1^2 + a = 0, y1 != 0` | conditions on the inputs. In the cases of `excluding`, these conditions are necessary and sufficient for the statements to hold. The line is mandatory whenever `excluding` is present |
| `needless ...` | cases that the theorem `correct`, which asserts the `out` and `claim` lines, leaves out needlessly. In the absence of any other case, either the statements hold at them or the hypotheses cannot be satisfied. They are retained because other proofs use `correct` in this form, or because `sharp`, the theorem stated without them, is proved from it. Indented steps direct the proof that does without them |
| `case R = T and 2 R != O -> Z' = 0, 2 R : REP args` | states the results under a condition on the points; in the form `case exceptional -> ...`, states them under any case of `unless`, `excluding` and `needless` |
| `identity Z = 0 -> Z' = 0` | a fact about the program on arbitrary inputs (points and the lines `in`, `nonzero`, `where` play no part, though `curve` still fixes a and further inputs keep their side conditions); each condition defines an input, possibly by way of new variables, and it is also possible to write a line with no condition (`identity Z' = 2 h Z`) |

Under `excluding`, the indented lines `right a = -3, b = 3, A = B = (1, 1), t = 5` and `wrong ...` give inputs of the two kinds over the rationals and omit the values that the hypotheses determine. Every case must come with both a right input and a wrong one at which no other case occurs. If a case `A = B` or `A = -B` does not hold at the given points, B is solved from that case, which lets one line cover several cases.

A result that appears in none of these lines is not allowed, nor is a line that nothing reads, unless `unused` names it. Whether an input or a result may be the point at infinity depends on the coordinate system: `jac` holds only finite points, and `jacO` also holds O, as (s^2, s^3, 0) with s not 0.

## Coordinate systems

The files `reps.txt` and `catalogue/FAMILY/reps.txt` define the coordinate systems. A system is given as a list of equations and non-zero conditions that relate its coordinates, the affine point (x, y), a and b:

~~~
rep jacUVF X N Z U V F
  title ...
  nonzero Z
  X = x Z^2                                  # defines X (also 4 X = ..)
  N = 2 y Z^3
  U V - F + N^2 = 3 X^2 + a Z^4 for F        # linear in F; the coefficient need not be a number
  infinity                                   # optional: the conditions for the point at infinity
  Z = 0
~~~

Coordinates not defined by any equation are free. For an equation that cannot be solved for a coordinate, there must be either `sample z = ZZZ / ZZ : ZZ = z^2, ZZZ = z^3` (a parametrization with the value of its parameter, for the checker and for proofs) or lines `set V = expression`, which may contain divisions of any kind. The `set` lines serve the checker and nothing else: it computes the coordinates from them instead of from the equations, and assigns random values to names that are not coordinates. The definition of the system includes neither form.

## What Lean proves, and what is tested

Lean proves, for every formula, the statements of the file, the exactness of its list of exceptional cases, its multiplication counts and, for a schedule in lanes without an inversion, its rounds. `tools/check.py` tests the rest of the cost, most numbers in names and that the hypotheses can be satisfied, while `tools/compare_lean.py` tests that the theorems agree with what the files say.

### Statements in Lean

A formula is translated to a file `proofs/NistP/Formulas/Family/Id.lean` that contains the program `prog` and the theorem `correct`, which asserts the `out` and `claim` lines under all hypotheses, with the exceptional cases excluded. A formula lacking such lines has no `correct`. Further theorems `case1`, `case2`, .. correspond, in order, to the `case` and `identity` lines. In the example above, `correct` reads

~~~lean
theorem correct (h₂ : (2 : 𝔽) ≠ 0) (h₃ : (3 : 𝔽) ≠ 0)
    {a b X Y Z x y X' Y' Z' : 𝔽} {R T : Pt a b}
    (π_R : Rep.jac R X Y Z) (π_T : Rep.aff T x y)
    (ε : prog.eval [X, Y, Z, x, y] = [X', Y', Z'])
    (ξ_0 : R ≠ T) (ξ_1 : R ≠ -T) :
    Rep.jac (R + T : Pt a b) X' Y' Z'
~~~

The group law is the one in Mathlib. `prog` takes as inputs those of the file, followed by the values of the `inv`, `sqrt`, `given` and `iszero` lines in order and, last, by 1/2 and 1/3 if the program divides. The conditions defining these values enter as hypotheses. `prog` returns the results of the file and, after them, the computed values that these conditions or a stated ghost refer to.

### Exactness

The proof that the list of exceptional cases is exact is in a second file, `proofs/NistP/Formulas/Exact/Family/Id.lean`. The list is exact as a whole, and a case in it may imply another. The first three theorems below assume the hypotheses of `correct` on the inputs; the inputs in the last two meet them.

| theorem | statement |
|---|---|
| `fails` | in each case of `unless` at least one of the `out` and `claim` lines is false |
| `sharp` | `correct` minus the hypotheses that exclude the cases of `needless` |
| `exactly` | in the cases of `excluding`, the condition for those lines to be all true |
| `rightk` | there are inputs over the rationals in the k-th case of `excluding` at which the lines are all true |
| `wrongk` | there are inputs over the rationals, in that case and no other, at which one of them is false |

`tools/gen_exact.py` generates `fails` from the `case` lines, usually from a denominator equal to 0, or otherwise from a result equal to O in coordinates that cannot represent O (a `case` line may then state that the program returns O in other coordinates). In a case of the second kind no program makes the statement true; the tables mark such cases "(result O)". The same holds when a result has order 2, 3 or 4 and its coordinates cannot represent a point of that order, as with the coordinates of the [slope plane](../writeup/02-doubling.md#the-slope-plane) (a sum of two tangent slopes, and two differences of x-coordinates divided by it). The tables do not mark these cases, but the docstring of `fails` names them along with the others. Neither P-384 nor P-521 has such points.

### Costs, rounds and controls

For each formula, `NistP/Formulas/Costs.lean` proves how many multiplications, squarings and multiplications by a constant `prog` contains, counted by `Slp.cost` in `Cost.lean`. A D is counted as the products it contains.

`NistP/Formulas/Schedules.lean`, generated by `tools/gen_rounds.py`, takes every formula with `lanes` and no inversion and checks its round marks, its width and its numbers of multiplications and squarings against the Lean program. `RoundsSound.lean` proves what a successful check implies.

For P-384 and P-521, `Instances.lean` discharges the hypotheses of four of the main formulas in the [catalogue's README](README.md) (`dbl-tangent-4m3s`, `plane-dbl-4m4s` with its entry and exit, `tree-8` and `column-4-prepared-31m8s`), and also those of `check-without-root-jac`, a verification check that takes no square root. For those four, `Mutants.lean` shows that 903 programs fail to satisfy the statement. Each of those programs alters a single operation, operand, constant or result, apart from three per formula that have no lines.

### Tests

These theorems leave three things uncovered, and `tools/check.py` tests them:

- The remainder of the cost, namely inversions, roots, and which products share a reduction. `prog` has no brackets and writes `sel` and `/ k` as multiplications, so it is not the form to compile. `catalogue.json` holds the intended program.
- Most numbers in names and titles: costs of two or more kinds such as `7m4s`, `13r4` (13 rounds of four), `depth7` (seven deep, as below), and, in titles, "n products", "full" (all lanes are used in every round), rounds of squarings only, and "n deep" (the longest chain of rounds where each round depends on the one before).
- That the hypotheses of every formula are satisfiable. The checker draws inputs that meet them, and it fails should any case never occur (exempt are the cases of `needless` and the `case` lines of a file with `rare`). Each case of `unless` is required to occur at some input outside the cases of `excluding`.

`tools/compare_lean.py` has no code in common with the generators. It takes each coordinate system, `prog`, statement, cost and schedule in the form elaborated by Lean (`proofs/scripts/DumpFormulas.lean`), evaluates it at pseudo-random inputs, and compares the values with those computed from the files. It rejects any constant, instance or axiom other than the expected ones. It trusts Mathlib and the definitions in `Spec/Short.lean`, `Formulas/Slp.lean`, `Formulas/Rounds.lean` and `Formulas/Cost.lean`, and assumes that the compiled files are the ones accepted by Lean's kernel (`proofs/tools-machine/verify.sh` replays them). Comments are left out of the comparison. `tools/test_compare.py` injects differences, each of which the comparison must detect.

## Proofs

The proof of the main theorem is guided by a `proof` ... `end` block, and the proof of a case by the indented lines under its `case`. A case that has no steps is tried first without any, then with the steps of the main proof. The proof of `sharp` is guided by the indented lines under `needless`. If such lines are missing, a proof over frames (denominators that several points share, explained below) is repeated, whereas in any other proof the `case` lines must contradict the hypotheses.

| step | meaning |
|---|---|
| `via S = A + B` | A and B are known finite points, each carrying a sign (`P + P`, `-R + T`). The step gives `S.x`, `S.y` and `S.l`, the slope of the line through A and B (chord or tangent). The proof splits when the hypotheses leave it open whether S = O |
| `mark -S : REP args` | the program's values represent this known point; the step proves so, and subsequent steps use these equations for the values instead of their defining lines |
| `fact E = Z1^2 (S.x - R.x)` | as `mark`, but for one value (named by `... for v`); `fact h != 0` proves h != 0 and records it |
| `cut v w` | from this step onward, v and w are treated as indeterminates (their lines are unfolded only when needed) |
| `open v w` | undoes `cut` |
| `drop v w` | the lines of v and w stay folded from then on |
| `forget v w` | discards relations involving these indeterminates (for instance i d = 1) that are no longer needed |
| `when A = B` | the theorem is proved under this condition by the indented steps, and under its negation by the steps that follow them |
| `cases` | used among the steps of a case with several alternatives, it makes the proof split over the alternatives here instead of at the start |
| `absurd e` | e is known to be nonzero but vanishes at this point, which rules this branch out |
| `lean` | the indented text is a Lean tactic block that closes this branch; to protect against mistakes, any word from a list of words that begin commands is forbidden |

For `exactly`, the proof is a single indented `lean` step. Inside it, `κ1` denotes `case1` in this case and `ε_v` denotes the line of v. A line `zeros u v` derives `z_w : w = 0` from `z_u` and `z_v` for each value w that vanishes along with u and v and that the step needs.

From the hypotheses, the generator derives the consequences that depend only on the group structure: that two known points are equal or opposite (their coordinates are then identified), that they are neither (their x-coordinates then differ), and that a point has or does not have order two. Every equation is proved either by substitution and `kring` (`ring` by reflection, from `KRing.lean`) or as a linear combination whose cofactors Singular computes, with Singular's answers stored in `certificates/` (`null` for a question left unanswered within the time limit of 20 to 90 seconds, which the generator then avoids). Because Lean checks the result, the proofs place no trust in the generators or in the stored answers. Whether the statements match those of the files is tested by `compare_lean.py`.

## Proofs over frames

A denominator that several points share is called a *frame*. Without any computer algebra, `tools/gen_common.py` proves programs built from additions over frames (trees that sum many points, columns of a comb, tables of multiples). Such a program has `generator gen_common.py` in its header and a list of steps as its proof block. In the example below, P0, P1 and R are input points and `jacN` is Jacobian coordinates with N = 2 Y in place of Y:

~~~
proof
  frames
    step A = -P0 - P1 : jacN x0 n0 F
    step R1 = R : jacN X0 N0 F
    step U = R1 - A : jacN XU NU (2 e F)
end
~~~

Every step names a point and says which values of the program represent it. Its right-hand side combines input points and earlier steps, with either sign, in one of the forms `A` (A rescaled to a multiple of its denominator), `A + B` (chord), `2 A` (tangent), `2 A + B` (in a single step, without computing A + B) and `A + B + C` (through a parabola). Every form is a rule in `NistP/Formulas/Over.lean`, `OverThree.lean`, `OverSums.lean` or `OverDiffs.lean`. When operands have different denominators, they are brought to a common one. For a doubled point, the numerator of its tangent slope comes from the line that produced the point, or from the curve coefficient. Coordinates must be affine or Jacobian, for finite points, with arbitrary factors 2^i 3^j; the generator refuses other systems. The arguments are expressions. A file may contain `inv` lines and `where l = r for v`, and the generator treats their values as fractions.

At every step the frame is multiplied by that step's denominator (a difference of x-coordinates, or a y-coordinate) and by any further factors. One lemma, `core`, assumes either that there is no exceptional case or that the product named in `case exceptional -> Z = 0` is nonzero. It concludes that there is no exceptional case, that this product is nonzero, and that the results are correct. `correct` and `case1` both follow from it. Without that line, `core` assumes that there is no exceptional case. When a file also has `excluding` or `needless`, a line `case ITEM -> Z = 0` for an item of `unless` is proved in this way as well. All other `case` and `identity` lines are proved as described under "Proofs".

Every equation is turned into a polynomial lemma whose proof unfolds a few lines and then applies `ring`. The lines to unfold are selected by testing with random numbers, and the result is checked by Lean. Two runs on random points let `tools/find_steps.py -w FILE` recover the steps for most programs. Its search covers rescalings, chords, tangents and `2 A + B`, and sums of three points where these do not suffice. Because it detects an intermediate point only where two lines hold its coordinates, a point that the program never forms has to be given two ghost lines. It cannot handle some tables and other long programs. In such a case it reports the results it cannot reach and leaves the file unchanged, and the steps are written by hand.

## Proofs by chains

Long programs of doublings and additions (most of the `lanes` family, whose schedules perform two, three, four or eight multiplications in parallel, and some of `shipped`) declare `generator gen_lanes.py` and supply only the chain of points:

~~~
proof
  chain
    step R2 = 2 R            # tangent
    step S = R2 + T          # chord
    step Q = 2 R2 - T        # both in one step; with "by tangent E" after it, the line of E
                             # makes the step's denominator from the tangent at R2
    begin Q                  # the results hold Q with its doubling begun
end
~~~

`begin` applies to results in a system that holds the first values of the next doubling (`begun` or `aheadSq`, for example). `tools/gen_lanes.py` finds the values of the program that are the coordinates of each point and applies a rule of `NistP/Formulas/Over.lean` at each step. It then proves that the denominator of the result is nonzero if and only if no exceptional case arises. `tools/lane_cases.py` handles a `case` line by following this chain with the rules of `OverAny.lean`.
