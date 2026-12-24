# B. Formulas for point arithmetic on short Weierstrass curves

Appendix B of [this note](../README.md) on fast P-384 and P-521 is in this directory. It is a catalogue of 659 formulas for doubling, addition and table construction on curves y^2 = x^3 + a x + b. Each formula occupies a small file containing a straight-line program over a field together with a precise statement of what the program computes, what it costs and the inputs on which that statement fails. From each file a tool generates Lean theorems that rely on no axioms other than Lean's standard ones.

Use of the catalogue is not limited to P-384 and P-521. Most formulas hold for every value of a; the statements on their results are proved over any field in which 2 and 3 are nonzero; `catalogue.json` holds the programs in a form meant for code generators; and the tools [test and prove new formulas](#adding-a-formula). It contains this note's formulas, most of the ones that our [C, Rust and Go implementations](../code/small/README.md) rely on, variants for other cost ratios, and existing formulas for comparison. [Lower bounds](catalogue/doubling/LOWER-BOUNDS.md) for doubling are also included.

## Proved and tested properties

| property | evidence |
|---|---|
| the program meets the statement in its file outside the listed exceptional cases | Lean, over Mathlib's group law; five statements are equations between field elements and name no point |
| the list of exceptional cases is exact | Lean, in the sense of [FORMAT.md](FORMAT.md#exactness); where the coordinates cannot hold a result (O, or a point of small order), every program fails |
| the numbers of multiplications (a sum of products under one reduction counts as its products), squarings and multiplications by constants; for schedules without an inversion, the number of rounds (sets of independent multiplications) and their width | Lean |
| the numbers of inversions and roots; which products share a reduction; most numbers in names and titles; that the hypotheses can be met | tested by `tools/check.py` |
| the Lean statements are those of the files | tested by `tools/compare_lean.py` |
| an implementation runs the formula | not shown here; the column "status" records it as found by reading |

See [FORMAT.md](FORMAT.md#what-lean-proves-and-what-is-tested) for the details. A formula that is tied to code is connected to it by [the theorems about code](../proofs/README.md#our-implementations), which have a larger trusted base ([SOUNDNESS.md](../SOUNDNESS.md#trusted-base)). Every formula, regardless of its status, is also compiled to a bytecode program by [bench/ablations/catalogue](../bench/ablations/catalogue/README.md), which runs, tests and times it on each backend of the interpreter.

## Main formulas

In costs, M denotes a multiplication, S a squaring and D a sum of two products reduced once.

Tangent coordinates carry the numerator of the tangent slope over from one doubling to the next and thereby reduce a doubling from eight multiplications to seven. In the [slope plane](../writeup/02-doubling.md#the-slope-plane), the state is three values of weight one, that is, values that scale as a slope does. One is the sum σ of the tangent slopes at P and 2P, and the other two are differences of x-coordinates divided by σ. A doubling in it consists of two rounds of independent multiplications.

| formula | computes | cost | explained in |
|---|---|---|---|
| [`dbl-tangent-4m4s`](catalogue/doubling/dbl-tangent-4m4s.formula), [`dbl-tangent-4m3s`](catalogue/doubling/dbl-tangent-4m3s.formula) | doubling in tangent coordinates, for any a (the files return -2 P) | 4M + 4S; 4M + 3S | [chapter 2](../writeup/02-doubling.md#seven-multiplications) |
| [`plane-dbl-4m4s`](catalogue/doubling/plane-dbl-4m4s.formula) | doubling in the slope plane, two rounds of four | 4M + 4S | [chapter 2](../writeup/02-doubling.md#the-slope-plane) |

An accumulator R receives entries of precomputed tables either in sequence or through a tree, in which all additions of one level share a common denominator. The tree can absorb a doubling of R: 2 R + A + B = (R + A) + (R + B). With a doubling for a = -3, a [column](../writeup/05-fixed-base.md#signed-combs) of a comb — one doubling of R and the addition of four entries — costs [40](catalogue/common/column-4-level-doubling-40.formula) multiplications, including squarings, when the doubling joins a level, [41](catalogue/common/column-4-doubling-tree-41.formula) when it comes before the tree, and [46](catalogue/addition/chain-column-4-36m10s.formula) when the additions are sequential.

| formula | computes | cost | explained in |
|---|---|---|---|
| [`tree-8`](catalogue/common/tree-8.formula) | sum of eight affine points, one denominator per level | 26M + 10S + 7D | [chapter 3](../writeup/03-addition.md#levels-and-trees) |
| [`chain-add-7m2s`](catalogue/addition/chain-add-7m2s.formula) | one step of a sequence of additions | 7M + 2S | [chapter 3](../writeup/03-addition.md#sequential-additions) |
| [`column-4-prepared-31m8s`](catalogue/common/column-4-prepared-31m8s.formula) | 2 R plus four entries, with the doubling as two sums | 31M + 8S | [chapter 3](../writeup/03-addition.md#doubling-as-two-sums) |
| [`madd-tangent-7m4s`](catalogue/addition/madd-tangent-7m4s.formula) | R plus an affine point, with the tangent numerator for the next doubling | 7M + 4S | [chapter 3](../writeup/03-addition.md#mixed-addition-with-the-tangent-update) |

Three points can be summed in one step through the parabola that passes through them. Our code uses only one of the two formulas that follow, `dadd-parabola-coz-10m3s`, which computes 2 R + T; the [C, Rust and Go implementations](../code/small/README.md) run [forms of it](#formulas-in-the-c-rust-and-go-implementations) for an affine T.

| formula | computes | cost | explained in |
|---|---|---|---|
| [`three-points-10m2s`](catalogue/addition/three-points-10m2s.formula), [`dadd-parabola-coz-10m3s`](catalogue/addition/dadd-parabola-coz-10m3s.formula) | A + B + C; 2 R + T for inputs with the same Z | 10M + 2S; 10M + 3S | [chapter 3](../writeup/03-addition.md#addition-through-a-parabola) |

## Families and files

The files `catalogue/FAMILY/*.formula` fall into seven families. A page for each family tabulates its formulas, and the column "status" of that table tells which code, if any, uses a formula.

| family | formulas | contents |
|---|---|---|
| [standard](catalogue/standard/README.md) | 27 | known formulas |
| [doubling](catalogue/doubling/README.md) | 136 | doublings, together with conversions to and from their coordinates; [lower bounds](catalogue/doubling/LOWER-BOUNDS.md) |
| [addition](catalogue/addition/README.md) | 102 | additions, and operations containing an addition |
| [common](catalogue/common/README.md) | 87 | several points over a common denominator: levels, trees, columns, tables |
| [lanes](catalogue/lanes/README.md) | 98 | schedules for two, three, four or eight multiplications at a time; [numbers of rounds](catalogue/lanes/NOTES.md) |
| [public](catalogue/public/README.md) | 26 | formulas whose inputs are public |
| [shipped](catalogue/shipped/README.md) | 183 | tables, columns, chains and their parts, as whole programs in the form in which code runs them |

File names use four terms. A `frame` is a common denominator. A `chain` is a sequence of additions, or, in tables, a chain of doublings. In tables, a `round` is a level of a tree. In the family `shipped`, a `ladder` is the chain of doublings and additions in a multiplication with a table.

The remaining files:

| file | content |
|---|---|
| [FORMAT.md](FORMAT.md) | the format, the theorems generated from a file, and the proof steps |
| `reps.txt`, `catalogue/FAMILY/reps.txt` | the coordinate systems |
| `catalogue/FAMILY/README.md` | the page of the family, generated from its formulas and its `INTRO.in` |
| `catalogue.json` | the whole catalogue, in a form meant for code generators |
| `certificates/` | answers of the computer algebra system Singular; the Lean proofs are written from them |
| [search/](search/README.md) | searches for schedules and for other states that a doubling could carry from one step to the next |

## Example

The standard doubling for a = -3 is in the file `catalogue/standard/dbl-jac-3m5s.formula`, reproduced below without its `note`, `cite` and `status` lines.

~~~
formula dbl-jac-3m5s
title   Jacobian doubling for a = -3
curve   a = -3
cost    3M + 5S
in P : jac X Y Z
program X Y Z -> X' Y' Z'
  d = Z^2
  g = Y^2
  be = X g
  al = 3 (X - d) (X + d)
  X' = al^2 - 8 be
  Z' = (Y + Z)^2 - g - d
  Y' = al (4 be - X') - 8 g^2
end
out 2 P : jac X' Y' Z'
unless 2 P = O
case 2 P = O -> Z' = 0, O : jacO X' Y' Z'
identity Z = 0 -> Z' = 0
proof
  via S = P + P
end
~~~

The line `in` names the coordinate system of the input, here `jac`. `reps.txt` defines `jac` by three conditions: Z is not 0, X = x Z^2 and Y = y Z^3. The statements that follow the program mean:

- `out`: the results represent 2 P if (X, Y, Z) represents a finite point P.
- `unless`: `out` is false if and only if P has order two.
- `case`: for such P, Z' = 0 and the results validly represent the point at infinity.
- `identity`: an input with Z = 0 always gives an output with Z' = 0.

Running `python3 tools/check.py dbl-jac-3m5s` counts the cost, 3M + 5S, and tests each statement on points. The proof needs one hint, the line `via`, which obtains 2 P as P + P by way of the tangent. From it, the command `python3 tools/gen_all.py dbl-jac-3m5s` writes `../proofs/NistP/Formulas/Standard/DblJac3m5s.lean`, which defines the program as a value `prog` and proves

~~~lean
theorem correct (h₂ : (2 : 𝔽) ≠ 0) (h₃ : (3 : 𝔽) ≠ 0)
    {b X Y Z X' Y' Z' : 𝔽}
    {P : Pt (-3 : 𝔽) b}
    (π_P : Rep.jac P X Y Z)
    (ε : prog.eval [X, Y, Z] = [X', Y', Z'])
    (ξ_0 : (2 : ℤ) • P ≠ 0) :
    Rep.jac ((2 : ℤ) • P : Pt (-3 : 𝔽) b) X' Y' Z'
~~~

In the theorem, the hypothesis π_P corresponds to the line `in`, ξ_0 to the line `unless`, and the conclusion to the line `out`. ε evaluates the program. The theorem holds over every field 𝔽 in which 2 and 3 are nonzero, and it is stated with Mathlib's points and group law. The theorems `case1` and `case2` prove the lines `case` and `identity` respectively. The cost is stated by the theorem `cost` in `Costs.lean`.

Another theorem, `fails` in `Exact/Standard/DblJac3m5s.lean`, states that the conclusion is false if 2 P = O. This makes the list of exceptional cases exact. Here `fails` holds for any program, because `jac` represents finite points only; `case1` states that this program returns O. The same is true of any case in which a result is O, or a point of small order, that its coordinates do not hold ([FORMAT.md](FORMAT.md#what-lean-proves-and-what-is-tested)).

## Formulas in the C, Rust and Go implementations

The C, Rust and Go implementations share [one method](../code/small/README.md#method), a signed comb. Its group law consists of twelve formulas from the catalogue, a thirteenth (`step-6r3`) that only Go uses, and a few short steps. All three implementations store 2 y wherever a formula would have y. We drew up the tables below, which pair their functions with formula files, by reading [formulas.c](../code/small/c/formulas.c), [comb.c](../code/small/c/comb.c) and [comb.go](../go/comb.go). The C names appear without the prefix `fastp_`. The Rust implementation mirrors the C implementation, and remarks on the C hold for it too.

The proofs of all three go through a common model in `NistP/SmallBase` that gives Lean definitions of most of these steps in terms of field operations. That model draws on the slope-plane theorems of the catalogue (for the doubling, [plane-dbl-4m4s](catalogue/doubling/plane-dbl-4m4s.formula)) and on a rule for the column step R <- 2 R + T in [Over.lean](../proofs/NistP/Formulas/Over.lean), and proves the levels directly.

Doubling chains are computed in the slope plane. With no addition in that plane, the work comes to three parts: entering it, the doubling, and leaving it.

| C | Go | formula |
|---|---|---|
| `plane_enter` | `enter` | [plane-entry-6m5s](catalogue/doubling/plane-entry-6m5s.formula) at Z = 1 and a = -3, which reduces to [plane-entry-affine-5m6s](catalogue/doubling/plane-entry-affine-5m6s.formula). The C takes eta, the value that tracks the scale of the slope-plane state, six times as large, and with one more multiplication returns (2 y)^2 - 4 (x^3 - 3 x) for the test that the point is on the curve |
| `plane_double`, `twiceLines` in [gen/rounds.go](../code/small/gen/rounds.go) | `double` | [plane-dbl-w-4m4s](catalogue/doubling/plane-dbl-w-4m4s.formula), with the state holding the file's H = w + s instead of w (s is σ, and w the sum of the other two values) |
| `plane_leave` | `leave` | [plane-exit-point-7m4s](catalogue/doubling/plane-exit-point-7m4s.formula). The C needs no multiplication by a constant: the factor 216 is in eta^3, and the point comes out over Z / 3. It leaves the factor Z^2 of the y-coordinate (1M + 1S) to `common`, which takes it from the square of the common denominator. Go multiplies by 3 and 216 |

Tables and column sums are built from levels; in each level, points over a common denominator are added two at a time.

| C | Go | formula |
|---|---|---|
| `common` | `common` | [common-denominator-4](catalogue/common/common-denominator-4.formula) for any number of points, forming the products of the other denominators pair by pair |
| `level` | `level` | [level-2-pairs](catalogue/common/level-2-pairs.formula) for any number of pairs, in groups with a denominator each, reducing after each multiplication; the trees of the columns ([tree-4](catalogue/common/tree-4.formula)) are made up of such levels |
| `level` in `grow` and `once_table` | `level` in `entries` | [level-2-pairs-differences](catalogue/common/level-2-pairs-differences.formula), which returns the differences too and builds the tables of the combs, whose entries are signed sums of points |
| `last_level` | `level`, given a denominator for each pair | [join-two-pairs](catalogue/common/join-two-pairs.formula) for any number of pairs: the last sums of all columns come out over one denominator |
| `affine` | `affine` | [xyzz-to-affine-3m1s](catalogue/addition/xyzz-to-affine-3m1s.formula) |

The column step R <- 2 R + T is computed as the double-and-add through a parabola.

| C | Go | formula |
|---|---|---|
| `step`, `stepLines` in gen/rounds.go | `steps`, and Go's assembly routines for IFMA and AVX2 | [step-5r4](catalogue/lanes/step-5r4.formula), 14M + 3S in five rounds of up to four. The portable Go and Go's arm64 assembly routine on 64-bit words for P-384 make the same multiplications without look-ahead (scaling the next entry's x-coordinate one step early) or delay (leaving the last term of 2 y to the next step) |
| | `stepping` in [_asm/arm64/rounds.go](../go/_asm/arm64/rounds.go) | [step-6r3](catalogue/lanes/step-6r3.formula), 15M + 3S in six rounds of three |

Verification compares X with r Z^2 using [test-abscissa](catalogue/public/test-abscissa.formula), taking Z^2 as an input. Several short steps lack a separate file: computing only the x-coordinate, as X / Z^2 (`multiple`), halving 2 y for a public key, rescaling two sums to the product of their denominators, the test that a point is on the curve in Go's `point` and, ahead of routines, in `on_curve`, and the [random scale](../writeup/04-variable-base.md#random-scale) at which a peer's tables are kept in ECDH.

The random scale is built from a value F, which is 2^256 plus a seed of 32 random bytes. If a point is used once, `common` receives F as the denominator of an extra point with all coordinates zero. Stored peer tables use three functions: `factor` in comb.c, which computes (F^2, F^3) in 1M + 1S; `over_scale`, which multiplies every affine entry by that pair (2M); and `multiple` in [curve.c](../code/small/c/curve.c), which multiplies it into the denominator of the sum. Go's counterparts are `newComb`, `table` and `sum`. Go keeps the pair stored with the tables, while the C recomputes it on every call. When a [routine](../code/small/MACHINE.md#routines) computes [k]P, `scale_point` first puts the peer's point over F.

### Further formulas in C and Rust

Three things in C and Rust need further formulas: some [layouts](../code/small/C.md#other-methods-and-layouts) of the combs join their columns without a doubling, the results of [routines](../code/small/MACHINE.md#routines) are converted or added, and the [further calls](../code/small/C.md#further-calls) have their own steps.

| C | Go | formula |
|---|---|---|
| `two_sums` in [layouts.c](../code/small/c/layouts.c) | | [column-4-prepared-31m8s](catalogue/common/column-4-prepared-31m8s.formula), after levels have left four points in each column; their denominator costs 2M more |
| `quadTwice` in [gen/chain384.go](../code/small/gen/chain384.go) | | [plane-dbl-two-terms-5m3s](catalogue/doubling/plane-dbl-two-terms-5m3s.formula), the form of `plane_double` in 512-bit registers on P-384 |
| `affine` in curve.c | | [to-affine](catalogue/standard/to-affine.formula), [to-affine-hom](catalogue/standard/to-affine-hom.formula), for the result of a routine |
| `projective`, `join_points` | | [jac-from-hom](catalogue/standard/jac-from-hom.formula), [add-xyzz-12m2s](catalogue/standard/add-xyzz-12m2s.formula): verification adds two multiples that were computed separately |
| `write_lift` in [public.h](../code/small/c/public.h) | | [decompress](catalogue/public/decompress.formula) |
| `row` | | [affine-sums-8](catalogue/common/affine-sums-8.formula) for about 90 sums, in batch verification |
| `equal_to` | | [test-opposite](catalogue/public/test-opposite.formula) for the opposite point, given Z^2 and Z^3 |

The ten [other methods](../code/small/C.md#other-methods-and-layouts) for ECDH build their tables from the slope plane and levels, as above. Their chains are compiled from copies of catalogue files in [gen/chains](../code/small/gen/chains/chains.txt), which a test compares with the catalogue; the formulas that start a chain or sum its windows are written out there and in [windows.c](../code/small/c/windows.c). The entries of one window are summed by `level`, in the symmetric form, and, with four tables, by `last_level`. All methods except SPLIT add the last window with `step`.

| method | formulas |
|---|---|
| SEVEN | [affine-to-uvf-1s](catalogue/doubling/affine-to-uvf-1s.formula), [dbl-tangent-uvf-4m3s](catalogue/doubling/dbl-tangent-uvf-4m3s.formula), [madd-tangent-neg-7m4s](catalogue/addition/madd-tangent-neg-7m4s.formula) |
| SEVEN_FIRST | [tangent-entry-affine-1m](catalogue/doubling/tangent-entry-affine-1m.formula), [dbl-tangent-4m3s](catalogue/doubling/dbl-tangent-4m3s.formula), [dbl-tangent-4m4s](catalogue/doubling/dbl-tangent-4m4s.formula), [madd-tangent-10m3s](catalogue/addition/madd-tangent-10m3s.formula) |
| EIGHT | [tangent-entry-affine-1m](catalogue/doubling/tangent-entry-affine-1m.formula), [dbl-tangent-4m4s](catalogue/doubling/dbl-tangent-4m4s.formula), [madd-tangent-10m3s](catalogue/addition/madd-tangent-10m3s.formula) |
| SLOPE | [tangent-entry-affine-1m](catalogue/doubling/tangent-entry-affine-1m.formula), [slope-entry-1m2s](catalogue/doubling/slope-entry-1m2s.formula), [dbl2-slope-5m9s](catalogue/doubling/dbl2-slope-5m9s.formula), [dbl-slope-3m4s](catalogue/doubling/dbl-slope-3m4s.formula), [dbl-slope-last-2m1s](catalogue/doubling/dbl-slope-last-2m1s.formula), [madd-slope-9m6s](catalogue/addition/madd-slope-9m6s.formula) |
| SIX | [six-entry-2s](catalogue/doubling/six-entry-2s.formula), [dbl-six-2m6s](catalogue/doubling/dbl-six-2m6s.formula), [madd-six-squares-9m3s](catalogue/addition/madd-six-squares-9m3s.formula) |
| PAIRED | [merged-digits-4-windows](catalogue/common/merged-digits-4-windows.formula), [affine-to-uvf-1s](catalogue/doubling/affine-to-uvf-1s.formula), [dbl-tangent-uvf-4m3s](catalogue/doubling/dbl-tangent-uvf-4m3s.formula), [madd-tangent-neg-7m4s](catalogue/addition/madd-tangent-neg-7m4s.formula) |
| TRIPLED | [merged-digits-4-windows](catalogue/common/merged-digits-4-windows.formula), [dbl-line3-5m3s](catalogue/doubling/dbl-line3-5m3s.formula), [madd-line-tripled-8m3s](catalogue/addition/madd-line-tripled-8m3s.formula) |
| NINE | [merged-digits-4-windows](catalogue/common/merged-digits-4-windows.formula), [jacn-as-ready](catalogue/shipped/jacn-as-ready.formula), [seam-scaled-9r2](catalogue/lanes/seam-scaled-9r2.formula), [dbl-ahead-squares-2m6s](catalogue/doubling/dbl-ahead-squares-2m6s.formula), [ahead-squares-as-ready](catalogue/doubling/ahead-squares-as-ready.formula), [ahead-squares-exit-1m](catalogue/doubling/ahead-squares-exit-1m.formula) |
| SPLIT | [dbl-line-neg-5m3s](catalogue/doubling/dbl-line-neg-5m3s.formula), [madd-line-neg-8m3s](catalogue/addition/madd-line-neg-8m3s.formula) |
| ROUNDS | [tangent-entry-affine-1m](catalogue/doubling/tangent-entry-affine-1m.formula), [win16-add-13r4-sq6](catalogue/lanes/win16-add-13r4-sq6.formula), [dbl-tangent-4m4s](catalogue/doubling/dbl-tangent-4m4s.formula) |

The [routines](../code/small/MACHINE.md#routines) run the formulas below on the isomorphic curve defined by the common denominator of their tables. Their steps agree with the files up to signs, scale and order, and the column "status" of a family's page records where a form differs.

| routine | generator | formulas |
|---|---|---|
| [k]G, P-384, IFMA | [comb384.go](../code/small/gen/comb384.go), [tree.go](../code/small/gen/tree.go) | [level-2-pairs-positive-first](catalogue/common/level-2-pairs-positive-first.formula), [level-2-pairs-positive-later](catalogue/common/level-2-pairs-positive-later.formula), [sum-common-6m2s](catalogue/common/sum-common-6m2s.formula), [tree-8-lane-foreign-factor](catalogue/shipped/tree-8-lane-foreign-factor.formula), [quad-add-7r4](catalogue/lanes/quad-add-7r4.formula), [xnzz-to-hom](catalogue/shipped/xnzz-to-hom.formula) |
| [k]G, P-521, IFMA | [comb521.go](../code/small/gen/comb521.go), [join521.go](../code/small/gen/join521.go), [rows521.go](../code/small/gen/rows521.go) | [p521-ifma256-comb-lane-22](catalogue/shipped/p521-ifma256-comb-lane-22.formula), [twice-plus-frame-lift](catalogue/shipped/twice-plus-frame-lift.formula), [affine-to-uvf-1s](catalogue/doubling/affine-to-uvf-1s.formula), [dbl-uvf-frame](catalogue/shipped/dbl-uvf-frame.formula), [madd-uvf-frame](catalogue/shipped/madd-uvf-frame.formula), [frame-to-homogeneous](catalogue/shipped/frame-to-homogeneous.formula), [to-affine-cube-4m1s](catalogue/addition/to-affine-cube-4m1s.formula) |
| [k]G, P-521, IFMA in eight lanes | [wide521.go](../code/small/gen/wide521.go) | [p521-comb-lane-11](catalogue/shipped/p521-comb-lane-11.formula), [step-5r4](catalogue/lanes/step-5r4.formula), [xnzz-to-hom](catalogue/shipped/xnzz-to-hom.formula) |
| [k]G, P-384, x86-64 general registers | [base384x.go](../code/small/gen/base384x.go) | [offset-top](catalogue/shipped/offset-top.formula), [offset-column](catalogue/shipped/offset-column.formula), [pair-minus-sum](catalogue/shipped/pair-minus-sum.formula) |
| [k]G, P-384, AArch64 | [a64comb384.go](../code/small/gen/a64comb384.go) | [offset-first](catalogue/shipped/offset-first.formula), [offset-column-twin](catalogue/shipped/offset-column-twin.formula), [pair-minus-sum](catalogue/shipped/pair-minus-sum.formula) |
| [k]G, P-521, AArch64 | [a64comb521.go](../code/small/gen/a64comb521.go) | [column-4-open-31m8s](catalogue/common/column-4-open-31m8s.formula), [add-coz-last-5m2s](catalogue/addition/add-coz-last-5m2s.formula) |
| [k]P, P-384, IFMA | [split384.go](../code/small/gen/split384.go), [columns384.go](../code/small/gen/columns384.go), [rows384.go](../code/small/gen/rows384.go) | [tangent-entry-1m1s](catalogue/doubling/tangent-entry-1m1s.formula), [plane-entry-6m5s](catalogue/doubling/plane-entry-6m5s.formula), [plane-dbl-w-4m4s](catalogue/doubling/plane-dbl-w-4m4s.formula), [plane-multiples-5m1s](catalogue/doubling/plane-multiples-5m1s.formula) (as [plane-read-scaled](catalogue/shipped/plane-read-scaled.formula) and [plane-read-thirds](catalogue/shipped/plane-read-thirds.formula)), [six-sums-unknown-z](catalogue/doubling/six-sums-unknown-z.formula) (as [four-differences](catalogue/shipped/four-differences.formula) and [odd-15-thirds-foreign](catalogue/shipped/odd-15-thirds-foreign.formula)), [minus-twelve-sums](catalogue/shipped/minus-twelve-sums.formula), [minus-six-sums-foreign](catalogue/shipped/minus-six-sums-foreign.formula), [dbl-line-neg-5m3s](catalogue/doubling/dbl-line-neg-5m3s.formula), [madd-line-neg-8m3s](catalogue/addition/madd-line-neg-8m3s.formula), [ladder-end-frame](catalogue/shipped/ladder-end-frame.formula) |
| [k]P, P-384, SVE2 | [svetimes.go](../code/small/gen/svetimes.go), [svetable.go](../code/small/gen/svetable.go) | [tpl-noz-6m2s](catalogue/doubling/tpl-noz-6m2s.formula), [odd-63-scaled](catalogue/shipped/odd-63-scaled.formula), [pairs-beside-start](catalogue/shipped/pairs-beside-start.formula), [dbl-pairs-beside-2m6s](catalogue/doubling/dbl-pairs-beside-2m6s.formula), [dbl-pairs-beside-last-3m4s](catalogue/doubling/dbl-pairs-beside-last-3m4s.formula), [madd-pairs-beside-9m3s](catalogue/addition/madd-pairs-beside-9m3s.formula) |
| [k]P, P-521, IFMA | [paired521.go](../code/small/gen/paired521.go), [rows521.go](../code/small/gen/rows521.go) | [p521-ifma256-windows-tables](catalogue/shipped/p521-ifma256-windows-tables.formula), [merged-digits-4-windows](catalogue/common/merged-digits-4-windows.formula), [affine-to-uvf-1s](catalogue/doubling/affine-to-uvf-1s.formula), [dbl-uvf-frame](catalogue/shipped/dbl-uvf-frame.formula), [madd-uvf-frame](catalogue/shipped/madd-uvf-frame.formula), [ladder-end-frame](catalogue/shipped/ladder-end-frame.formula) |
| [k]P, P-521, AVX2 | [times521.go](../code/small/gen/times521.go), [windows521.go](../code/small/gen/windows521.go), [slope521.go](../code/small/gen/slope521.go) | [odd-multiples-two-tables-scaled](catalogue/shipped/odd-multiples-two-tables-scaled.formula), [merged-digits-4-windows](catalogue/common/merged-digits-4-windows.formula), [slopes-52-sums-four-lanes](catalogue/shipped/slopes-52-sums-four-lanes.formula), [sum-from-slope-1m1s](catalogue/shipped/sum-from-slope-1m1s.formula), [slope-start-frame](catalogue/shipped/slope-start-frame.formula), [dbl2-slope-differences-5m9s](catalogue/doubling/dbl2-slope-differences-5m9s.formula), [dbl2-slope-last-frame-4m6s](catalogue/shipped/dbl2-slope-last-frame-4m6s.formula), [madd-tangent-half-z-8m5s](catalogue/addition/madd-tangent-half-z-8m5s.formula) |
| [k]P, P-384, x86-64 general registers | [times384x.go](../code/small/gen/times384x.go) | [odd-63-jacobian](catalogue/shipped/odd-63-jacobian.formula), [ladder-start-frame](catalogue/shipped/ladder-start-frame.formula), [dbl-tangent-negsq-4m4s](catalogue/doubling/dbl-tangent-negsq-4m4s.formula), [dbl-tangent-last-3m3s](catalogue/doubling/dbl-tangent-last-3m3s.formula), [madd-neg-tangent-half-10m3s](catalogue/addition/madd-neg-tangent-half-10m3s.formula), [ladder-end-frame](catalogue/shipped/ladder-end-frame.formula) |
| [k]P, P-384, AArch64 | [times384.go](../code/small/gen/times384.go) | [odd-multiples-63-jac](catalogue/shipped/odd-multiples-63-jac.formula), [ladder-start-1m1s](catalogue/shipped/ladder-start-1m1s.formula), [dbl-lagged-4m4s](catalogue/doubling/dbl-lagged-4m4s.formula), [dbl-lagged-end-4m3s](catalogue/doubling/dbl-lagged-end-4m3s.formula), [madd-neg-lagged-9m3s](catalogue/addition/madd-neg-lagged-9m3s.formula), [ladder-end-1m](catalogue/shipped/ladder-end-1m.formula) |
| [k]P, P-521, x86-64 general registers | [times521x.go](../code/small/gen/times521x.go) | [three-common-9m6s](catalogue/shipped/three-common-9m6s.formula), [ladder-double-4m4s](catalogue/shipped/ladder-double-4m4s.formula), [table-32-five-centres-217](catalogue/common/table-32-five-centres-217.formula), [slope-start-frame](catalogue/shipped/slope-start-frame.formula), [dbl-slope-3m4s](catalogue/doubling/dbl-slope-3m4s.formula), [dbl-slope-last-frame](catalogue/shipped/dbl-slope-last-frame.formula), [madd-tangent-common](catalogue/shipped/madd-tangent-common.formula) |
| [k]P, P-521, AArch64 | [a64times.go](../code/small/gen/a64times.go) | [three-common-9m6s](catalogue/shipped/three-common-9m6s.formula), [ladder-double-4m4s](catalogue/shipped/ladder-double-4m4s.formula), [table-32-five-centres-217](catalogue/common/table-32-five-centres-217.formula), [ladder-start-frame](catalogue/shipped/ladder-start-frame.formula), [dbl-tangent-uvf-4m3s](catalogue/doubling/dbl-tangent-uvf-4m3s.formula), [dbl-tangent-last-3m3s](catalogue/doubling/dbl-tangent-last-3m3s.formula), [madd-tangent-neg-7m4s](catalogue/addition/madd-tangent-neg-7m4s.formula), [ladder-end-frame](catalogue/shipped/ladder-end-frame.formula) |
| [k]G and [k]P, P-384, floating point, public data | [open384.go](../code/small/gen/open384.go) | [lanes-slope-enter](catalogue/shipped/lanes-slope-enter.formula), [plane-dbl-w-4m4s](catalogue/doubling/plane-dbl-w-4m4s.formula), [lanes-pair-tables](catalogue/shipped/lanes-pair-tables.formula), [lanes-column-sum](catalogue/shipped/lanes-column-sum.formula), [lanes-comb-tree](catalogue/shipped/lanes-comb-tree.formula), [level-2-pairs-y-to-2y](catalogue/common/level-2-pairs-y-to-2y.formula), [level-2-pairs-2y-to-y](catalogue/common/level-2-pairs-2y-to-y.formula), [lanes-comb-horner-start](catalogue/shipped/lanes-comb-horner-start.formula), [win4-full-8r4-twice-ready](catalogue/lanes/win4-full-8r4-twice-ready.formula), [lanes-horner-end](catalogue/shipped/lanes-horner-end.formula), [twice-ordinate-to-jacobian](catalogue/doubling/twice-ordinate-to-jacobian.formula) |

## Tools

Every file of the catalogue is tested on points, translated to Lean and compared with the statements proved in Lean. The first command below does all of this. Each of the other three is one of its steps.

~~~
bash tools/verify.sh                      # the three steps below and check_status.py; NO_LEAN=1 skips compare_lean.py
python3 tools/gen_all.py --check          # the generated files are what the generators write (no Singular)
python3 tools/check.py -q -n 12000        # numerical tests, about ten minutes of processor time
python3 tools/compare_lean.py             # builds NistP.Formulas.All and compares the elaborated statements with the files
~~~

These are the main tools. The first two can be given either a family or the id of a formula.

- `tools/check.py [FAMILY or ID]`: counts cost and rounds. It runs the programs on random points of P-521 and P-384 (if the formula's a permits), of random curves over large fields, and of curves over fields with 5 to 101 elements. For the smallest fields it goes through every curve and every point as far as the budget given by `-n` allows, and it reports the fields it covered. It takes an unknown option as `-q`, so `-h` starts a run over the whole catalogue.
- `tools/gen_all.py [FAMILY or ID]`: writes the Lean files under `../proofs/NistP/Formulas`, as well as `catalogue.json` and the tables. Given `--check`, it only compares and writes nothing.
- `tools/compare_lean.py` compares the programs, statements, costs and axioms, in the form Lean elaborates them, with the formulas. None of its code is shared with the generators.

The tools above, and the tables, are tested by three more:

- `tools/test_tools.py [FAMILY]`: introduces errors into formulas and requires `check.py` to reject them. The exceptions are errors in a branch of a masked selection (`sel`) whose value may not matter and errors in a term that a hypothesis `where v = 0` cancels, and the tool lists them. For `standard` it takes seconds; for all families, more than twenty minutes.
- `tools/test_compare.py`: introduces differences into the Lean files, and `compare_lean.py` must reject each one.
- `tools/check_status.py`: checks that the column "status" agrees with the formulas imported directly by the proofs about code, with [the tables above](#formulas-in-the-c-rust-and-go-implementations) and with the functions, methods and files that they name.

Python 3 is all that `check.py`, `test_tools.py`, `check_status.py` and `gen_all.py --check` require. For `compare_lean.py` and `test_compare.py` the Lean toolchain of `../proofs` is required, and proving new formulas requires Singular 4.3.2 ([REQUIREMENTS.md](../REQUIREMENTS.md)).

## Adding a formula

1. Write `catalogue/FAMILY/ID.formula`, following the example. If the formula uses new coordinates, add a coordinate system for them to the family's `reps.txt`.
2. Run `python3 tools/check.py ID` until it passes. For a wrong result, a missing exceptional case, or a listed case that does not fail, it prints a counterexample. Give `case` lines stating how each listed case fails.
3. Add the proof block. It has a `via` line for each group operation and can have a `mark` line where the program holds an intermediate point. `python3 tools/find_steps.py -w FILE` writes the block for most additions over common denominators, given [ghost lines](FORMAT.md#proofs-over-frames) for points that the program never forms. For a long chain of doublings and additions, use `generator gen_lanes.py` and a `chain`, described in [FORMAT.md](FORMAT.md#proofs-by-chains).
4. Run `python3 tools/gen_all.py ID`. Any statement it cannot prove is reported and left as `sorry`. Then run `python3 tools/compare_lean.py`; it builds the proofs.
