# 3. Addition

In a point addition, most multiplications are there to put off a single division, by keeping a denominator with each point. Most formulas of this chapter spend fewer multiplications on the denominators. Its main result is a method for summing many affine points in a tree. The tree works level by level over common denominators, with no inversion along the way, and needs fewer than eight multiplications per sum, whereas the standard addition of an affine point needs eleven. We measured the effect on time in our [C implementation](../code/small/README.md) by exchanging the trees in its bytecode programs. Substituting mixed Jacobian additions for the trees makes key generation in warm calls (calls back to back) spend [15 to 23% more time](#cost-of-a-tree) in the three [backends](01-problem.md#multipliers-and-backends) we compared: portable C, mulx (products in general registers) and ifma (52-bit multiply-adds in vector lanes).

| task | method | multiplications | compared with | [runs in](01-problem.md#implementations) |
|---|---|---|---|---|
| sum of eight affine points | [tree](#levels-and-trees) | 50 | 72 (Jacobian), 66 (XYZZ, which keeps $Z^2$ and $Z^3$ in place of $Z$) | main calls, routines |
| affine points that arrive singly | [sequential additions](#sequential-additions) | 9 each | 11 (Jacobian), 10 (XYZZ) | experiment |
| sixteen odd multiples, no inversion | [levels](#tables-of-odd-multiples) | 119 | 168 (co-Z) | related plans in routines |
| mixed addition that also gives the numerator of the tangent slope | [tangent update](#mixed-addition-with-the-tangent-update) | 11 | 13 (direct update) | both forms in routines and other methods |
| $2R$ plus a column of four comb table entries | [two sums](#doubling-as-two-sums) | 39 | 52 (Jacobian), 41 (doubling and tree) | main calls in portable C and Rust, routines |
| $2R+T$ for an affine $T$ | [parabola](#addition-through-a-parabola) | 17 | 18 (two chords) | main calls, routines |
| $16R+T$ in four lanes | [schedules](#windows-in-rounds-of-four) | 47 in 12 rounds of up to four parallel multiplications | 39 in 15 rounds | other method, in a related form of 13 rounds |

Among the methods timed in complete warm calls, trees give the biggest saving. Removing one or two multiplications from a step cuts less than a tenth from a warm call, and extra field additions can undo that saving.

The formulas in the table are incomplete. Each one fails on certain inputs, which are listed with it. [Chapter 6](06-exceptions.md) describes how [layouts](04-variable-base.md#additions-on-and-off-the-chain) of digits and tables avoid these inputs, and how the code handles the cases that remain. When a single addition must be complete, as in $[a]G+[b]P$ for secret scalars, [selecting between chord and tangent](06-exceptions.md#two-base-points) suffices and costs 0.3 to 2% of the call ([experiment](../bench/ablations/double-base/README.md)).

The methods in the table work on any short Weierstrass curve over a field whose characteristic is neither 2 nor 3; the counts 52 and 41 in the fifth row assume $a={-3}$. Trees are usable whenever many affine points are added together and pairs sharing an $x$-coordinate can be ruled out or, failing that, detected at the end by a zero denominator.

We write M for a multiplication of field elements and S for a squaring, and squarings are included whenever multiplications are counted. The mark Lean points to a theorem that depends on Lean's standard axioms and nothing else ([chapter 1](01-problem.md#notation-and-conventions)). The theorems on formulas also state the number of multiplications in each program of the [formula catalogue](../formulas/README.md) ([Lean](../proofs/NistP/Formulas/Costs.lean)). A [script](arguments/printed-additions/check.py) takes the programs printed in this chapter straight from the page, executes them on both curves, counts the multiplications in each, and tests the exceptional cases on a small curve ([output](arguments/printed-additions/out/check.txt)). Every formula file also [runs as bytecode](../bench/ablations/catalogue/README.md) on each backend as a test kernel that is compared with the group law and timed, even when no call uses its form.

Unless stated otherwise, timings of complete calls come from [experiments](../bench/ablations/programs/README.md) that exchange one part of a bytecode program in the C implementation. No [routine](../code/small/MACHINE.md#routines) runs in these experiments, their calls follow back to back, and their ranges cover both curves on Ice Lake, Granite Rapids and Zen 4. The bytecode interpreter adds a cost to each instruction of every form, a cost that [weighs more](../bench/ablations/programs/README.md#limits) on forms with many short ones.

## Standard formulas

For affine points with $h=x_2-x_1\ne0$, the slope is $\lambda=(y_2-y_1)/h$, which yields $x_3=\lambda^2-x_1-x_2$ and $y_3=\lambda(x_1-x_3)-y_1$. Evaluating them needs three multiplications and one inversion, the latter costing as much as dozens of multiplications. Every additional multiplication in the standard formulas is there to sidestep the inversion. The number of such multiplications grows as the operands have less in common.

| operands | cost | multiplications |
|---|---|---|
| affine, one inversion shared by many sums ([`affine-sums-8`](../formulas/catalogue/common/affine-sums-8.formula)) | 5M + 1S plus a share | 6 |
| the same $Z$ ([`zaddu-5m2s`](../formulas/catalogue/standard/zaddu-5m2s.formula)) | 5M + 2S | 7 |
| XYZZ and affine ([`madd-xyzz-8m2s`](../formulas/catalogue/standard/madd-xyzz-8m2s.formula)) | 8M + 2S | 10 |
| Jacobian and affine ([`madd-jac-7m4s`](../formulas/catalogue/standard/madd-jac-7m4s.formula)) | 7M + 4S | 11 |
| Jacobian and Jacobian ([`add-jac-11m5s`](../formulas/catalogue/standard/add-jac-11m5s.formula)) | 11M + 5S | 16 |

Adding two Jacobian points means reconciling two denominators. The mixed addition has one affine operand, and four of its eleven multiplications scale that operand by $Z^2$ and $Z^3$. XYZZ coordinates carry these two powers, $ZZ$ and $ZZZ$, and no $Z$. One multiplication drops out of the mixed addition, and one is added to the [doubling](../formulas/catalogue/standard/dbl-xyzz-7m2s.formula) for $a={-3}$. Points with equal $Z$ skip this scaling and are added in seven.

In the first row, many independent sums share Montgomery's simultaneous inversion, at three multiplications per inverted value (`batchInv_eq` and `batchGoC_eq`, [Lean](../proofs/NistP/Field/Batch.lean)). Still, one inversion is left ([chapter 7](07-inversion.md)). It is serial, and summing the results calls for another. We want a cost approaching these six or seven multiplications, with any inversion deferred to the end.

## Addition over a common denominator

Points with a common denominator add as though they were affine. With precomputed tables for the fixed point $G$, the multiple $[k]G$ consists largely of a sum of many affine points, every one of them known before the arithmetic begins ([chapter 5](05-fixed-base.md)). Such sums are the subject of this section, together with tables of odd multiples, which are built by the same method.

### Scales and isomorphic curves

When a point $(x,y)$ is stored with denominator $F$, or at scale $F$, what is stored is the pair $(X,Y)=(xF^2,yF^3)$. Pairs of this kind are the affine points of

```math
y^2=x^3+aF^4x+bF^6 ,
```

a curve that is isomorphic to the original one ([Lean](../proofs/NistP/Formulas/Frame.lean)). Neither $a$ nor $b$ appears in the chord formula, and so the formula remains valid on that curve without change, with $F$ taking no part in the computation.

The division in the chord formula can be deferred by the same device. Write $e=y_2-y_1$; the values $x_3h^2=e^2-(x_1+x_2)h^2$ and $y_3h^3$ are polynomials in the inputs and express the sum at scale $Fh$. Successive additions carry the result from scale to scale, and one final inversion leads back to the original curve.

Meloni's co-Z addition ([2006/216](https://eprint.iacr.org/2006/216); also [2010/309](https://eprint.iacr.org/2010/309), [2011/338](https://eprint.iacr.org/2011/338)) is this construction applied to two points. Goundar and Joye ([J. Cryptogr. Eng. 2016](https://marcjoye.github.io/papers/GJ16isom.pdf)) explain it through isomorphic curves, the view taken here; Fay ([2014/1014](https://eprint.iacr.org/2014/1014)) and libsecp256k1 maintain a whole table over one $Z$.

Once $g^2$ and $g^3$ are known, two multiplications rescale a stored point from $F$ to $Fg$. The reverse direction costs less, since a Jacobian point $(X,Y,Z)$ on the curve at scale $Fg$ is the same as the point $(X,Y,Zg)$ on the curve at scale $F$, and its tangent numerator does not change. This is the fourth coordinate $L=3X^2+aZ^4$ of [chapter 2](02-doubling.md#tangent-coordinates), with $a$ the coefficient of the curve at that scale. A doubling that computes $XN^2$ and $N^4$, where $N=2Y$, has in passing rescaled its input $(X,N)$ to the scale of its output.

### Levels and trees

Without an inversion, independent sums can be brought to one common scale, after which their results are added by the same method, level by level. Two co-Z sums that are computed independently finish at different scales, $Fh_1$ and $Fh_2$, and in co-Z form neither can be added to the other. This is resolved by first putting the two slopes over a common denominator. If a slope is written as $e/h=el/(hl)$ for an arbitrary $l\ne0$, the sum comes out at scale $Fhl$. Here $l$ is referred to as the cofactor of the sum; setting $l=1$ produces the co-Z addition. With cofactor $h_2$ assigned to the first pair and cofactor $h_1$ to the second, both sums arrive at scale $Fh_1h_2$.

Schroeppel and Beaver ([SAND2003-4282](https://www.osti.gov/biblio/918256), section 6) give a method for adding many affine points level by level, in which the sums of a level share one inversion. That inversion can be dispensed with by using cofactors. Any number of independent sums may make up a level. The scale is multiplied by $Q$, the product of their differences $h_i$, and the cofactor of pair $i$ is $l_i=Q/h_i$, the product of the other differences. Again the results are affine points, all on one curve, so they can be paired for the next level, and so on until one point is left.

<img src="../figures/03-tree.png" width="540" alt="A tree of seven chords. Top: four copies of one curve, each with two points, their chord, its third point, and the difference of x-coordinates marked h1 to h4. The four third points move to two copies of an isomorphic curve, at scale Q1 = h1 h2 h3 h4; the next two move to one copy of a further isomorphic curve, at scale Q1 Q2 with Q2 = h5 h6. The last third point is minus the sum of all eight. No inversion is performed. Below, bars counting multiplications for eight points: tree 50, of which 16 compute the shared denominators; sequential additions 60; XYZZ 66; Jacobian 72.">

*Figure 3.1. Eight points added in three levels, each level on a new isomorphic curve with a faint drawing of the original behind it, together with the number of multiplications for four methods; those spent on the shared denominators are in orange.*

The cofactors $l_i$ come from Montgomery's simultaneous inversion, halted short of the inversion itself. [Gaudry and Morain](https://doi.org/10.1145/1145768.1145791), and Zimmermann in [Kruppa's thesis](https://hal.univ-lorraine.fr/tel-01748662), employ it in this form when comparing fractions. When there are $m\ge2$ pairs, $Q$ and all the $l_i$ follow from $3m-5$ multiplications (`othersProg_spec` proves the values and the count, [Lean](../proofs/NistP/Formulas/Levels/Count.lean)). Most of these multiplications form running products of the $h_i$ from both ends, two chains that can run side by side; the [routine in general registers](../code/small/gen/times384.go) for $[k]P$ on P-384 runs them side by side as it builds its table on AArch64.

Sharing a denominator also means sharing a failure. If even one pair has equal $x$-coordinates, $Q$ becomes zero and the entire tree is lost. This is the only possible failure. For finite points at a nonzero initial scale, the final scale is nonzero if and only if every pair at every level had distinct $x$-coordinates; moreover, a nonzero final scale guarantees a correct result ([Lean](../proofs/NistP/Formulas/Levels/Tree.lean), for trees of any size). The ways layouts avoid such pairs are treated in [chapter 6](06-exceptions.md).

### The symmetric form

Written in symmetric form, the chord formula saves one of the six multiplications in each sum of a level. A level raises the scale by a factor $Q=hl$. This multiplies $x$-coordinates by $W=Q^2$ and $y$-coordinates by $C=Q^3$. Both powers are common to every sum in the level, while each input value that must be rescaled adds one multiplication. In the symmetric form there is one value fewer to rescale.

Define $s=x_1+x_2$ and $r=y_1+y_2$. The $x$-coordinate $\lambda^2-s$ of the third point of the chord calls for $sQ^2$. Computing its $y$-coordinate from an endpoint of the chord brings in $x_1Q^2$ as a further product. But the chord also passes through the midpoint $(s/2,r/2)$. From that point, twice the $y$-coordinate is $r+\lambda(2x_3-s)$, an expression that reuses $sQ^2$.

<img src="../figures/03-midpoint.png" width="540" alt="A curve with a chord through P1 and P2 and its third point. The midpoint of P1 and P2 lies on the chord at (s/2, r/2); an orange slope triangle runs from it to the third point, and a grey one from the endpoint P1. Below, the multiplications of one addition as cells: six multiplications from an endpoint, among them both W times s and W times x1; five from the midpoint, where W times s is used for both coordinates.">

*Figure 3.2. The third point of a chord, computed once from an endpoint and once from the midpoint, with the multiplications one sum needs in each case.*

The program below keeps $e=y_2-y_1$ from before and writes the slope as $m/Q$, where $m=el$. Two multiplications inside brackets share one modular reduction, which formula files mark with a D in their names. Names used in a program are local to that program.

<!-- prog: sum -->
```
sum(s, e, r, l, W, C):
m = e·l      w = W·s      X = m² − w      N = [m·(2X − w) + C·r]
```

`sum` has five multiplications. It returns the third point of the chord, $-(P_1+P_2)$, at scale $FQ$, with $N=2Y$. Negations and small factors involve no multiplication, but each of them is a pass over the limbs. A level therefore returns the third point and $2y$ as they are, and the sign is folded into the signs of the table entries. Inputs that hold $2y$ are handled with $W=4Q^2$ and $C=4Q^3$, which puts the result at scale $2FQ$ ([`level-2-pairs`](../formulas/catalogue/common/level-2-pairs.formula)).

One variant of `sum` converts $2y$ back into $y$. If levels alternate between it and `sum`, few values are doubled, so limbs are kept small. Tables can also store [halved coordinates](05-fixed-base.md#encoding-of-table-entries), $(x/2,y/2)$. The variant takes $e$ and $r$ formed from $2y$, $W=2Q^2$ and $C=2Q^3$, and returns the third point at scale $2FQ$ with its true $y$ ([`level-2-pairs-2y-to-y`](../formulas/catalogue/common/level-2-pairs-2y-to-y.formula); the other variants share its folder):

<!-- prog: hsum -->
```
m = e·l      w = W·s      x = m² − 2w      y = [m·(x − w) + C·r]
```

The symmetric form for a single pair, with $l=1$, is classical (Chudnovsky and Chudnovsky 1986, `add-1986-cc-2` in the EFD; [IEEE 1363-2000](https://doi.org/10.1109/IEEESTD.2000.92292), A.10.5). It is no cheaper in that case, because the form computed from an endpoint gets $h^3$ as the difference $x_2h^2-x_1h^2$, without a multiplication.

### Cost of a tree

A level of $m\ge2$ sums needs five multiplications per sum, $3m-5$ for the cofactors and two for $W$ and $C$:

```math
5m+(3m-5)+2=8m-3 .
```

This stays under eight per sum, and the count of reductions is $7m-3$. A level holding a single sum needs six. It is not known whether a level of $m$ sums can do with fewer than $8m-3$.

With the eight points of Figure 3.1, the levels cost 29, 13 and 6 multiplications, $Z$ costs two more, and the total is 50. In general $n=2^k$ points take $8(n-1)-2k$. For other sizes, pairing neighbours also remains under $8(n-1)$ ([tallied](arguments/printed-additions/out/check.txt) up to 1,024). The following table compares trees with additions in sequence, among them the nine-multiplication form described below.

| multiplications for adding affine points | 4 | 8 | 16 | 32 |
|---|---|---|---|---|
| tree, including $Z$ ($Z^2,Z^3$ cost two more) | 20 | 50 | 112 | 238 |
| [sequential additions](#sequential-additions), nine each | 24 | 60 | 132 | 276 |
| XYZZ, ten each | 26 | 66 | 146 | 306 |
| Jacobian, eleven each | 28 | 72 | 160 | 336 |

A second advantage is that the sums of a level are mutually independent and can fill vector lanes or, in scalar code, cover one another's latencies. [Chapter 4](04-variable-base.md#paired-windows) builds on single wide levels and [chapter 5](05-fixed-base.md) on whole trees.

Both effects were measured by replacing the trees in key generation, each of which sums one column of a comb, with additions in sequence, done for all columns side by side ([method](../bench/ablations/programs/README.md), [readings](../bench/ablations/results/)). The table reports the resulting slowdown of complete calls. In the first three columns of the table, the precomputed tables, the lookups and the steps $2R+T$ that join the columns of the comb are unchanged. The layouts are those chosen for trees, except that the portable code uses the [other layout](../code/small/C.md#other-methods-and-layouts) TOP, which has such steps, instead of its own layout, which joins its columns by [two sums](#doubling-as-two-sums). In every form, the lookups come first. The last two columns of the table replace more: on a comb of four tables whose columns are joined by two sums, each step of the comb becomes a doubling and four additions in sequence.

| extra time for key generation | portable | mulx | ifma | four tables, portable | four tables, mulx |
|---|---|---|---|---|---|
| with sequential additions in nine | 7 to 8% | 6 to 9% | 9 to 13% | 7 to 10% | 11 to 19% |
| with XYZZ additions | 11 to 14% | 12 to 16% | 13 to 16% | 11 to 14% | 15 to 23% |
| with Jacobian additions | 15 to 22% | 17 to 23% | 17 to 22% | 17 to 22% | 24 to 34% |

Part of the gain in ifma comes from one instruction of the interpreter: it finishes a level whose sums come in multiples of four, and it saves 5 to 8% of the call. Jacobian additions take 10 to 16% longer than trees without that instruction. The advantage of trees is largest in warm calls. If code and tables are fetched from memory, Jacobian additions take 4 to 19% longer in the first three columns, and sequential additions in nine range from 4% less time to 6% more; the 4% reduction is within the spread.

The program below, for instance, adds four points with 20 multiplications. At level 1 there are two sums, each using the other's $h$ as its cofactor. Level 2 is one sum over inputs holding $2y$, with final scale $Z$. It costs the same as the formula catalogue's [`tree-4`](../formulas/catalogue/common/tree-4.formula) ([Lean](../proofs/NistP/Formulas/Common/Tree4.lean)), which differs in its signs and uses $2y$ at level 1 as well.

<!-- prog: tree4 -->
```
level 1    h₁ = x₂ − x₁     h₂ = x₄ − x₃     Q = h₁·h₂     W = Q²     C = W·Q
           u₁, v₁ = sum(x₁ + x₂, y₂ − y₁, y₁ + y₂, h₂, W, C)
           u₂, v₂ = sum(x₃ + x₄, y₄ − y₃, y₃ + y₄, h₁, W, C)
level 2    h = u₂ − u₁      W = 4h²          C = W·h       Z = 2Q·h
           X, N = sum(u₁ + u₂, v₂ − v₁, v₁ + v₂, 1, W, C)
```

Two subtrees can be at different scales. The final scale of each is the scale of its last level's inputs multiplied by the product of that level's differences. If the cofactors of that level are multiplied by the other subtree's final scale, and $W$ and $C$ are formed from the enlarged $Q$, the two results come out at the same scale, and no point has to be rescaled. We call this lifting. When each last level is a single sum, lifting requires three additional multiplications per side, or two if the final scales are computed in any case ([`join-two-pairs`](../formulas/catalogue/common/join-two-pairs.formula)). Rescaling a finished point by a factor $g$ needs four, counting $g^2$ and $g^3$.

<details><summary>Cost of a single sum, other sizes, and doublings in a level</summary>

An affine sum does without the two multiplications by $W$ and $C$; they are what avoiding the inversion costs. [Test kernels of the same construction](../bench/ablations/vector/README.md) for eight independent points (IFMA-512) show a sum in a level of two pairs running in 0.61 to 0.72 of the time of a mixed Jacobian addition without its multiplication for $Z$, on both curves and on Ice Lake, Granite Rapids and Zen 4. On the critical path of a sum lie three multiplications, $m$, $m^2$ and $m(2X-w)$, each of which must wait for the carries of the preceding one. Two sums are best interleaved, and the multiplications for the cofactors go in the gaps.

The cofactors need one multiplication for two pairs, seven for four and nineteen for eight, which raises the cost of a sum in a wide level. A point left over at a level needs rescaling, which is why trees are best suited to powers of two: eight points take 50 multiplications, and nine take 63, or [61](arguments/table-plans/out/trees.txt) as a tree of eight followed by a mixed addition. Counted in multiplications, [three-point additions](#addition-through-a-parabola) shorten a tree in levels at every size up to 64 except two and four ([tally](arguments/printed-additions/out/check.txt)). Eight points split as 3 + 3 + 2 need [47](../formulas/catalogue/common/tree-8-47.formula) multiplications ([Lean](../proofs/NistP/Formulas/Common/Tree847.lean)) but [88 linear operations](arguments/alternatives-points/out/catalogue.txt) where pairs need 62. [As bytecode](../bench/ablations/catalogue/README.md#formulas) this split is the slower form, and no call uses it. For the other sizes, see the [family of trees](../formulas/catalogue/common/README.md).

Schroeppel and Beaver (section 6.1) put the tangent's denominator $2y$ into a batch, treating it like any difference of $x$-coordinates. It can join the product $Q$ in the same way, which puts the double at the scale of the level's sums ([Lean](../proofs/NistP/Formulas/Levels/Round.lean), for levels of sums, sum-and-difference pairs and doubles). This needs the tangent's numerator on the current curve. Tables of multiples make use of it, but $[k]G$ does better [without a doubling](#doubling-as-two-sums).

In the batch addition of [snarkVM](https://github.com/ProvableHQ/snarkVM), a doubling is computed with the chord formula, whose inputs need not be on the curve. If $\mu=(3x^2+a)/2$, then the points $(x-y,y-\mu)$ and $(x+y,y+\mu)$ are on the tangent at $P=(x,y)$ and have $P$ as their midpoint, so `sum` applied to them returns $-2P$ ([`double-as-chord`](../formulas/catalogue/public/double-as-chord.formula)). No call uses it.

</details>

### Sequential additions

Affine points arriving one at a time can each be added into an accumulator $R$ for nine multiplications per point. In XYZZ coordinates, where $ZZ=Z^2$ and $ZZZ=Z^3$, the figure is ten. The saving comes from forming the $Y$-coordinate of the accumulator only at the end. The same device appears in barretenberg, whose function [`chain_add`](https://barretenberg.aztec.network/api/biggroup__impl_8hpp_source) keeps $y$ unformed through affine additions to spare a reduction in a circuit.

Take two XYZZ additions in succession. The earlier adds the entry $`T_\ell=(x_\ell,y_\ell)`$ and can end with $`Y=H-y_\ell\,ZZZ`$, where $H$ is the slope times the difference of $x$-coordinates between the sum and that entry. The later adds $T=(x,y)$ and begins with $`y\,ZZZ-Y`$. Their products share the factor $ZZZ$, so a state that holds $H$ instead of $Y$ lets the two multiplications merge into one, $`(y+y_\ell)\,ZZZ-H`$.

<img src="../figures/03-run.png" width="540" alt="A curve. The previous chord runs from the table entry T-ell at the upper right to minus R on the oval, the next chord from minus R to minus T at the lower right, passing through the new accumulator value R prime. At the right, one vertical bar runs from the y-coordinate of T-ell to that of minus T, a length y-ell plus y known from the table. The y-coordinate of minus R cuts it into the part stored from the previous step, H, and the rise of the next chord, r, which is the whole bar minus H.">

*Figure 3.3. Two successive chords through −R, the second shown mirrored; their rises H and r sum to y<sub>ℓ</sub> + y.*

<!-- prog: run -->
```
U = x·ZZ         r = (y + yℓ)·ZZZ − H          h = U − X       I = h²     J = h·I
V = U·I          X' = r² − 2V + J              H' = r·(V − X')
ZZ' = ZZ·I       ZZZ' = ZZZ·J                  yℓ' = y
```

Each addition is 7M + 2S. As polynomials its results agree with those of the XYZZ addition, so the exceptions coincide as well, $R={\pm T}$ ([formula](../formulas/catalogue/addition/chain-add-7m2s.formula); sum and exceptions in [Lean](../proofs/NistP/Formulas/Addition/ChainAdd7m2s.lean)). When the two are built into test kernels in the same way, the XYZZ addition takes 6 to 11% longer ([scalar](../bench/ablations/scalar/README.md), and [eight P-384 points](../bench/ablations/vector/README.md) in IFMA-512). Key generation that adds its entries in sequence takes [3 to 6% longer](../bench/ablations/programs/README.md#results) when it uses the XYZZ addition.

Starting the sequence from two affine points costs 3M + 2S ([formula](../formulas/catalogue/addition/chain-start-3m2s.formula)), and ending it takes one multiplication, $`Y=H-y_\ell\,ZZZ`$.

<!-- prog: runstart -->
```
h = x₁ − x₀      r = y₁ − y₀      ZZ = h²      ZZZ = h·ZZ      V = x₁·ZZ
X = r² − 2V + ZZZ        H = r·(V − X)        yℓ = y₁
```

If $H$ is left unreduced, a step has eight reductions ([formula](../formulas/catalogue/addition/chain-add-open-5m2s1d.formula)). On the state that holds $H$ as one value, with free inputs and with precisely the outputs $X'$, $H'$, $ZZ'$ and $ZZZ'$, nine multiplications are the minimum for programs that are homogeneous both in $Z$ and in the scale of the curve (`isLeast_nine_run`, [Lean](../proofs/NistP/Formulas/LowerBound/HomogeneousRun.lean); [appendix D](D-bounds.md#homogeneous-programs)).

In terms of multiplications, a tree pulls ahead once there are four or more points. For four points it gives the sum along with $Z^2$ and $Z^3$, the same outputs as the sequence, after 21 multiplications ([`tree-4-powers-17m5s`](../formulas/catalogue/common/tree-4-powers-17m5s.formula) without its $Z$), where the sequence needs 24. One more XYZZ addition extends the tree to five points for a total of 31. Sequential addition reaches five points with 33.

On the other hand, the tree must have its entries early. Every $x$-coordinate in a level has to be available before the denominator of that level is computed. Beyond that, the tree involves more code and depends on a good instruction schedule. Sequential addition reads the entries individually and lets each table lookup overlap the addition before it. This makes it a good match for large tables whose lookups are interleaved with the multiplications.

### Levels with an inversion

A level has the further option of inverting its denominator and returning to affine points; in scalar code this is worthwhile only when the level has roughly forty sums or more. An affine sum needs six multiplications, whereas a sum in a wide level needs eight. For a level of $m$ sums this saves $2m$ multiplications, and any inversion cheaper than that is profitable. Measured in multiplications whose operands are independent, as within a level, an inversion costs [62 to 111](../bench/results/ratios.txt) in mulx and 173 to 245 in ifma, so the threshold is 31 to 56 sums in mulx and 87 to 123 sums in ifma.

Sharing the inversion is what makes the approach worth its cost, whether among [eight scalars](05-fixed-base.md#eight-way-batches) or in [batch verification](08-verification.md#batch-verification). For batches, the [further call](../code/small/C.md#further-calls) `fastp_check_claims`, which checks Schnorr-type equations, adds up the rows of its comb as affine points and shares one inversion among 88 or 96 sums, as many as its memory holds (`row` in [public.h](../code/small/c/public.h)). The numbers are public, so the inversion may stop early.

The batch addition in snarkVM, built around a true inversion, shortens the critical path. In its forward pass the numerator of each slope is multiplied by the running product, and the backward pass recovers the slope with one multiplication, at depth three, not four, and without an array of prefix products. `row` keeps the prefix products instead, in eight chains side by side. In a [test kernel](../bench/ablations/methods/slopes.c) on P-521 in portable C, a sum takes up to 3% less time with the shorter path.

### Tables of odd multiples

For a variable point $P$, the computation of $[k]P$ by windows begins with a table of the odd multiples $P,3P,5P,\dots$. Built in levels, this table needs about a third fewer multiplications than repeated co-Z additions; neither needs an inversion. In scalar code (portable and mulx) with six-bit windows and 32 entries, the difference is [2 to 3% of ECDH](../bench/ablations/multiples/README.md). When the multiples share a scale, they are affine points of an isomorphic curve, on which the remainder of the computation proceeds ([chapter 4](04-variable-base.md#single-table-windowed-method)). Because the multiples depend on one another, arranging them into levels of independent sums requires a plan.

The main tool is the conjugate addition of Longa and Gebotys ([2008/526](https://eprint.iacr.org/2008/526)): the sum and the difference of two points have denominators that coincide, and the two share most of their multiplications. A few even multiples, the centres, are reached by doubling, and entries are placed on both sides of each centre: two pairs, $12P\pm P$ and $12P\pm3P$, give four entries. After $2P$, five levels build sixteen entries, twelve of them in the last level. In the plan below, a number $k$ is short for $kP$.

```
level 1    3 = 2 + 1
level 2    6 = 2·3
level 3    12 = 2·6
level 4    5, 7 = 6 ∓ 1             24 = 2·12
level 5    9 … 15 = 12 ∓ 1, 3       17 … 31 = 24 ∓ 1, 3, 5, 7
```

In contrast to a tree, each sum has an old entry as one of its inputs, and that entry stays in the table. Those old entries have to be moved to the level's new scale regardless, at two multiplications per entry, $xW$ and $yC$, where $W=Q^2$ and $C=Q^3$ belong to the level. A sum exploits this by being computed from its chord's endpoint at the old entry, where both values are already available. That leaves three multiplications for each new entry, excluding the cofactors and the rescaled $x$-coordinate of the centre, which are common to its sums.

Doublings are also inexpensive, since the [tangent identity](02-doubling.md#the-tangent-identity) obtains the numerator of the tangent at a centre from the chord or tangent that produced that centre ([Lean](../proofs/NistP/Formulas/Over.lean)).

This plan costs [119 multiplications](../formulas/catalogue/common/table-16-rounds-119.formula) and no inversion; repeating co-Z additions of $2P$ costs $11k-8$ for $k$ entries, here [168](../formulas/catalogue/common/table-16-coz.formula). The denominator vanishes only for points whose order either is odd and at most 31 or divides 24 ([Lean](../proofs/NistP/Formulas/Common/Table16Rounds119.lean)), and on our curves this leaves no exceptional step ([Lean](../proofs/NistP/Scalar/TablePlans.lean)).

With six-bit windows the table has thirty-two entries. Using the centres 6, 12, 24 and 48, a plan builds them in [215 multiplications](../formulas/catalogue/common/table-32-chain-215.formula), compared with 344 in co-Z form. Scaling $3P$ and $12P$ by powers that are already available lowers the count to [212](../formulas/catalogue/common/table-32-chain-212.formula). In wide lanes, two levels suffice after six doublings: the first level forms 3, 5 and 7 times $P$ and 3, 5 and 7 times $8P$, and the second forms sums and differences around the centres 8, 24, 40 and 56 with 1, 3, 5 and 7, a construction that no code here implements. The routines that compute $[k]P$ by six-bit windows over one table build that table in levels around centres, starting from a point in Jacobian coordinates. For P-384 they use the centres 6, 12, 24 and 48 and build the table in [217 multiplications](../formulas/catalogue/shipped/odd-63-jacobian.formula) on [x86-64](../code/small/gen/times384x.go). For P-521 they use [five](../formulas/catalogue/common/table-32-five-centres-217.formula) centres: 12, 24, 36, 48 and 60 ([x86-64](../code/small/gen/times521x.go), [AArch64](../code/small/gen/a64times.go)).

<details><summary>Other plans and affine tables</summary>

Complete calls do not reveal differences of a few multiplications: in complete calls, plans of 211, 212 and 215 [differ by at most 1%](../bench/ablations/multiples/README.md). The plan can therefore be chosen according to other needs. On AArch64, the [routine in general registers](../code/small/gen/times384.go) for P-384 runs the table as loops over a few short pieces of code, in about 230 multiplications ([program](../formulas/catalogue/shipped/odd-multiples-63-jac.formula)), and [that in SVE2](../code/small/gen/svetable.go) follows [a form with more squarings](../formulas/catalogue/shipped/odd-63-scaled.formula). The [whole programs](../formulas/catalogue/shipped/README.md) of the formula catalogue have 212 to 228 multiplications for thirty-two entries, and 121 to 139 multiplications for sixteen entries in forms that no call uses. No call uses the shortest plans we know: [117](../formulas/catalogue/common/table-16-rounds-117.formula) ([Lean](../proofs/NistP/Formulas/Common/Table16Rounds117.lean)) and [116](../formulas/catalogue/common/table-16-steps-116.formula) ([Lean](../proofs/NistP/Formulas/Common/Table16Steps116.lean)) for sixteen entries, and [211](../formulas/catalogue/common/table-32-chain-211.formula) ([Lean](../proofs/NistP/Formulas/Common/Table32Chain211.lean)) for thirty-two entries. A [heuristic search over plans](arguments/README.md#table-plans) turns up nothing shorter.

An odd multiple is also a signed sum of $P,2P,4P,\dots$, so the levels that build the tables of a [comb](04-variable-base.md#one-sign-per-base) also build these tables. The [other methods](../code/small/C.md#other-methods-and-layouts) build their tables in this way ([windows.c](../code/small/c/windows.c)). For one table of 32 entries, this costs 2 to 4% of ECDH over the plan of 215. The routines for [paired windows](04-variable-base.md#paired-windows) build two tables of sixteen entries from one chain of doublings, in four lanes ([IFMA](../code/small/gen/paired521.go), [AVX2](../code/small/gen/windows521.go)).

Affine tables are treated by Longa and Miri ([2008/051](https://eprint.iacr.org/2008/051)), who end with one inversion, and by Dahmen, Okeya and Schepers ([2007/268](https://eprint.iacr.org/2007/268)), who construct $k$ affine entries with $14k-11$ multiplications and one inversion and use no memory beyond the table itself. Affine entries are a good match for variable-time code: there, entries for $G$ and for $P$ can be mixed on the original curve. A plan in levels reaches sixteen such entries with [123 multiplications and an inversion](../formulas/catalogue/common/table-16-affine-one-inversion.formula). Constant-time $[k]P$ can skip the inversion thanks to the common denominator.

</details>

## Additions between doublings

A computation of $[k]P$ is a chain of dependent steps. In each window the accumulator $R$ goes through several doublings before a table entry is added to it. The computation of $[k]G$ retains a few doublings too. The formulas in this section tailor every addition to its neighbouring doublings. Most save one or two multiplications in a step or, in vector code, spend more multiplications to cut the number of rounds.

### Mixed addition with the tangent update

A mixed addition can also output the tangent numerator for the next doubling and still cost 7M + 4S, like the standard mixed addition. The alternative, computing the numerator directly, adds two multiplications, and the preceding doubling saves one of them. In practice the two forms turn out almost equally fast.

In [chapter 2](02-doubling.md#tangent-coordinates) a doubling operates on four values: $X$, $N=2Y$, $Z$, and $L$, the numerator of the tangent slope. It produces the $L$ that the following doubling reads. Any addition inserted between two doublings must provide $L$ for the sum it returns. On the curve $y^2=f(x)$, with a chord of slope $\lambda$, the [tangent identity](02-doubling.md#the-tangent-identity) expresses the numerator at the sum $(x_3,y_3)$, for every value of $a$:

```math
f'(x_3)=(x_3-x_1)(x_3-x_2)-2\lambda y_3 .
```

Hamburg's ladder ([2020/437](https://eprint.iacr.org/2020/437)) and others of its kind build this identity into their step.

Every quantity on the right is already available inside a mixed addition. Work at the new scale $Z'$, and call $J$ the difference between the $x$-coordinates of the two operands, and $E$ and $E-J$ the differences between the $x$-coordinate of the sum and theirs. The slope is $-r/Z'$, and twice the $y$-coordinate of the sum is $N'$. In these terms the identity reads $L'=E(E-J)+rN'$. Evaluating it takes two multiplications on top of the eleven, bringing the count to 13 ([9M + 4S](../formulas/catalogue/addition/madd-tangent-9m4s.formula) or [10M + 3S](../formulas/catalogue/addition/madd-tangent-10m3s.formula)). Variants of this form run in three routines for $[k]P$ in general registers, which are the routines for P-384 on [x86-64](../code/small/gen/times384x.go) and [AArch64](../code/small/gen/times384.go) and the routine for P-521 on [x86-64](../code/small/gen/times521x.go). Variants also run in SEVEN_FIRST and EIGHT, which are two of the [other methods](../code/small/C.md#other-methods-and-layouts).

The two extra multiplications need not be paid for separately: both fold into work that happens regardless. In chapter 2, the [second seven-multiplication doubling](02-doubling.md#other-seven-multiplication-forms) takes its numerator as $L=UV-F+N^2$, with $UV$ and $N^2$ counted among its seven multiplications. That doubling stores $U$, $V$ and $F$ instead of $L$, and the letter $F$ does not denote a scale here. What is left for the addition is to produce $U$, $V$ and $F$ without any multiplication.

Computed directly, $N'=2(JN+Er)$ takes two multiplications. The two products we actually form are $c=J(N+E)$ and $d=E(r-J)$. In $c+d=JN+Er$, equal to $N'/2$, the terms $\pm JE$ cancel, while $d$ picks up the term $EJ$ required by the tangent identity. The program below adds the affine point $(x,y)$ to $(X,N,Z)$ ([`madd-tangent-7m4s`](../formulas/catalogue/addition/madd-tangent-7m4s.formula), [Lean](../proofs/NistP/Formulas/Addition/MaddTangent7m4s.lean)):

<!-- prog: handover -->
```
zz = Z²      h = x·zz − X       r = 2y·Z·zz − N
I = h²       J = 4h·I           B = 4X·I           E = r² − J − 3B
c = J·(N + E)                   d = E·(r − J)
X' = E + B   N' = 2c + 2d       Z' = I + zz − (h + Z)²
U' = E − N'   V' = E + N' − r   F' = −d
```

It totals 7M + 4S, as much as a standard mixed addition, while also producing the tangent. Correctness follows from $U'V'+d+N'^2=E(E-J)+rN'$, where $J=4h^3$. The factor $N+E$ sums terms whose weights in $Z$ differ; it is the device behind the [seven-multiplication doublings](02-doubling.md#seven-multiplications). Its exceptional cases match those of any mixed addition: $R={-T}$ yields a valid $O$, whereas $R=T$ yields $(0,0,0)$, and the same holds for $R=O$ if it is stored in the form that the formulas output, with $N^2=4X^3$. The form with the opposite sign ([`madd-tangent-neg-7m4s`](../formulas/catalogue/addition/madd-tangent-neg-7m4s.formula)) runs in the chains of routines on P-521 [with IFMA](../code/small/gen/rows521.go) and [on AArch64](../code/small/gen/a64times.go) (as 8M + 3S), and in the methods SEVEN and PAIRED.

These additions let the doublings of chapter 2 carry on through a whole chain. The next table gives the cost of one window and charges seven multiplications to each doubling in [tangent coordinates](02-doubling.md#tangent-coordinates).

| a window of $m$ doublings and an addition | multiplications |
|---|---|
| standard formulas | $8m+11$ |
| addition updating $L$ with 13 multiplications (the [preceding doubling](../formulas/catalogue/doubling/dbl-tangent-last-3m3s.formula) leaves out its own $L'$) | $7m+12$ |
| addition updating $L$ with 11 multiplications | $7m+11$ |

A window made of six doublings and an addition uses 54 or 53 multiplications, or 59 with the standard formulas. Eliminating the last multiplication, going from 54 to 53, introduces three field additions and widens the operands. In [identically built scalar test kernels](../bench/ablations/scalar/README.md), the times of windows that differ only in their addition are at most about 2% apart on each curve. The gap is no wider than the one between the results of two timed searches for instruction schedules. [Chapter 15](15-worth.md#variable-base-multiplication) reports what tangent coordinates gain over a complete call.

<details><summary>Variants</summary>

Longa ([2008/100](https://eprint.iacr.org/2008/100)) tailors the outputs of each step to the operation after it. The addition has no use for $L$, so the doubling before it leaves out $L'$ or uses that multiplication for $Z^3$. Alternatively the addition can output the chord itself, given by its slope and two differences of $x$-coordinates, which pushes the two multiplications into the following doubling ([`madd-line-8m3s`](../formulas/catalogue/addition/madd-line-8m3s.formula)). Variants of this run in the chain of the [run-time comb on P-384 with IFMA](../code/small/gen/rows384.go) and in the methods SPLIT and TRIPLED.

The eleven-multiplication form is one member of a family. For any constant $t$, taking $c=J(N+tE)$, $d=E(r-tJ)$, $U'=E-tN'$ and $V'=tE+t^2N'-r$ leads to $tL'=U'V'+d+t^3N'^2$, which determines $L'$ if $t\ne0$, and states with a different scaling are handled for the same cost ([`madd-tangent-family`](../formulas/catalogue/addition/madd-tangent-family.formula), [Lean](../proofs/NistP/Formulas/Addition/MaddTangentFamily.lean)). The [family of additions](../formulas/catalogue/addition/README.md) contains the corresponding forms for other operands.

</details>

### Doubling as two sums

Each step of a comb for $[k]G$ ([chapter 5](05-fixed-base.md)) doubles the accumulator $R$ once and then adds a column of table entries. Doubling calls for the tangent at $R$ and a separate formula, yet two sums inside the tree of the column can replace it. A four-entry column then comes to 39 multiplications, two fewer than the 41 obtained by doubling before the tree. The saving is at most 5% of a warm key generation, and the exceptional cases become easier to reach.

Eisenträger, Lauter and Montgomery ([2002/112](https://eprint.iacr.org/2002/112)) showed how to avoid a doubling by writing $2R+A$ as $(R+A)+R$, two chords, and the intermediate point can be left without a $y$-coordinate. The co-Z form of this step is due to Longa and Miri ([2008/051](https://eprint.iacr.org/2008/051)), and the co-Z ladder ([2010/309](https://eprint.iacr.org/2010/309), section 4.1) advances by $(R+A)+(R-A)$.

A column can be treated in this way. Let the column be split into two halves with sums $A$ and $B$. The identity $2R+A+B=(R+A)+(R+B)$ turns a doubling and two additions into three chords, 20 multiplications at a common scale ([formula](../formulas/catalogue/common/column-2-20.formula), [Lean](../proofs/NistP/Formulas/Common/Column220.lean)). The column's tree uses the accumulator $R$ twice, and the comb is made up entirely of sums.

<img src="../figures/03-column.png" width="540" alt="Top: a curve with a point R. One chord runs from R through A, another through B; their third points are −(R + A) and −(R + B). The chord through these two meets the curve in 2R + A + B, so the doubling is done as two sums. The tangent at R is dashed and is not used. Bottom: multiplications, one per cell, for a column of four table entries. A doubling and four sequential additions take 10, 9, 9, 9 and 9, a total of 46. Three levels of additions with common denominators take 12, 13 and 9, and 5 for the next denominator, a total of 39.">

*Figure 3.4. Three chords giving the point 2R + A + B, and the multiplications, one per cell, for a column of four entries with A = T₀ + T₁ and B = T₂ + T₃.*

Four entries make five chords in three levels, which lead from one Jacobian $R$ to the next in 41 multiplications ([`column-4-32m9s`](../formulas/catalogue/common/column-4-32m9s.formula)). Part of that work rescales $R$ for the first level of the column, a step that can be skipped. As the cofactor of a sum fixes its scale, the final sum of one column can be computed at the scale the next column expects. A column prepared like this finishes in 39 multiplications, 31M + 8S ([`column-4-prepared-31m8s`](../formulas/catalogue/common/column-4-prepared-31m8s.formula), [Lean](../proofs/NistP/Formulas/Common/Column4Prepared31m8s.lean)).

If a genuine doubling is kept and $a={-3}$, the column totals [40](../formulas/catalogue/common/column-4-level-doubling-40.formula) when the doubling is merged into the level adding the two pairs, [41](../formulas/catalogue/common/column-4-doubling-tree-41.formula) when it precedes the tree, and [46](../formulas/catalogue/addition/chain-column-4-36m10s.formula) when the additions run one after another, made up of an XYZZ doubling, four additions at nine each and one multiplication for $Y$.

The time saved scales with the number of these steps. With four tables, and with 14 columns on P-384 and 19 columns on P-521, key generation in scalar code runs [1 to 5% slower](../bench/ablations/programs/README.md#results) when a doubling precedes each tree, and 2 to 4% slower when the doubling is done inside the level.

Three routines for $[k]G$ in general registers have four tables and join all their columns by two sums. The routine for P-384 on [x86-64](../code/small/gen/base384x.go) has fourteen columns, and its top column has a single entry. The routines on AArch64 have twelve columns on [P-384](../code/small/gen/a64comb384.go) and sixteen columns on [P-521](../code/small/gen/a64comb521.go). The portable C and Rust code does the same with four or six columns over many tables, where the tree of each column stops at four points (`two_sums` in [layouts.c](../code/small/c/layouts.c)). The [other layouts](../code/small/C.md#other-methods-and-layouts) SUMS and FOURS use two sums on every backend. The [comb in four lanes](../code/small/gen/comb384.go) on P-384 with IFMA performs [one such step](05-fixed-base.md#one-column-per-lane) in each lane.

The exceptional cases differ. The usual step meets equal $x$-coordinates when $2R={\pm A}$. The step with two sums fails if $R={\pm A}$, $R={\pm B}$ or $A=B$, and it returns a zero scale if $2R+A+B=O$; the sums inside $A$ and $B$ fail the way they do in any tree. The conditions on $R$ are easier to reach, and the argument has to be made [for each layout separately](06-exceptions.md#steps-that-add-the-accumulator-twice).

In the 39-multiplication program for the column, $R$ is held as $(X,{-N})$ at scale $F=d_0d_1z$. In this program $d_0=x_1-x_0$ and $d_1=x_3-x_2$ are taken from the entries of the present column, $z$ is the scale that the previous column's last sum would have with cofactor 1, and $l_0=d_1z$ and $l_1=d_0z$. A prime marks a name that refers to the next column. The result, $2R+T_0+T_1+T_2+T_3$, is in the same representation, with level 3 given by the formula [`lift-pair-6m2s1d`](../formulas/catalogue/common/lift-pair-6m2s1d.formula).

<!-- prog: column -->
```
level 1    W = F²           C = W·F
           XA, NA = sum(x₀ + x₁, y₁ − y₀, y₀ + y₁, l₀, W, C)
           XB, NB = sum(x₂ + x₃, y₃ − y₂, y₂ + y₃, l₁, W, C)
level 2    h₀ = XA − X      h₁ = XB − X      Q = h₀·h₁     W = 4Q²    C = W·Q
           XU, NU = sum(X + XA, NA − N, N + NA, h₁, W, C)
           XV, NV = sum(X + XB, NB − N, N + NB, h₀, W, C)
level 3    h = XV − XU      g = d₀'·d₁'      k = h·g       W = 4k²    C = W·k
           X', N' = sum(XU + XV, NV − NU, NU + NV, g, W, C)
           z' = 4F·Q·h      l₀' = d₁'·z'     l₁' = d₀'·z'   F' = d₀'·l₀'
```

<details><summary>Related steps</summary>

Another option is to pass the last pair unsummed to the next column and add it there, as in the [column of eight entries](../formulas/catalogue/common/column-8-pair-39m13s9d.formula). That column needs 70 multiplications, and one of [twelve entries](../formulas/catalogue/common/column-12-pair-101.formula) needs 101, so a further group of four adds 31. A long column can also be summed as a running pair. Each [step](../formulas/catalogue/shipped/two-columns-step.formula) adds the two points of the pair and, over the same denominator, two new entries, which gives the next pair. The formula does this for two columns together (test kernel).

The two chords of level 2 pass through $R$: one rescaling of $R$ suffices, and both results are computed from it as an endpoint ([`twin-sums-11m3s`](../formulas/catalogue/common/twin-sums-11m3s.formula)). The multiplication count does not change, and the field additions become fewer. The routine for $[k]G$ on P-384 on AArch64 does this.

In steps on dependent points, Ciet, Joye, Lauter and Montgomery ([2003/257](https://eprint.iacr.org/2003/257)) exchange inversions for multiplications. The second slope has a denominator that is available before the first division: $x-x(2P)=\psi_3/(2y)^2$, where $\psi_3$ is the third division polynomial. Hence $2P$ and $3P$ [share an inverse](../formulas/catalogue/addition/affine-2p-3p-7m5s.formula), as do [$A+B$ and $A+2B$](../formulas/catalogue/addition/affine-sum-and-next-9m4s.formula).

</details>

### Addition through a parabola

A parabola through three points of the curve cuts it once more, at the negative of their sum. At a common scale it delivers $2R+T$ in thirteen multiplications and $A+B+C$ in twelve (fourteen and fifteen with two chords), and among finite points only equal inputs make it fail. The main calls use it for the double-and-add. For three points, it runs in an experiment.

Adding three points by chords means two chords and an intermediate result that is of no further use. The graceful method due to Costello and Lauter ([2011/306](https://eprint.iacr.org/2011/306)) does away with that result by interpolating one function through every input. A line intersects the curve in three points whose sum is $O$, a parabola $y=q(x)$ in four. The function $y-q(x)$, with $q$ of degree two, has a pole of order four at $O$, and hence its four zeros add up to $O$ ([Lean](../proofs/NistP/Formulas/Zeros.lean)). Like the chord, this involves no coefficient of the curve. If the parabola is $x^2+sx+t=ry$, its four zeros obey $`\sum x_i=r^2-2s`$ and $`\sum y_i=r^3-3rs`$, relations through which the three known points fix the fourth.

<img src="../figures/03-parabola.png" width="540" alt="Two copies of a curve illustrating three-point addition through a parabola. Left: a parabola through A, B and C meets the curve once more, in minus the sum, so the four intersections sum to O; dashed, the two chords and the reflection that it replaces. Right: A and B have merged into R, the parabola is tangent there, passes through T and meets the curve in −(2R + T), a double-and-add through a parabola. Below: 12 multiplications for the parabola and 15 for the two chords for three points, 13 and 14 for 2R + T. The parabola fails at A = B, A = C or B = C, and at T = R; the chords fail at A = ±C or A + C = B, and at T = ±R.">

*Figure 3.5. One parabola (green) and the two chords it replaces (dashed), for A + B + C, which the chords add as (A + C) + B, and for 2R + T, with inputs at a common scale.*

If two of the points merge into $R$, the parabola becomes tangent at $R$, passes through $T$ and has $-(2R+T)$ for its fourth zero. This parabola appears in the pairing work of Eisenträger, Lauter and Montgomery, while Costello and Lauter propose it for $2R+T$ itself. For inputs at a common scale the double-and-add is done in thirteen multiplications, one below the [fourteen](../formulas/catalogue/addition/dadd-chords-coz-10m4s.formula) spent on $(R+T)+R$. It also has one exception fewer. Among finite points the only failing input is $T=R$, and $T={-R}$ is not exceptional ([Lean](../proofs/NistP/Formulas/MultiAdd.lean)). The output is right even when it equals $O$.

The formula comes from two chords, which enlarge the scale by $4hE$, by cancelling their common factor $h=x_T-x_R$, and the exception $T={-R}$ goes with that factor. The denominator $E$ of the step is, up to a constant, the $d$ of Ciet, Joye, Lauter and Montgomery ([2003/257](https://eprint.iacr.org/2003/257)). For $R=(X,N)$ and $T=(X_1,N_1)$ at scale $F$, the program computes $2R+T$ at scale $FE$ in 10M + 3S ([`dadd-parabola-coz-10m3s`](../formulas/catalogue/addition/dadd-parabola-coz-10m3s.formula), [Lean](../proofs/NistP/Formulas/Addition/DaddParabolaCoz10m3s.lean)). The counts 13 and 14 include the square and cube of the new factor. When these are needed, the parabola is one multiplication ahead.

<!-- prog: parabola2 -->
```
h = X₁ − X       r = N₁ − N       I = h²           E = r² − 4I·(X₁ + 2X)
u = h·N          t = 4u·I         k = r·E + t      E₂ = E²      E₃ = E₂·E
v = 2N·(k + t) + E₂      X' = [X₁·E₂ + 4u·k]      N' = [2k·v − N₁·E₃]
```

For affine $T$ and an $R$ stored with $Z,Z^2,Z^3$, a step takes [17 multiplications](../formulas/catalogue/addition/dadd-parabola-step-13m4s.formula), where Longa and Miri's step with two chords takes 18. The count is unchanged without $Z$, and the step can be laid out as [five rounds of up to four](../formulas/catalogue/lanes/step-5r4.formula). The [C, Rust and Go implementations](#implementation) all use the step without $Z$.

Because the step does not produce the tangent numerator, it fits isolated doublings, for instance those that [combine the columns and lanes](05-fixed-base.md#final-combination) of a comb. In that setting it competes with doubling as two sums, and either can be faster. In the measurements below, which compare the two, the parabola is faster when a run of its steps is a single instruction of the interpreter.

| comb | backend and form of the parabola | time of key generation |
|---|---|---|
| [four tables](../bench/ablations/programs/README.md#results), trees followed by the parabola in 42 multiplications per column | scalar code, both forms as bytecode | parabola 2 to 5% slower |
| the same | mulx, a run of steps as one instruction | parabola 4 to 8% faster |
| [four or six columns](../bench/ablations/layouts/README.md) over many tables | both forms as bytecode | within 5% of each other |
| the same | four lanes of ifma, a run of steps as one instruction | two sums 22 to 31% slower |

When the bytecode programs of the C and Rust implementations read stored tables under secrets, they join the columns by two sums in portable code and through the parabola in the backends in assembly. They use the parabola throughout in verification and for a point seen once, whose tables are built within the call. The routines for $[k]G$ in general registers keep two sums, and those on P-521 with IFMA take the parabola ([four lanes](../code/small/gen/comb521.go), within each lane; [eight](../code/small/gen/wide521.go)).

For three separate points at a common scale the sum is computed with [12 multiplications](../formulas/catalogue/addition/three-points-10m2s.formula) and ten reductions, as opposed to 15 and thirteen with two chords. The step goes wrong only if two of its inputs are equal, and a sum of $O$ is returned correctly ([Lean](../proofs/NistP/Formulas/Addition/ThreePoints10m2s.lean)). The program outputs $A+B+C$ at scale $Fz$ from inputs at scale $F$ carrying true $y$-coordinates, which enter only through their differences. The product $w$ is common to both output coordinates. The 12 and the 15 both include $z$.

<!-- prog: parabola3 -->
```
h₁ = XB − XA     h₂ = XC − XA     h₃ = XC − XB     c₁ = YB − YA     c₂ = YC − YB
p = c₁·h₃        q = c₂·h₁        d = h₃·h₂        z = q − p        v = h₁·d
z₂ = z²          v₂ = v²          w = c₁·z         t = (c₁ + c₂)·(2p + q)
X = v₂ + [(XA + XB − XC)·z₂ − 2d·w]       N = −[z₂·(w + t) + v·(3X − v₂)]
```

The gain in a comb is small. Five tables with a three-point addition per column need 5 to 6% fewer multiplications and take [2 to 3% less time](../bench/ablations/programs/README.md#results) than four tables whose entries are added in pairs, but occupy a quarter more memory. Eight smaller tables whose entries are added in pairs, which occupy the same memory as the four tables, take 2 to 8% less time than the five tables. The calls add in pairs.

<details><summary>Three-point additions in trees and columns, and four points</summary>

A three-point addition can be computed at the scale of a level, in twelve multiplications besides its cofactor and the level's shared $Q$, $W$ and $C$ ([formula](../formulas/catalogue/addition/three-points-onto-6m1s4d.formula), [Lean](../proofs/NistP/Formulas/Addition/ThreePointsOnto6m1s4d.lean)). When $a={-3}$, a column of six entries can be computed in 54 multiplications as one sum $A+2R+B$ of two three-point additions and a true doubling. Computed this way, the cases $R={\pm A}$ do not arise ([formula](../formulas/catalogue/common/column-6-three-sums-54.formula), [Lean](../proofs/NistP/Formulas/Common/Column6ThreeSums54.lean)). The experiment with five tables uses the first formula, and no call uses either of them.

The function $y(x+c)-q(x)$ has five zeros. It adds four points or computes $2R+A+B$, and as before its failures are confined to equal inputs ([Lean](../proofs/NistP/Formulas/MultiAdd.lean)). For four points it takes [27 multiplications](../formulas/catalogue/addition/four-points-8m1s9d.formula), and a tree takes 20.

</details>

### Windows in rounds of four

Vector code running the [chain](04-variable-base.md#additions-on-and-off-the-chain) of $[k]P$, whose doublings and additions each wait on the step before, has only one point to process, and its four lanes work through one formula four multiplications at a time. A round of this kind lasts as long with idle lanes as with all four busy, which makes the number of rounds of a formula equal to its cost. Filling the empty slots with extra multiplications brings a four-bit window down from fifteen rounds to twelve. Time does not shrink in the same proportion. ROUNDS, one of the [other methods](../code/small/C.md#other-methods-and-layouts), uses a window of thirteen rounds.

Four doublings and an addition make up the window $16R+T$. With the shortest formulas above, $4\cdot7+11=39$ multiplications, it is scheduled in [15 rounds](../formulas/catalogue/lanes/win16-add-15r4.formula), and one lane slot in three stays empty. In this window each round removed adds two or three multiplications. The results are programs in [14](../formulas/catalogue/lanes/win16-add-14r4.formula), [13](../formulas/catalogue/lanes/win16-add-13r4.formula) and [12](../formulas/catalogue/lanes/win16-add-12r4.formula) rounds, the last of which uses practically every slot. None of the four programs runs in a call. Each of them updates $L$ for the following window and holds for every $a$ outside the exceptional cases listed in its file ([Lean](../proofs/NistP/Formulas/Lanes/Win16Add12r4.lean) for twelve rounds, with the files for the other three in the same folder).

<img src="../figures/03-rounds.png" width="540" alt="Five grids, four cells wide, with one row per round and one cell per multiplication. Four doublings and an addition, 16R + T, in four lanes on a Weierstrass curve take 15 rounds with 39 multiplications, 14 with 41, 13 with 44 and 12 with 47, where one cell is an idle lane. On an Edwards curve they take 10 full rounds with 40 multiplications.">

*Figure 3.6. Schedules in four lanes for 16R + T. In the twelve-round schedule the cells marked as addition include the last doubling. The Edwards schedule is the one given by Hisil, Wong, Carter and Dawson ([2008/522](https://eprint.iacr.org/2008/522)) for a = −1, with two rounds per doubling and two per addition of an entry with its own Z.*

From one program in the figure to the next shorter one, another of three rewritings is applied:

- the entry is rescaled early, while the last doublings are under way, by $xZ'^2=(xZ^2)N^2$ for $Z'=NZ$;
- products of sums are expanded, as in the [five-round double doubling](02-doubling.md#doubling-in-vector-lanes);
- the last doubling is combined with the addition, as $16R+T=(8R+T)+8R$ or through a parabola, and the combined step has a shorter critical path than a doubling followed by an addition.

Saving a round does not save a full round of time. Field additions, cross-lane movements, loads and stores take place between the rounds. In the five rounds of the [step $2R+T$](#implementation) in ifma at 256 bits, additions and shuffles are 18% of the vector operations for P-384 and 20% for P-521, with carries counted among the multiplications ([instruction counts](../bench/results/tuning/kernels.csv)). The four programs in the figure perform roughly the same number of linear operations, [59 to 65](arguments/alternatives-points/out/catalogue.txt). Yet the shorter programs occupy more slots, and every slot brings operands that must be moved. [As bytecode](../bench/ablations/catalogue/README.md#formulas), where every sum and every move is an instruction, the window of twelve rounds takes 6 to 9% longer than the window of fifteen rounds in ifma on Ice Lake and Zen 4.

Longa ([2008/100](https://eprint.iacr.org/2008/100), chapter 6) found a second use for empty slots. A round is priced by its most expensive multiplication: one made up entirely of squarings is cheaper by the ratio $S/M$. Through the identity $2uv=(u+v)^2-u^2-v^2$, multiplications are exchanged for squarings that occupy empty slots, until some rounds consist of squarings only. Longa's four-processor formulas spend sixteen rounds on a window when $a={-3}$, and thirteen of those consist of squarings.

Windows related to those in the figure use thirteen rounds with 51 multiplications. The method ROUNDS runs one of them, and in that window [six of the thirteen](../formulas/catalogue/lanes/win16-add-13r4-sq6.formula) are rounds of squarings. The table expresses the cost of three windows in rounds of multiplications, for two values of the cost of a round of squarings. The second value is close to the routines with IFMA on P-521, where a squaring takes 198 [vector operations](../bench/results/tuning/kernels.csv) and a multiplication takes 278.

| window | rounds | of squarings only | price at 0.6 | price at 0.7 |
|---|--:|--:|--:|--:|
| window of ROUNDS | 13 | 6 | 10.6 ($7+6\cdot0.6$) | 11.2 |
| Longa's schedule | 16 | 13 | 10.8 | 12.1 |
| twelve-round program | 12 | 2 | 11.2 | 11.4 |

The squarings require more sums: the window of ROUNDS has 100 linear operations, and the programs in the figure have 59 to 65. As bytecode, where each of these operations costs at least one instruction, it takes 31 to 35% longer than the twelve-round window ([ifma](../bench/ablations/results/zen-4/catalogue.csv), on the same two cores). ROUNDS is also [slower](../code/small/C.md#other-methods-and-layouts) than the method SPLIT, which cuts the scalar into four parts in the same way but has separate doublings and an addition that [hands over the chord](#mixed-addition-with-the-tangent-update). For an entry that [has its own denominator](../formulas/catalogue/lanes/win16-full-13r4.formula), thirteen rounds are enough too, and we know of no schedule of twelve rounds for that case.

Adding twice, one form of the third rewriting, changes the set of exceptional cases. Written as $(2R+B)+2R$, the sum $4R+B$ goes wrong for $2R={\pm B}$ yet comes out right for $4R=B$, the case on which two doublings and an addition fail ([formula](../formulas/catalogue/lanes/win4-full-8r4-twice.formula), [Lean](../proofs/NistP/Formulas/Lanes/Win4Full8r4Twice.lean)). Inside a comb built at run time, the eight rounds of this step have room for the denominator of the entry and also for its square and cube. The [form with one chord](../formulas/catalogue/lanes/win4-full-8r4.formula), on the other hand, fills all 32 slots without those three values, and a ninth round would have to be added for them. Odd digits make $2R={\pm B}$ impossible as integers. P-384 satisfies the [size conditions of chapter 6](06-exceptions.md#ending-with-a-combined-double-and-add) when the scalar is split into eight parts, one for each base of the comb, and under these conditions no scalar below $n$ is exceptional ([Lean](../proofs/NistP/Scalar/SplitPlans.lean)). The [two routines in floating point](../code/small/gen/open384.go) for verification on P-384 run this step, on entries that [come with the square and cube](../formulas/catalogue/lanes/win4-full-8r4-twice-ready.formula). If the entries are at a common scale and $a={-3}$, $4R+T$ fills [seven rounds](../formulas/catalogue/lanes/quad-add-7r4.formula), and these seven rounds join the lanes of the [comb on P-384 with IFMA](../code/small/gen/comb384.go).

The shortest schedules come from a [constraint solver](12-search-measure.md#searching-for-forms-by-operation-count), but nothing about the counts reached requires trusting it. For every schedule of the formula catalogue that involves no inversion, the file named after the formula proves its result, and [Lean](../proofs/NistP/Formulas/Schedules.lean) checks depth, width and number of multiplications, with divisions by 2 and 3 counted as linear operations. The theorem `fits_sound` proves the check sound, and `fits_loop_sound` does so for loops with overlapping iterations, counting rounds per iteration ([Lean](../proofs/NistP/Formulas/RoundsSound.lean)). Which rounds hold only squarings is tested by the [formula catalogue's checker](../formulas/tools/check.py), not proved.

<details><summary>Other windows, and combining lanes</summary>

$8R+T$ can be scheduled in [9 rounds](../formulas/catalogue/lanes/win8-add-9r4.formula) if $a={-3}$ and the entry is affine. [Two doublings in five rounds](../formulas/catalogue/doubling/dbl2-alternating-11m6s.formula) lengthen a window by two bits, giving 14 rounds for $32R+T$ and 19 for $128R+T$ under the same conditions. For $R$ in tangent coordinates and an affine $T$, $2^kR+T$ fits in $\lceil5k/2\rceil+2$ rounds for any $a$ and every $k\ge3$, outside the exceptional cases, and one round fewer is enough when $k$ is odd and $a={-3}$ ([Lean](../proofs/NistP/Formulas/Windows.lean)).

Schedules with overlapping iterations, modelled on Mishra's pipelining ([2004/191](https://eprint.iacr.org/2004/191)), attain the same [14](../formulas/catalogue/lanes/win32-add-14r4.formula) and [19](../formulas/catalogue/lanes/win128-add-19r4.formula) for $a={-3}$. Carrying as state the $y$-coordinates of $P$ and $2P$, the difference of their $x$-coordinates and the square of that difference, a tripling on any curve packs 14 multiplications into [four rounds](../formulas/catalogue/lanes/tpl-frame-4r4.formula). The rest are gathered in the [family of schedules](../formulas/catalogue/lanes/README.md), which also marks the schedules that the code runs, and [its notes](../formulas/catalogue/lanes/NOTES.md) give the smallest number of rounds achieved for each window; none of these numbers is a lower bound.

A double-and-add through a parabola with a denominator on both operands can combine the lanes of a comb. Each step takes [six rounds](../formulas/catalogue/lanes/join-squares-6r4.formula), and two of these rounds consist of squarings. If the entry is affine, the step takes [five rounds](../formulas/catalogue/lanes/step-5r4-sq2.formula), again with two rounds of squarings. No call uses either form. Between its windows, the method NINE finishes a doubling, adds a point and begins the next doubling with eighteen multiplications in [nine pairs](../formulas/catalogue/lanes/seam-scaled-9r2.formula), because in two lanes an odd number of multiplications leaves a slot empty and nineteen multiplications would need ten pairs.

</details>

## Alternatives

Several of these ideas are treated in more detail in [Appendix C](C-dead-ends.md#3-addition).

| idea | why it is not used | when it would help |
|---|---|---|
| affine sums with a [batched inversion](#levels-with-an-inversion), for one scalar | the inversion costs as much as about forty pairs save | the inversion is shared, or multiplications cost more |
| leaving $y$ unformed inside trees, as sequential addition does | the next level needs both the difference and the sum of the two $y$-coordinates, which costs the saved multiplication again ([argument](arguments/alternatives-points/README.md#unformed-y-coordinates-in-a-tree)) | a sequential addition follows, or only $x$ is wanted: one multiplication less |
| one curve of higher degree [through four points](#addition-through-a-parabola) | a third more multiplications than pairs: 27 for four points and [26](../formulas/catalogue/addition/dadd-two-points-7m1s9d.formula) for $2R+A+B$ with the tangent's numerator at $R$ given, where pairs take 20 | nothing else excludes the exceptions |
| [doubling as two sums](#doubling-as-two-sums), with one scalar spread over eight lanes | 67 vector multiplications instead of 55, with a final combination of 84 or 75 multiplications instead of 126. The sums and the combination take 1 to 3% longer with 84 and from about the same time to 1.5% less with 75 ([estimate](arguments/comb-counts/out/counts.txt) using the costs of test kernels, for P-384 with IFMA-512) | eight-way batches |
| $(R+T)+R$ as the last step of a window | [19 multiplications](../formulas/catalogue/addition/dadd-chords-tangent-12m7s.formula) if it updates $L$; a doubling in seven and an addition in eleven take [18](../formulas/catalogue/addition/dbl-madd-tangent-11m7s.formula) | four lanes, where a round is saved |
| storing $3x^2+a$ with each table entry, for [sequential additions with six reductions](../formulas/catalogue/addition/chain-vieta-2m1s3d.formula) | after reading the third value, the gain is below a tenth of a step, and it is lost at equal table size ([estimates](arguments/comb-counts/out/counts.txt)) | very small or public tables |
| windows in [twelve rounds](#windows-in-rounds-of-four) | counting a round of squarings as 0.6, they cost 11.2, whereas the window of ROUNDS costs 10.6 ([counts](arguments/alternatives-points/out/catalogue.txt)). As bytecode in ifma they are faster than that window but slower than fifteen rounds | a round of squarings above 0.75 |
| windows with seven rounds of squarings | counted the same way, they cost 10.2, but they need $a={-3}$ itself or, on the curve of a common scale, halvings | cheap squarings |
| one kernel for two multiplications by a level's shared power, $W$ or $C$ | saves at most 2.3% of the vector operations of a tree ([counts](arguments/comb-counts/out/counts.txt)) but needs one more kernel | multiplications that split their operands (Karatsuba, Toeplitz) |

Without the kernel of the last row, [Go's AVX2 code](../go/_asm/avx2_521.go) for P-521 splits a common factor a single time and reuses it across a sequence of multiplications, and [avx2](../code/small/gen/avx2521.go) in the shared assembly loads and stores it once. A tree can split $W$ and $C$ in this way, once per level.

## Implementation

The shared method of the C, Rust and Go implementations has two formulas for point addition. The first is the [symmetric form](#the-symmetric-form) for inputs that hold $2y$. `level` in [formulas.c](../code/small/c/formulas.c) computes any number of such sums, each with its cofactor, and reduces each product separately. In the backends ifma and ifma128, one instruction finishes a level whose number of sums is a multiple of four. A level can also return each difference with its sum. The two have the cofactor and $W\cdot s$ in common and together cost [twelve multiplications](arguments/small-comb/out/counts.txt) in a wide level. [comb.c](../code/small/c/comb.c) and Go's [comb.go](../go/comb.go) use levels in three places:

- to construct the tables, with each level mapping points $U$ and $V$ on different teeth to $U\pm V$;
- to add up the entries of each column as a tree, whose final level uses [lifting](#cost-of-a-tree) to put all columns at a common scale, unless [two sums](#doubling-as-two-sums) join the columns;
- in a verification without [per-key tables](08-verification.md#per-key-tables) (comb tables for a verification key, computed once and kept), to add the columns of $G$ to the lowest columns of the key.

The second formula joins columns at a common scale, computing each column step $R\leftarrow2R+T$ with the [double-and-add through a parabola](#addition-through-a-parabola) in 17 multiplications. These implementations keep the square and cube of the scale through these steps instead of the scale itself. The C and Rust implementations prepare $x$ one column in advance and complete $2y$ one step behind. In ifma and avx2 this packs the step into [five rounds](../code/small/gen/rounds.go) of three, three, three, four and four multiplications ([`step-5r4`](../formulas/catalogue/lanes/step-5r4.formula), [Lean](../proofs/NistP/Formulas/Lanes/Step5r4.lean)). Long runs of steps on P-521 on Zen 5 are computed in [nine pairs of multiplications](../code/small/gen/chain521.go). In the Go implementation the ifma and avx2 backends follow the same scheme, while the other backends perform the 17 multiplications with no look-ahead or delay, except on NEON and SVE2, where they perform [18 in six rounds of three](../formulas/catalogue/lanes/step-6r3.formula). [Appendix B](../formulas/README.md#formulas-in-the-c-rust-and-go-implementations) pairs the functions with the formulas.

Suppose that the entries and the start, the point $2P$ where the accumulator of a comb for $P$ begins, are finite points at one nonzero scale (in verification without per-key tables, the entries of $G$ at scale 1). Under this assumption the final scale is zero if and only if equal $x$-coordinates went into a sum, in a tree or in the level that adds the columns of $G$ to those of the key, or if a step encountered $R=T$ or $2R={-T}$; in every other case the result is correct. The statement is proved for a model of these functions over a field, as `rowsSum_spec` and, for verification without per-key tables, as `bothSum_spec` ([Lean](../proofs/NistP/SmallBase/Math/Tree.lean)). `topSum_spec` states the same for steps that begin at the top column, and `twoUp_spec` shows that columns joined by two sums are correct if no chord fails ([Lean](../proofs/NistP/SmallBase/Math/Layouts.lean)). [Chapter 6](06-exceptions.md#c-rust-and-go-implementations) states where each layout starts. Agreement between the code and the model is proved only for [listed builds, under listed conditions](../SOUNDNESS.md#claims), within our models of the processor and of the source text, and parts of the interfaces between layers are [trusted](../SOUNDNESS.md#trusted-base).

The C and Rust implementations add the forms below. The cores on which each routine runs are given in [MACHINE.md](../code/small/MACHINE.md#routines), and [C.md](../code/small/C.md#other-methods-and-layouts) lists the other methods and layouts with their formulas. The routines in floating point see public numbers only.

| | main calls | routines | other methods and layouts, further calls, experiments |
|---|---|---|---|
| trees, wide levels | tables and columns of all combs | all of them for $[k]G$; for $[k]P$, the tables of all of them; the columns of [the run-time comb](../code/small/gen/columns384.go) and [paired windows](04-variable-base.md#paired-windows) | all methods and layouts |
| sequential additions | | | [experiment](../bench/ablations/programs/README.md) |
| levels with an inversion | | | `fastp_check_claims` |
| doubling as two sums | portable C and Rust | $[k]G$ in general registers; $[k]G$ on P-384 [with IFMA](../code/small/gen/comb384.go) and [in floating point](../code/small/gen/open384.go), once per lane | layouts SUMS, FOURS |
| double-and-add through a parabola | column steps | $[k]G$ with IFMA: within lanes ([P-521](../code/small/gen/comb521.go)), joining lanes ([P-384](../code/small/gen/comb384.go), as $4R+T$; [P-521 on Zen 5](../code/small/gen/wide521.go)) | layouts START, TOP and EIGHT (also the name of a method); last column of every method other than SPLIT |
| addition that updates $L$ | | In 13 multiplications: $[k]P$ in general registers, except for P-521 on AArch64, and [with AVX2](../code/small/gen/slope521.go) ([8M + 5S](../formulas/catalogue/addition/madd-tangent-half-z-8m5s.formula)). In 11 multiplications: chains on P-521 with IFMA and on AArch64. [Handing over the chord](#mixed-addition-with-the-tangent-update): P-384 with IFMA. In six pairs of multiplications: [SVE2](../code/small/gen/svetimes.go) | all ten methods |
| windows in rounds | | with IFMA, $4R+T$ in seven rounds; in floating point, $4R+B$ in eight | ROUNDS (four lanes), NINE (nine pairs) |

The formulas are in the formula catalogue, under [additions](../formulas/catalogue/addition/), [levels, trees, columns and tables](../formulas/catalogue/common/) and [schedules in rounds](../formulas/catalogue/lanes/), each with its exceptional cases and its theorem ([list of theorems](../proofs/THEOREMS.md)). The words in a family's file names are explained on that family's page. The general theorems treat [points at a scale](../proofs/NistP/Formulas/Over.lean) and [levels and trees](../proofs/NistP/Formulas/Levels/).
