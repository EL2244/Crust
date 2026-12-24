# 10. Field arithmetic in vector code

This chapter covers field multiplication for P-384 and P-521 in vector registers, on x86-64 and on 64-bit Arm. With each lane holding an independent element, the 512-bit IFMA code in the shared assembly of our [C and Rust implementations](../code/small/README.md) multiplies at 13.0 cycles per element for P-384 and 18.4 for P-521 on Ice Lake. At 256 bits, the width that they choose on that core, the IFMA code takes 21.6 cycles for P-384 and 27.8 for P-521, and their code for the scalar multiplier takes 75 cycles for P-384 and 84 for P-521. At 512 bits the multiplications are [at most 4% slower than their port bound](#measured-cost-per-multiplication), the time that their busiest execution port needs.

Vector units on x86 have no 64 × 64 → 128-bit multiplier. Instead they provide three narrower ones: IFMA, a 52-bit integer multiply-add; a multiplier for 32-bit integers; and FMA, the double-precision floating-point fused multiply-add. Each field element is split into many short limbs. Between about a fifth and four fifths of all operations are the additions, shifts, masks and data movement around the limb products. Most of the chapter deals with reducing that work.

Most of the gain rests on two observations. Some additions require no instruction, since an accumulator can be initialized with any value and an element can be represented in limbs in more than one way. Unless those additions are absorbed in this way or run on an execution port that the multiplications leave idle, a method like Karatsuba's, which trades multiplications for additions, is not profitable. The table lists the methods of the chapter.

In it, a biased limb has been made larger without changing the element modulo $p$. The fold swaps the high part of a value for a shorter multiple of it, congruent modulo $p$. Offset limbs are floating-point limbs biased so that the leading bit of every product is fixed, and a limb window is four limbs in a row taken from two registers. A [round](01-problem.md#cost-of-a-formula) groups independent multiplications that run in parallel. The last column names [the kind of code](01-problem.md#implementations) that carries out the method.

| method | curve | effect | condition or limit | runs in |
|---|---|---|---|---|
| [initial values, biased limbs](#accumulator-initialization-and-biased-limbs) | both | additions and biases without an operation | constants whose weighted sum is a multiple of $p$ | main calls |
| [eight 48-bit limbs](#p-384-in-eight-48-bit-limbs); fold and carry in one step | P-384 | Montgomery multiplication on 52-bit limbs takes 1.14 to 1.31 times as long | the gain is due to the limbs | main calls |
| [Karatsuba in Toeplitz form](#karatsuba-multiplication) | P-521 | 75 limb products instead of 121; schoolbook takes 1.18 to 1.38 times as long at 128 and 256 bits | the gain at 512 bits on the Intel cores is small | main calls |
| [Karatsuba merged with the fold](#karatsuba-merged-with-the-p-384-fold) | P-384 | schoolbook takes 1.02 to 1.19 times as long | a sum of two limbs needs to fit in 52 bits | main calls |
| [ten 52-bit limbs](#p-521-in-ten-52-bit-limbs) | P-521 | 200 multiply-adds instead of 242 | a full carry chain for every factor | test kernel |
| [32-bit integers](#multiplication-with-32-bit-integers) | both | 162 limb products instead of 324 on P-521 (18 limbs) | for cores without IFMA | main calls (18 limbs in C and Rust) |
| [floating point](#double-precision-floating-point); offset limbs | both | an exact product of 48-bit limbs in four or five operations | restricted to public data | routines for verification (five operations, P-384); test kernel |
| [one element across lanes](#one-element-across-lanes); limb windows | both | latency of 45 cycles instead of 106 (P-521, 256 bits) | 36 cycles per multiplication instead of 27 | routines; main calls in C and Rust, on Zen 5 and in neon |
| [one round across lanes](#one-round-across-lanes) | both | sums across lanes take 48 of the 450 operations of a doubling (P-384, 256 bits) | a formula with full rounds | main calls |
| [NEON and SVE2](#neon-and-sve2) | both | on N1, a P-384 doubling takes 1.81 times as long in general registers as mostly in NEON | the doubling mostly in NEON is level on V1 and V2 and is slower on N3 (test kernels) | main calls, routines |

Two cautions apply to any code that adopts these methods. Each method relies on bounds on the limbs, which the code must respect, and random tests [can miss their failures](#p-521-in-ten-52-bit-limbs). On x86-64, vector integer multiplications on secret data need [the MXCSR guard](13-constant-time.md#mxcsr-dependent-timing); without it, their timing on Ice Lake depends on the operands.

Several methods are not specific to these two primes. For any modulus, constants placed in initial values need no subtraction, provided their weighted sum is a multiple of that modulus. Two further results concern limb products and columns, and their Lean proofs refer to no particular prime: the [exact splits of a limb product in floating point](#double-precision-floating-point), offset limbs included, and the [columns summed twice](#columns-summed-twice-in-sve2) on 64-bit lanes. [Limb windows](#p-521-with-limb-windows) depend on the [ring order](09-field-scalar.md#mixed-radix-representations-of-p-521) of limbs, under which the $\ell$ limbs of P-521 are numbered by their exponent of $t$ in $ℤ[t]/(t^\ell-2)$. That order exists modulo any $`2^N-1`$ when the number of limbs is coprime to $N$. Prior work is listed in [Appendix G](G-prior-work.md#10-field-arithmetic-in-vector-code).

Throughout, an operation is a vector micro-operation. Loads, stores, register copies and zeroing instructions are not counted. Cycles are core cycles of single pieces of code run back to back. They do not reflect the [reduced clock](11-machine.md#frequency-levels) at which Intel cores run wide vector code. Unless some other core is named, cycles and port numbers refer to Ice Lake. Operation counts come from [test kernels](../bench/results/tuning/designs.csv); for a named [backend](../code/small/MACHINE.md#backends) or [routine](../code/small/MACHINE.md#routines), they come from the [shared assembly](../bench/results/tuning/kernels.csv) of the C and Rust implementations.

The time ratios in the x86-64 rows of the table are taken from [test kernels](../bench/ablations/vector/README.md). These are loops without calls, scheduled with equal effort by a [timed search](12-search-measure.md#searching-for-instruction-schedules) and run on Ice Lake, Granite Rapids, Zen 4 and Zen 5. These kernels cannot order two forms whose times differ by less than roughly 5%. The mark Lean is defined in [chapter 1](01-problem.md#notation-and-conventions). Most of the theorems linked here are about integers and a model of rounding. Theorems about the code itself are summarized [at the end](#proofs). The sections up to and including the one on floating point assume independent elements, one per lane.

<img src="../figures/10-limbs.png" width="540" alt="Nine bars drawn to one scale, each showing a field element divided into boxes as wide as one operand of a multiplier. IFMA, 52 bits: P-384 as 8 limbs of 48 bits (128 multiply instructions per schoolbook multiplication), P-521 as 11 limbs of 48 or 47 (242) or as 10 full limbs plus one bit, marked in red (200). Double-precision FMA, 53 bits plus sign: 8 of 48 (128), 11 of 48 or 47 (242), 12 of 44 or 43 (288). 32-bit integers, 31 bits plus sign: P-384 as 14 limbs of 28 (196) or 16 limbs of 24 (256), P-521 as 18 limbs of 29 (324). The limb is blue, and the spare bits that it leaves empty in a box are orange.">

*Figure 10.1. Limb formats for the three multipliers. Each box is one multiplier operand, unused bits are shown in orange, and the 521st bit, which ten full limbs cannot hold, is shown in red.*

The floating-point and 32-bit formats use signed limbs. In these formats, the room for sums of products runs out before the width of the operands does. The exception is the [tower](#multiplication-with-32-bit-integers) of two nested Karatsuba-like splits on 32-bit limbs.

## Measured cost per multiplication

When every lane is filled, the multiplications of the shared assembly exceed their port bound on Ice Lake by at most 4% at 512 bits, and little remains to be gained inside them. In narrower registers, three ports need to be kept busy, and the excess is 7 to 29%.

A backend is the code for one kind of multiplier; ifma works on four elements in 256 bits or on eight in 512 bits, while ifma128 works on two. The table gives cycles per multiplication on independent operands ([measurements](../bench/ablations/results/ice-lake/routines.csv), [program](../bench/ablations/routines/README.md)). The first entry in each cell is for the *handler*, the code that the [bytecode interpreter](../code/small/MACHINE.md) runs for one instruction, from memory to memory on one vector of elements. A second entry is for the multiplication that routines call. The percentage in parentheses is the [excess over the port bound](../bench/ablations/results/ice-lake/routine-bounds.csv) of the operations. Every piece is timed on this core, even a piece that detection does not choose there.

| | mulx | avx2 | ifma128 | ifma, 256 bits | ifma, 512 bits |
|---|---|---|---|---|---|
| P-384 | 75; 75 | 52.5 (9%); 33.8 (16%) | 41.5 (24%) | 21.6 (29%); 19.9 (19%) | 13.0 (4%) |
| P-521 | 84 | 55.2 (11%); 53.2 (7%) | 54.8 (14%) | 27.8 (16%); 27.7 (20%) | 18.4 (2%); 17.6 (1%) |

Two entries need a remark. In mulx, the first entry is the product that the handlers call. On P-521 that product [carries in vector registers](09-field-scalar.md#vector-assisted-multiplication-for-p-521) and finishes between the word products of the next one; timed with no other product around it, it takes 116 cycles. The second entry for avx2 on P-384 multiplies in [floating point](#double-precision-floating-point), on public data. The 512-bit code runs at [a lower clock](11-machine.md#frequency-levels), and all cores share one [order of instructions](12-search-measure.md#schedules-on-other-cores). The formats are listed [below](#c-rust-and-go-implementations).

Most choices in this chapter trace back to the [execution ports](01-problem.md#execution-ports-and-latency); a vector operation occupies its port for one cycle, and the port bound is the time the busiest port needs. Intel's server cores provide two ports for 512-bit code, both capable of multiplication. As a result, any operation fills a slot that could have held a multiplication, and the port bound depends only on the total count. At 128 and 256 bits, a third port is available that executes additions and permutations but not multiplications. It lets up to a third of the operations run in parallel with the multiplications without delaying them.

The scalar multiplier of Intel's cores adds no capacity once the vector ports are full. `mulx` uses ports 1 and 5. Vector code needs both at 128 and 256 bits and port 5 at 512, and every scalar multiplication thus displaces vector work. Cheng et al. ([2025/1283](https://eprint.iacr.org/2025/1283)) likewise find the gain marginal on a core with one 512-bit multiplier.

The reverse division of work, [scalar multiplications with vector carries](09-field-scalar.md#vector-assisted-multiplication-for-p-521), does bring a gain. Scalar work besides multiplication can overlap with vector code, as the steps of the [inversion](07-inversion.md#interleaving-the-update) do. Carry chains can move to general registers in the same way on a core that issues more micro-operations than its vector ports accept, such as Granite Rapids, which issues six per cycle. A [test kernel](../bench/ablations/methods/roots.c) in compiled C that moves half of a chain is not faster: it takes 1.03 to 1.07 times as long there, and on other cores up to 1.24 times as long ([methods.csv](../bench/ablations/results/ice-lake/methods.csv) of each core, rows `carries`).

## Multiplication with IFMA

A schoolbook IFMA multiplication for P-521 on eleven limbs amounts to 296 operations for carried factors and does without a separate step for reduction modulo $p$. In 512-bit code the two ports put its port bound at 148 cycles for eight elements, and a test kernel takes 151 cycles ([vector.csv](../bench/ablations/results/ice-lake/vector.csv), rows `fields`).

Register $i$ holds limb $i$ of all elements when each lane contains one element. The code is structured like scalar code: carries pass from register to register, and nothing moves between lanes.

IFMA comes as two instructions, each of which takes 52 bits from both operands. One adds the low 52 bits of the product to a 64-bit lane, and its partner adds the high 52 bits. These halves are denoted $\mathrm{lo}(a,b)$ and $\mathrm{hi}(a,b)$. Limbs have $w\le52$ bits, and column $k$ sums the terms of weight $2^{wk}$. The low half of $`a_ib_j`$ belongs in column $i+j$, while the high half starts 52 bits further up, $52-w$ bits inside the next column:

```math
c_k=\sum_{i+j=k}\mathrm{lo}(a_i,b_j)\;+\;2^{52-w}\sum_{i+j=k-1}\mathrm{hi}(a_i,b_j).
```

The two sums go into distinct accumulator registers. The multiplication ends with three steps: the *merge* combines the two accumulators of a column, the *fold* reduces the high columns modulo $p$, and carry propagation, as in chapter 9, uses a shift, a mask and an addition to bring each column back to limb size and carry its excess forward.

At $w=52$ no merge is needed, but there are no spare bits. Below that width, the $52-w$ spare bits allow sums, differences and small multiples to enter the next multiplication without a carry. We take as our model the IFMA backend of curve25519-dalek: it sets $w=51$, groups terms by coefficient, shifts each column once and performs one parallel carry. Each of our primes leaves more room than that. Gueron and Krasnov (ARITH 2016) and Drucker and Gueron ([2018/335](https://eprint.iacr.org/2018/335)) study IFMA on large integers.

The fold depends on the prime, and for P-521 its cost is zero. Eleven limbs, each of 47 or 48 bits, span the 521 bits. The number 2 has an eleventh root $t=2^{379}$ modulo $p$, and the weights of all limbs are powers of it ([Lean](../proofs/NistP/Field/Edges.lean)). We index the limbs by that power, giving limb $f$ the weight $t^f$, where $t^{11}=2$. This indexing coincides with the ring order of [chapter 9](09-field-scalar.md#mixed-radix-representations-of-p-521) for the ring $ℤ[t]/(t^{11}-2)$. The product of limbs 6 and 7, to take one case, has weight $t^{13}=2t^2$ and is accumulated directly in column 2 with one of its operands doubled. A multiplication comprises 242 multiply-adds and 54 additional operations that double, merge and propagate carries ([test kernel](../bench/ablations/vector/ifma521.py), [count](../bench/results/tuning/designs.csv)).

### Operand bounds and port assignment

The multiplier can also merge columns, add, shift and negate. Because it ignores everything above the low 52 bits, a value that is used only as a factor need never be masked. When the high sum $H$ remains below $2^w$, the merge becomes one additional multiply-add, $\mathrm{lo}(H,2^{52-w})$, which removes one operation per column. Since $\mathrm{lo}(x,2^{52}-c)$ equals $-cx$ modulo $2^{52}$, one operation performs a scaled subtraction ([Lean](../proofs/NistP/Field/Variants.lean) for both). That result is valid in its low 52 bits alone: it may be multiplied, but never shifted or stored as a limb.

Merging by multiply-add needs smaller factors. On P-521, ring order sends the high half of column $f$, scaled by $`2^{52-w_f}`$, where $`w_f`$ is the width of limb $f$, to the limb after it in bit order, which is limb $f+7$ modulo 11. We express limb sizes in units of $2^w+2^{13}-1$, the bound on a limb of the result after its carry. An eleven-limb multiplication that merges with a shift and an addition has 307 operations and admits up to 7 units in the factor that is doubled and up to 15 units in the other factor ([Lean](../proofs/NistP/Field/Ifma.lean)). The 296-operation form merges with a multiply-add and accepts factors of one unit each ([Lean](../proofs/NistP/Field/Operands.lean)); the product of the two bounds must stay below 8/7 ([computed](arguments/vector-operands/out/eleven.txt)).

The number of columns that can merge by multiply-add depends on the product of the bounds on the operands. On P-384, with [eight 48-bit limbs](#p-384-in-eight-48-bit-limbs), test kernels with [one level of Karatsuba](#karatsuba-merged-with-the-p-384-fold) have 190 operations for factors of one unit, 195 for factors of three units and 197 for factors of seven units, at which no column merges this way. Factors whose limbs fill all 52 bits need the schoolbook form, with its 209 operations ([counts](../bench/results/tuning/designs.csv)). Code can thus keep several multiplications, suited to factors of different sizes, for a few percent of the operations. The handlers of the shared assembly do not do this: with one element per lane they have one multiplication per curve and width, and the generator checks the ranges of the factors at each call of it.

A third way to merge starts the low sum from the shifted high sum. At 512 bits, like merging by multiply-add, it takes 11 operations for eleven columns instead of 22. It accepts the same factors as a shift plus an addition, but its dependent path is longer. Both the schoolbook forms of the eleven-limb [test kernels](../bench/ablations/vector/ifma521.py) and some columns of [ifma on P-384](../code/small/gen/ifma384.go) merge in this way.

The operations that merging with multiply-adds saves are not always visible in the time. In the searched test kernels, such merges are indistinguishable from shifts on Ice Lake and Granite Rapids (0.97 to 1.02 of the time), while on Zen 4 and Zen 5, on which multiply-adds are the limit, they take up to 5% longer ([vector.csv](../bench/ablations/results/ice-lake/vector.csv) of each core, rows `bounds` and `merges`). The saving is visible in [compiled C](../bench/ablations/methods/roots.c), where no search turns a shift and an addition into the start of a sum: chains of P-521 squarings at 512 bits take 0.93 to 0.97 of the time on Intel's cores ([methods.csv](../bench/ablations/results/ice-lake/methods.csv) of each core, rows `roots`).

In 128- and 256-bit vectors, shifts and multiply-adds contend for ports 0 and 1. `vpmultishiftqb` instead shifts on port 5, where it has a latency of three cycles and competes with permutations. It lowers the port bound when that bound is set by the multiplier ports, as in schoolbook multiplication, but with it a [test kernel](../bench/ablations/methods/eleven.c) in compiled C gains only 3% on Granite Rapids, gains nothing on Ice Lake and Zen 5, and loses 5 to 8% on Zen 4 ([methods.csv](../bench/ablations/results/ice-lake/methods.csv) of each core, rows `schoolbook`).

A call that holds limbs in several formats can convert between them with the multiplier. Starting $s>0$ bits into an old 52-bit limb $L_q$, the next 52 bits equal $`\mathrm{hi}(L_q,2^{52-s})+\mathrm{lo}(L_{q+1},2^{52-s})`$, and a mask cuts them down to the new width. Because $2^{521}\equiv1$, multiplying by $2^k$ comes down to choosing a different $s$. Floating-point code rounds a limb at the new boundary and scales both pieces. Test kernels implement these conversions, [with IFMA](../bench/ablations/methods/eleven.c) and [in floating point](../bench/ablations/methods/doubles521.c). From eleven limbs to ten, multiply-adds take 0.70 to 0.77 of the time of shifts and masks on Intel's cores, and in the other direction 0.91 to 0.97, while on Zen 4 and Zen 5 they take 1.04 to 1.22 times as long ([methods.csv](../bench/ablations/results/ice-lake/methods.csv) of each core, rows `limbs`). The shared assembly converts limbs with shifts and masks.

## Accumulator initialization and biased limbs

The remainder of the chapter depends throughout on two techniques that absorb additions without spending an operation. First, an accumulator may start from any value. Second, a limb may be enlarged without changing the element.

A multiply-add accumulates into whatever its destination holds. The first one in a column usually adds to zero, but it can start from any value already at hand. If the columns of $ab$ are initialized with the limbs of $c$, the result is $ab+c$ with no addition. A folded high column can enter like this too, as can a block product shared by two outputs. A constant needs one load.

Such constants are frequent. IFMA multiplies unsigned numbers, which forces a bias onto a difference to keep it positive, and floating-point code requires rounding constants. Ordinarily the constant is subtracted afterwards. That subtraction can be dropped if the constants across all columns sum to a multiple of $p$ ([Lean](../proofs/NistP/Field/FmaMore.lean)). Since only their high bits matter, their low bits are free.

The condition is $`\sum_k c_k\omega_k\equiv0 \pmod p`$, where $\omega_k$ is the known weight modulo $p$ with which the constant $c_k$ enters the result. That weight is a power of two, or a signed sum of powers for a shared accumulator. [Lattice reduction](arguments/vector-operands/starts384.py) solves it, as it does [for the test kernels](../bench/ablations/vector/solve.py). Ten constants, each free within $2^{46}$, always admit a solution in two arrangements of a P-384 product ([bound](arguments/vector-operands/README.md#starting-constants)). With more constants, and about 48 free bits at each limb, the condition can be put in triangular form. The [generator](../code/small/gen/ifma384.go) of the shared assembly solves it in eight steps, 48 bits apart, starting with the lowest.

The second technique exploits the redundancy of the representation. The element does not change if a limb of $w$ bits gains $\kappa2^w$ while $\kappa$ less is carried out of it. Such an enlarged limb is *biased*. Biasing keeps later differences non-negative, or gives later products a known size. The bias adds no work, because carry propagation can introduce it: the smaller carry comes from initializing the limb's column $\kappa2^w$ lower, and the larger limb from `vpternlogq`, which masks the limb and sets the extra bits in that same operation.

Negation is made cheap by a related choice of representation. For P-521, flipping all 521 bits negates an element. A P-384 table can instead store $y+c$, with $2c=2^{384}-1-p$. Flipping all 384 bits turns it into $-y+c$ ([Lean](../proofs/NistP/Field/Reduce384.lean)), and an xor thus applies the secret sign of an entry. Routines for $[k]G$ apply their signs in this way, [on P-521 with IFMA](../code/small/gen/comb521.go) and [on P-384 in general registers](../code/small/gen/base384x.go). Flipping the bits of a signed limb $a_i$ gives $-a_i-1$, so a table in signed limbs would store $y-c$, with $2c$ congruent to the number whose limbs are all 1. No code does this.

## P-384 in eight 48-bit limbs

In IFMA and floating point, P-384 field elements are stored in eight 48-bit limbs. With IFMA, fold and carry propagation together make up a single step of five operations per limb, with extra work for the top columns. In test-kernel measurements, Montgomery multiplication on 52-bit limbs needs 1.14 to 1.31 times the running time of schoolbook multiplication on the 48-bit limbs ([ratios](../bench/results/ratios-more.txt); three widths, four cores). The limbs account for the gain. On the same limbs, the fold alone and four Montgomery steps alongside a shorter fold [differ by about 5% at most](#alternatives). The exception is 512 bits on Intel's cores, where the fold leads by 8 to 9% (the best form of each).

Because the prime of P-384 has five terms, its fold takes real work. The split $384=8\cdot48$ suits both IFMA and floating point and puts each term of $p$ either on a limb boundary or 32 bits above one. For $x=2^{48}$ and $z=2^{32}$,

```math
x^8\equiv 1+x^2+z\,(x^2-1)\pmod p .
```

Each high column is thus added at four places, two aligned with a limb and two 32 bits into a limb. At the top of Figure 10.2 this is drawn for column 10, which goes to limbs 2 and 4. These limbs and this fold appear for P-384 in floating point in [Gao et al.](https://zhengfangyu.github.io/assets/papers/TIFS2021.pdf) (2021, appendix B), and Cheng, Fotiadis, Großschädl and Page ([2025/1283](https://eprint.iacr.org/2025/1283)) use 48-bit limbs in IFMA for the prime of BLS12-381.

<img src="../figures/10-fold.png" width="540" alt="Top: sixteen columns in a row; four arrows lead from column 10 to column 2 and column 4 (blue, at the start of the limb, sign plus) and to the points 32 bits into column 2 (orange, minus) and column 4 (orange, plus), the four positions into which a high column is folded for P-384 in 48-bit limbs. Bottom: carry propagation for one limb, drawn as bars with one cell per byte. The bar c starts at bit 0, the bar d at bit 32. Their sum above bit 32 is v. The new limb is four bytes of c and two bytes of v; the rest of v, from bit 48, is the carry to the next limb.">

*Figure 10.2. Where a high column goes, in four places (top); one limb and its carry computed from $`c`$ and $`d`$, without $`c+zd`$ being formed (bottom).*

Let $l_j$ be the low columns and let $h_j$ be column $8+j$. Limb $j$ receives an aligned sum and a sum that belongs 32 bits higher: $`c_j=l_j+h_j+h_{j-2}`$ and $`d_j=h_{j-2}-h_j`$. The aligned sum is cheap, since $h_j$ can be the initial value of $l_j$. The hard part is $`zd_j`$. The sum $d_j$ is uncarried. For factors of one to four units of $2^{48}+2^{44}$ it is 56 or 57 bits wide ([computed](arguments/vector-operands/out/fold384.txt)), and for factors whose limbs fill all 52 bits it can reach 60. In both cases it is too wide to be shifted up by 32 within a lane.

We fold and carry in one step. Rather than shift $d$ up, split $c$ at bit 32, add $d$ to the upper part, and split the result 16 bits higher, at the limb boundary:

```
v_j    = (c_j >> 32) + d_j
limb_j = (c_j mod 2^32) + 2^32 · (v_j mod 2^16) + (v_(j−1) >> 16)
```

The first two terms, four bytes of $c$ and two bytes of $v$, are put together by one byte shuffle. The third term, the carry from the limb below, is below $2^{44}$ in size and fits in the spare room (Lean: [value](../proofs/NistP/Field/Reduce384Limbs.lean), [sizes](../proofs/NistP/Field/Operands.lean) for the columns of one product). Per limb, the step uses five operations with a dependency chain of length four; cutting $d$, adding both parts and carrying uses seven with a chain of length five ([counted by hand](arguments/vector-operands/README.md#the-one-step-fold)). When multiplications depend on each other, the shorter chain matters more. When a multiplication is followed by a linear step (times 2 or 3, minus another element), that step is applied to $c$ and $d$ before the split and does without a separate carry.

The top columns call for extra handling. In the sums above, $`h_{-2}=h_{-1}=0`$, and $h_6$ and $h_7$ are folded first. Because columns 14 and 15 fold partly into columns 8 and 9, the multiplier first adds $h_6(1+z)$ and $h_7(1+z)$ to those columns. The carry out of the last limb, $u=\lfloor v_7/2^{16}\rfloor$, has the weight of column 8. With one element per lane, $u$ has about 40 bits; column 7 is then finished early and $u$ is added to $h_0$. If there is [one element per register](#one-element-across-lanes), $u$ is only a few bits wide and re-enters as $u(1-z)$ in limb 0 and $u(1+z)$ in limb 2. Constants in the initial values fix the signs of the shifted words and keep every limb non-negative.

The multiplier can take over the fold as well; [curve25519-dalek](https://docs.rs/crate/curve25519-dalek/4.1.3/source/docs/ifma-notes.md) folds uncarried columns by 19 with it. On these limbs the same takes one multiply-add and a shift, using $zD=\mathrm{lo}(D,z)+2^{52}\lfloor D/2^{20}\rfloor$; this is valid for any $D\ge0$, as the first term depends only on the low 20 bits of $D$. Of the two terms, the first goes into the column's low accumulator; the second carries the weight of the next column's high halves and serves as their initial value. Including the carry, this also amounts to five operations per limb.

When each lane holds one element, the IFMA multiplications of the C and Rust implementations and of this note's [Go implementation](../go/README.md) fold the two top columns this way. The initial values make these columns negative, but the identity also holds in two's complement if the shift is arithmetic. [Test kernels](../bench/ablations/vector/ifma384.py) that fold all columns on the multiplier have about as many operations in schoolbook multiplications and squarings (202 compared with 203, and 153 compared with 154), and more with a level of Karatsuba (201 compared with 190). Timed on Karatsuba multiplications and squarings, the two folds differ by at most 7%, in either direction ([vector.csv](../bench/ablations/results/ice-lake/vector.csv), rows `folds`).

## Karatsuba multiplication

In a schoolbook IFMA multiplication for P-521, four operations in five are multiply-adds, since the fold costs nothing, and Karatsuba's method can trade some of these for additions. The trade helps in 128- and 256-bit registers, where additions have a port of their own: two levels lower a P-521 multiplication from 121 limb products to 75, and in test kernels the schoolbook method takes 1.18 to 1.38 times as long ([ratios](../bench/results/ratios-more.txt)). Only the total matters in 512-bit registers, so most of the new additions must leave the operation count unchanged. In the transposed form of the method, initial values and biased limbs absorb them.

In the ring, a fixed factor acts on the limbs of the other factor as an $11\times11$ Toeplitz matrix. A $2\times2$ Toeplitz matrix-vector product can be computed in three multiplications, and the direct way uses four. One of the three, $s$, is common to both outputs:

```math
\begin{pmatrix}T_0&T_{-}\\ T_{+}&T_0\end{pmatrix}\begin{pmatrix}v_0\\ v_1\end{pmatrix}=\begin{pmatrix}s+(T_0+T_{-})\,v_1\\ -s+(T_0+T_{+})\,v_0\end{pmatrix},\qquad s=T_0\,(v_0-v_1).
```

The identity extends to blocks. Split the vector into six limbs $v_0$ and five limbs $v_1$, pad $v_1$ with a zero, and partition the matrix to match. This split makes the two diagonal blocks equal. Leaving out the padded zero, one level uses $36+30+30=96$ limb products, down from 121, and a second level, applied to each of the three blocks, takes this to 75 ([Lean](../proofs/NistP/Field/Counts.lean)). [Fan and Hasan](https://doi.org/10.1109/TC.2007.19) give the two-way split and cite Winograd (1980) for it, and [2020/1302](https://eprint.iacr.org/2020/1302) writes it with signs.

Few additions are needed in this form. Most of them precede the limb products, and a Toeplitz block has few distinct entries to add there. After the products only $s$ is left to combine. The first six outputs start from $s$, which adds no operation, and the other five from a constant minus $s$.

<img src="../figures/10-ports.png" width="540" alt="Three columns: schoolbook, one level of Karatsuba, two levels. Top: the limb products as small squares, 121 in one block, 96 in three blocks, 75 in nine. Middle, 128 and 256 bits, three ports: multiply-adds of limb products (blue) fill ports 0 and 1, all other operations (grey) go to port 5 first; the height in cycles falls from 121 to 96 to 92. Bottom, 512 bits, two ports, 0 and 5: all operations share both ports, with heights of 148, 136.5 and 138 cycles.">

*Figure 10.3. Port bounds, from operation counts, of a P-521 multiplication with IFMA for zero, one and two levels of Karatsuba.*

When three ports are available, each level takes cycles off the bound until the third port is full. With two, the first level takes off a little and the second nothing. At 512 bits the three forms have 296, 273 and 276 operations. At 128 and 256 bits they have 307, 283 and 276, with the shifts of the first two forms placed on port 5.

These totals come from [test kernels](../bench/results/tuning/designs.csv), except for the 273, which [a program](arguments/vector-operands/README.md#ordinary-karatsuba) counts for factors of one unit with nine merges by multiply-add. The test kernel with one level has 278. A third level adds operations: [a tested program](arguments/field-counts/out/karatsuba.txt) counts 307, 283 and 278 for the three forms, and it counts at least 325 with a third level of $3\times3$ blocks in six products.

The timings bear the counts out. Every pair in the table gives the schoolbook time over the time with one level and over the time with two, as timed with [test kernels](../bench/ablations/vector/README.md) on four cores ([summary.csv](../bench/ablations/results/summary.csv), rows `fields`). These kernels do their shifting on the multiplier ports, which gives them bounds of 132, 107 and 92 cycles on Intel's three ports. Differences of less than about 5% cannot be told apart from measurement noise.

| bits | Ice Lake | Granite Rapids | Zen 4 | Zen 5 |
|---|---|---|---|---|
| 128 | 1.18, 1.28 | 1.18, 1.31 | 1.20, 1.34 | 1.20, 1.38 |
| 256 | 1.12, 1.18 | 1.14, 1.23 | 1.20, 1.36 | 1.20, 1.38 |
| 512 | 1.05, 0.98 | 1.08, 1.05 | 1.20, 1.39 | 1.20, 1.36 |

When each lane holds one element, the C, Rust and Go implementations multiply with two levels at every width that they use. In the routines, where a factor arrives [biased](#unsigned-differences), the multiplication has 278 operations. In the handler for multiplications, which adds the bias, it has 289. The multiplication of eight elements at 512 bits takes 141 cycles on Ice Lake in the routines and 147 cycles in the handler. The second level gives no gain there: with equal search effort, test kernels for eight multiplications take 151 cycles without a level, 143 cycles with one level and 154 cycles with two levels. [Zen 5](11-machine.md#other-cores) runs multiply-adds on two of its four vector pipes, leaving room for additions. On that core two levels gain as much at 512 bits as at the narrower widths.

### Unsigned differences

Because IFMA multiplies unsigned numbers, no limb of $`v_0-v_1`$ may be negative, and neither may any limb of the differences at the second level. Biasing the limbs guarantees this. A product destined to become the vector of a later multiplication is biased by $4,3,2,1,1,0,1,1,0,0,0$ units of $2^w$, in ring order, while a difference with that role must be biased more heavily. With these biases, every limb is at least as large as the limb subtracted from it. These values are one solution that holds for the ranges below; the generators of the [shared assembly](../code/small/gen/ifma521.go) and of the Go implementation's assembly derive their biases from a search over the limb ranges of each call. Similar biases for nine limbs appear in [chapter 9](09-field-scalar.md#toeplitz-multiplication-for-p-521).

<img src="../figures/10-stairs.png" width="540" alt="Top: eleven bars for the limbs 0 to 10 in ring order, each a grey bias with the limb's range on top, in units of 2^47: 8 to 10, 6 to 8, 4 to 6, 2 to 4, 1 to 2, 0 to 1, then after the first level of Karatsuba 1 to 2, 1 to 2, 0 to 1, 0 to 1, 0 to 1. Dashed lines mark the second-level splits after limbs 2 and 8. Bottom: thirteen pairs of ranges and two limbs, 5 and 8, from which nothing is subtracted, for the first level (limb f and f + 6) and the second level inside v0, v1 and their difference; in each pair the blue range lies above the red one, and in three pairs they touch.">

*Figure 10.4. Top: the ranges of the biased limbs in ring order, where limbs 0 to 3 have 48 bits and the rest 47. Bottom: the pairs subtracted at each level, with $`\delta_f`$ equal to limb $`f`$ minus limb $`f+6`$.*

In three pairs the biases are only one unit of $2^{47}$ apart, and the two ranges touch: limb 4 with limb 10, and limbs 6 and 7 with limbs 9 and 10. For these pairs the argument needs the carries into limbs 9 and 10 to be small. It also needs a lower bound for the other limbs, which comes from a bias added before the carry. Excluding the biases above, limbs 0 to 8 lie between $2^{13}$ and $2^w+2^{15}$, and limbs 9 and 10 between 2 and $2^w+2^{12}$. All differences are non-negative within these bounds ([Lean](../proofs/NistP/Field/Tables521.lean)), and the product's output falls back inside them ([Lean](../proofs/NistP/Field/Operands.lean)).

The one-level form with 273 operations adds a bias of $2^{47}+2^{17}$ to five limbs. The bias enters through the upper word of the double-word shift by 47 that extracts the carry. That word adds multiples of $2^{17}$, and this bias is the smallest such multiple above the subtracted limbs.

The factor from which the matrix is built can have limbs as large as $3\cdot2^w$. Four such limbs, some of them doubled, can then sum to $15/16$ of $2^{52}$ ([computed](arguments/vector-operands/out/eleven.txt)). High sums may go negative, and they are shifted and added modulo $2^{64}$.

Signed limbs exchange the roles: $s=T_0(v_0+v_1)$ goes with differences of blocks, and all eleven outputs are initialized to $s$. Ordinary Karatsuba also stays inside 52 bits, but its additions follow the products, with no initial value there to absorb them: [one arrangement](arguments/vector-operands/README.md#ordinary-karatsuba) of one level, for factors of one unit, has 297 operations, versus 273 for the transposed form.

### Karatsuba merged with the P-384 fold

For P-384 with one element per lane, one level of Karatsuba is merged with the fold in the IFMA backends of the C, Rust and Go implementations. In [ifma](../code/small/gen/ifma384.go) the multiplication has 201 operations. Test kernels have 190; schoolbook multiplication has 203 and needs between 1.08 and 1.19 times as much time on Ice Lake, Zen 4 and Zen 5, and between 1.02 and 1.05 times as much on Granite Rapids ([ratios](../bench/results/ratios-more.txt)). Factors with limbs above $2^{51}$ leave no room for the sums and need the schoolbook form.

The fold of P-384 needs only the high columns $h_j$ and the wrapped sums $l_j+h_j$. The three half-size products of Karatsuba's method provide these at lower cost than the separate columns. Let $P$, $R$ and $M$ be the columns of the products of the low halves, of the high halves and of the sums. For $`i<4`$, $`h_{4+i}=R_{4+i}`$, $`h_i=M_{4+i}+R_i-(R_{4+i}+P_{4+i})`$, $`l_i+h_i=h_i+P_i`$, and $`l_{4+i}+h_{4+i}=M_{4+i}+M_i-(h_i+P_i)`$. Accumulating the sums on top of one another leaves two subtractions for each $i$ if low and high halves are merged first, and nearly twice as many otherwise, as in [this program](arguments/vector-operands/starts384.py). Curve41417 ([2014/526](https://eprint.iacr.org/2014/526)) takes a similar approach, merging Karatsuba with its reduction.

Storing the sums formed from a factor lets later multiplications by the same factor reuse them, but this requires a second entry point and more loads. With two levels on P-521 such sums are 40 of the 276 operations. Storing only the doubled limbs of a schoolbook factor gains nothing at 256 bits, where additions have their own port ([test kernel](../bench/ablations/methods/eleven.c)). The Go implementation's [AVX2 code for P-521](../go/_asm/avx2_521.go) stores the first-level sums for multiplications by one element, and the [routines for P-521 on Arm](../code/small/gen/hybrid521.go) store doubled limbs and sums of diagonals with a factor.

The additions around a split make up a linear circuit that admits many equivalent expressions, differing in length and in the ranges of their intermediate sums. For the floating-point test kernels, [a search](../bench/ablations/vector/circuit.py) finds short ones, and the generator tracks the ranges.

## P-521 in ten 52-bit limbs

Using fewer limbs is another way to lower the number of limb products. Since $521=10\cdot52+1$, ten full limbs fall one bit short of P-521. A multiplication then needs 200 multiply-adds and no merge, where eleven limbs need 242. Ten limbs run in [test kernels](../bench/ablations/vector/ten521.py), in the two forms described below. At 128 and 512 bits, with each width using the form that suits it, they are faster than schoolbook multiplication on eleven limbs, but the relevant competitor is Karatsuba. Ten limbs are faster than Karatsuba in two cases: for squarings on their own, compared with ordinary Karatsuba, and for multiplications at 512 bits on Intel's cores, where the advantage is measurable only on Granite Rapids.

Two things stand in the way: ten limbs wrap at bit 520 rather than 521, and they leave no spare bits.

Because $2^{520}\equiv1/2$, a term that wraps would have to be halved. Storing each element as its half modulo $p$ avoids this. Sums do not change, and a multiplication of the halves $A$ and $B$ must return $2AB$. Terms that wrap then count once and the others twice: column $k$ equals $`2U_k+W_k`$, where $U_k$ collects the $\mathrm{lo}$ and $\mathrm{hi}$ parts that stay below limb 10, and $W_k$ the parts that wrap around. Ten accumulators first collect $U$, are doubled once, and then accumulate $W$.

Having no spare bits means that every factor needs a full carry chain from limb to limb. The latency of this chain can be hidden. A multiplication leaves its columns uncarried, and later code carries them in the gaps between its multiply-adds (*deferred carries*). In the [trees of additions](03-addition.md#levels-and-trees) of $[k]G$ an independent multiplication stands between almost every result and its use. In a chain of doublings the next squaring depends on the result, but it can start on the low limbs while the carry is still moving up. The [mulx backend for P-521](09-field-scalar.md#vector-assisted-multiplication-for-p-521) defers its carries in this way.

The length of a carry chain has to come from the range proof, since random tests do not reach the failures: on the columns of one product, a single chain started from the top column's own quotient by $2^{53}$ is exact unless the low 53 bits of that column lie within 36 of $2^{53}$ ([Lean](../proofs/NistP/Field/Variants.lean)), and there it can be wrong ([Lean](../proofs/NistP/Field/Edges.lean), for columns of these sizes).

Separate code for $ab$, $ab+cd$, $a^2$ and $a^2-m$ can, taken together, overflow the [micro-op cache](11-machine.md#instruction-decoding). Multiplications can share a body that leaves the columns in registers, and the caller, which is public, selects what follows it. The IFMA backends of the C, Rust and Go implementations [share one body](#c-rust-and-go-implementations) among multiplications, doublings and column steps, and on P-521 this body leaves the columns in registers.

The leftover bit is handled in one of two ways. In the first, the bit becomes a small digit above the 52 bits of limb 9, and that limb never reaches $3\cdot2^{52}$. The multiplier ignores the digit 0, 1 or 2 above its 52 bits, and a masked addition of the other factor supplies it: after the doubling for a digit of 1, and before the doubling for a digit of 2. If both factors have a digit, one of the two additions uses its factor without the digit. This form suits 128 and 256 bits, where the multiplier ports are the bottleneck and the additions have the third port.

The second is sign and magnitude. A value with bit 520 set is represented as minus its complement, which fits in 520 bits, and the signs are stored separately. Normalization needs two carry chains, which can overlap with another multiplication; with the signs in a mask it takes [51 operations](../bench/ablations/methods/ten.c). The timed kernels keep the sign above limb 9 and spend 54 of their 266 operations there, while the form with the digit needs 285. This makes sign and magnitude the form for 512 bits on Intel's cores.

For multiplications, the schoolbook method on eleven limbs takes 1.07 to 1.20 times as long as ten limbs do on four cores, with ten limbs in the first form at 128 bits and in the second form at 512 bits ([ratios](../bench/results/ratios-more.txt)). Two levels of Karatsuba on eleven limbs are faster than ten limbs at 128 bits and, on Zen, at 512 bits. At 512 bits on Intel's cores, one level takes 1.02 times as long as ten limbs on Ice Lake, which is within measurement noise, and 1.09 times as long on Granite Rapids.

For squarings, the Toeplitz form does nothing, and eleven limbs need 66 limb products. Ordinary Karatsuba squares with 56 limb products and about 46 extra operations. [By operation count](arguments/vector-operands/out/squares.txt) this should pay on Zen, where additions have two dedicated pipes, but not on cores with three ports. In test kernels it is level with the 66 limb products on Zen 4 and Zen 5. On Ice Lake and Granite Rapids it takes 1.13 to 1.17 times as long at 128 and 256 bits, and 1.23 and 1.26 times as long at 512 bits ([vector.csv](../bench/ablations/results/ice-lake/vector.csv), rows `squarings`). Ten limbs need 55 limb products, and the schoolbook squaring on eleven limbs takes 1.05 to 1.12 times as long at 128 and 256 bits; at 512 bits on Intel's cores the two are level.

In a whole doubling, sums need to be carried before they are multiplied, and the gain disappears. For two multiplications and six squarings at 128 bits, with each format in its best formula and with eleven limbs using two levels, ten limbs take 0.96 times as long as eleven on Granite Rapids, 1.02 times on Ice Lake, 1.09 times on Zen 4 and 1.11 times on Zen 5 (`vector-kernels.csv` of [each core](../bench/ablations/results/), medians). In sequences of mixed additions, in which each difference is a factor and has to be carried first, ten limbs need 5–7% more operations at 512 bits than eleven with two levels, and 1–4% more than with one ([searched plans](arguments/alternatives-fields/README.md#vector-code), which vary among themselves by up to about 2%).

## Multiplication with 32-bit integers

Where an x86-64 core lacks IFMA, vector code multiplies secrets as 32-bit integers. Since the AVX2 multiplier delivers the full product from one instruction and handles signed operands, no halves have to be merged and differences are allowed to be negative. Limbs are shorter and correspondingly more numerous. For P-521 the C and Rust implementations use 18 limbs, which give the fewest limb products. The Go implementation ([avx2_amd64.go](../go/avx2_amd64.go)) uses 20, which are short enough that sums can be multiplied without a carry. For P-384 all three implementations use 16 of these short limbs.

On [AMD's cores without IFMA](../code/small/MACHINE.md#backends) the C and Rust implementations choose avx2 for both curves, with [routines](#routines) for some operations. Without routines, their [backend for `mulx`](09-field-scalar.md#c-and-rust-implementations) multiplies the ECDH time of the C implementation by 1.16 for P-384 and 1.20 for P-521 on Zen 2, and by 1.30 and 1.44 on Zen 3 ([small.csv](../bench/results/small.csv), run `builds`). On Zen 2 a routine in general registers is nevertheless a little faster for $[k]P$ on P-384.

### Eighteen 29-bit limbs

P-521 can be represented by 18 signed limbs, with $t=2^{29}$ and $t^{18}=2$, and two nested Karatsuba-like splits reduce its 324 limb products to 162.

Splitting three ways once leaves 216 of the 324. That already fills all three ports, so a second level must be cheap in additions; a tower of two different splits meets this requirement. Limb weights take the form $`t^iu^jw^k`$, where $`i,k<3`$, $`j<2`$, $u=t^3$, $w=u^2$ and $w^3=2$. The split over $t$ follows the symmetric form, $`a_ib_j+a_jb_i=a_ib_i+a_jb_j+(a_i-a_j)(b_j-b_i)`$, and has six products. Inside each of these, the split over $u$ takes the transposed form: for factors $`x_0+x_1u`$ and $`y_0+y_1u`$, first $`R=y_0(x_0+x_1)`$, then $`R+(wy_1-y_0)x_1`$ and $`R+(y_1-y_0)x_0`$. The leaves are $3\times3$, modulo $w^3=2$, for a total of $6\cdot3\cdot9=162$.

In [a test kernel](../bench/ablations/vector/int29.py) one multiplication needs 24 and 32 operations to prepare its two factors (work shared by all multiplications with the same factor), 405 for the limb products and their sums, and 86 for carry propagation (or 80 if looser limbs are acceptable), totalling 547. A single three-way split needs 579 operations, and the schoolbook method needs 744 ([counts](../bench/results/tuning/designs.csv)). The single three-way split takes 1.00 to 1.08 times as long as the tower on four cores, and the schoolbook method takes 1.28 to 1.45 times as long (rows `integers` of [vector.csv](../bench/ablations/results/ice-lake/vector.csv)). The first difference is within noise: searches on the tower differ from one another by 4 to 9%.

The [avx2 backend](../code/small/gen/avx2521.go) makes the same split over $t$ and cuts each product of six limbs into halves, as a Toeplitz matrix with $u^6=2$. It also has 162 limb products in a total of 597 operations.

A column holds the sum of at most 35 limb products, with wrapped terms counted twice, and its 63 bits have room for 128 products of $2^{28}$ by $2^{28}$. In units of $2^{28}$, the product of the bounds on the two factors can therefore reach 3.65 in the columns, and the form with 216 limb products admits 3.5 units in one factor and one unit in the other ([Lean](../proofs/NistP/Field/Bounds.lean), for the columns). Within the tower the operands grow to four and six times their size yet must stay inside 32 bits, and factors with limbs centred on zero keep within that limit up to 2 and 4/3 units ([computed](arguments/vector-operands/out/eighteen.txt)). The avx2 backend accepts factors of one unit, and its loops propagate the carries of a sum before they multiply it.

Squaring can split the limbs into even and odd ones, $a=e+to$, with $a^2=e^2+t^2o^2+t((e+o)^2-e^2-o^2)$. This reduces the number of limb products from 171 to 135, and the test kernel then has 388 operations. The avx2 backend retains the split over $t$: six squarings of six limbs have 126 limb products in a total of 420 operations.

### Twenty 26-bit limbs

For P-521 the Go implementation strikes a different balance, with more limb products and less work between multiplications ([generator](../go/_asm/avx2_521.go)). Twenty signed limbs of 26 bits (27 for the last) hold each element, two limbs to a 64-bit word, and four elements are processed in parallel. The limbs wrap at bit 520, like [ten limbs](#p-521-in-ten-52-bit-limbs) of 52 bits, and accordingly each element is again stored divided by two modulo $p$. Column $k$ of $2AB$, for stored values $A$ and $B$, is twice the terms with $i+j=k$ plus the terms with $i+j=k+20$. Computing these columns is a Toeplitz matrix-vector product. After [two levels of Karatsuba](#karatsuba-multiplication), 225 of the 400 limb products are left, more than the 162 for eighteen limbs.

The gain is that a factor can be a short sum of earlier results with neither a carry nor a bias. Curve formulas evaluated [four multiplications at a time](#one-round-across-lanes) profit from this. In the doubling and in the [column step](04-variable-base.md#one-sign-per-base) $R\leftarrow2R+T$, which doubles the point $R$ and adds a column $T$ of the comb in a single formula, a factor is a sum of up to five products ([rounds](../go/_asm/avx2.go)).

### Sixteen 24-bit limbs

The C and Rust implementations multiply secrets of P-384 using sixteen signed limbs of 24 bits. These limbs also accept uncarried sums as factors, and in the column step such sums have up to five terms ([generator](../code/small/gen/avx2384.go), [rounds](../code/small/gen/rounds.go)). Two levels of Karatsuba cut the 256 limb products to 144. With $x=2^{24}$ ([Lean](../proofs/NistP/Field/Lanes.lean)),

```math
x^{16}\equiv1+x^4+2^8\,(x^5-x)\pmod p .
```

Every term of the fold falls on a limb boundary or 8 bits above one, and as with 48-bit limbs [the fold and the carry form one step](#p-384-in-eight-48-bit-limbs): each limb takes in an aligned sum $c$, which contains the carry from below, and a sum $d$ weighted by $2^8$, and the carry it produces is $`\lfloor(\lfloor c/2^8\rfloor+d)/2^{16}\rfloor`$. The four highest columns fold partly into columns 16 to 20, and that part is added first. In the Go implementation the products leave limbs centred on zero, so $c+2^8d$ stays within a word and is formed directly.

With limbs near the width of the multiplier, P-384 would need 14 limbs of 28 bits. After one level of Karatsuba, their columns already total [301 operations](arguments/field-counts/out/limbs14.txt), more than the 276 operations of a full floating-point multiplication with [offset limbs](#offset-limbs). Fourteen limbs appear again [in NEON](#products-in-neon), where one instruction multiplies and adds.

## Double-precision floating point

Even without IFMA, a core has a wide floating-point multiplier, and four or five operations on it give an exact product of 48-bit limbs. A double-precision number carries 53 significant bits; the product of two 48-bit limbs has 96. A fused multiply-add computes $uv+K$ exactly and rounds once. The position of that rounding is set by a large constant $K$, and a second FMA recovers the part rounded off. Only [public data](01-problem.md#multipliers-and-backends) is handled in floating point. The C and Rust implementations use it in [two routines](../code/small/MACHINE.md#verification-in-floating-point), for verification on P-384 on Zen 2 and Zen 3. The other forms in this section run in test kernels.

### Splitting with two constants

The constant $K$ places the leading bit at position 100, making the 53 retained bits end at bit 48; a second constant, $C$, fixes the exponent of the low part analogously. The constants for integers of magnitude at most $2^{48}$ are $K=1.5\cdot2^{100}$ and $C=1.5\cdot2^{52}$:

```
h = fma(u, v, K)      s = (K + C) − h      l = fma(u, v, s)      uv = (h − K) + (l − C)
```

Each of $h$ and $l$ stays inside a binade, an interval $[2^e,2^{e+1})$ on which the exponent does not change. It follows that their bit patterns are integers plus a constant. Integer additions can sum them into their columns, and at 256 bits these additions run on the third port. A limb product comes to five operations, those two additions among them. Limb products this expensive make Karatsuba worth using at 256 and at 512 bits, and no bias is needed for signed limbs. Emmart, Zheng and Weems (ARITH 2018) introduced the split with two constants, rounding toward zero on wider unsigned limbs. Rounding by a large constant is an older technique (see [2019/1166](https://eprint.iacr.org/2019/1166)).

The two routines multiply this way, four elements at a time ([generator](../code/small/gen/doubles.go)). Limbs are signed, and with two levels of Karatsuba on differences, a multiplication has 36 limb products and 349 operations. The constant is $K=1.5\cdot2^{103}$, so that products split at bit 51 and the high parts are shifted up by three bits. The higher binade leaves room for uncarried sums: in units of $2^{47}+2^{41}$, the bounds on two factors may have a product of 15. The generator checks that every result is exact or lies in one binade. It tracks each value as a combination of limbs and limb products, because interval bounds without this tracking would miss the cancellation in Karatsuba's sums. With these routines a verification takes 0.60 of the time that it needs in avx2 without routines on Zen 2, and 0.69 on Zen 3 ([small.csv](../bench/results/small.csv), run `builds`).

<img src="../figures/10-split.png" width="540" alt="Three panels of bars over one axis of bits from 100 down to 0, divided by a dashed line at bit 48, showing how a limb product is split at bit 48 in double-precision floating point. First: a 96-bit limb product uv, a constant K at bit 100 that fixes the exponent, the high part h above the line and the low part l below it; five operations per limb product. Second: the accumulator H takes the place of K and becomes H prime; the remainder r; four operations. Third: the product itself reaches bit 100 and needs no constant there; four operations, with no subtraction between the two fused multiply-adds.">

*Figure 10.5. Fixing the exponent with a constant (five operations), with the accumulator (four) and with the product itself (four).*

### Chained columns

Accumulating in the first FMA makes one operation unnecessary. The sum $H$ of the high parts starts as $K$ and then replaces it, and each product is added to $H$ directly. Such a *chained* column computes its products one after another, and in the simplest case every partial sum is in the binade of $K$. Under round-to-nearest, a column of no more than 64 products is exact provided the total of their sizes, counting an extra $2^{47}$ per product, does not exceed $2^{99}$ ([Lean](../proofs/NistP/Field/Fma.lean)).

```
H' = fma(u, v, H)     D = H − H'     r = fma(u, v, D)     L = L + r      column = (H − K) + L
```

The four operations are all floating-point, so at 256 bits on Ice Lake they must all run on the two multiplier ports. At 512 bits only the total matters, and entire columns can be chained. A [test kernel for P-521](../bench/ablations/methods/doubles521.c) does so in 406 operations with two levels of the Toeplitz split and in 534 operations without them ([counts](../bench/ablations/results/methods-operations.csv)). In [searched kernels](../bench/ablations/vector/fma521.py) of these two forms, which have 413 and 549 operations and let the high sum range over more than one binade, schoolbook multiplication takes 1.34 to 1.43 times as many cycles at 512 bits on four cores ([vector.csv](../bench/ablations/results/ice-lake/vector.csv), rows `splits`). In AVX2 on Granite Rapids, Zen 4 and Zen 5, the form with two levels needs 0.81 to 0.86 of the time taken with [eighteen integer limbs](#eighteen-29-bit-limbs). The two are not ranked on Ice Lake: floating point takes 53 cycles there, while the integer form takes 56 cycles in these rows and 52 in the rows `integers`.

### Offset limbs

A bias on the limbs is another way to replace $K$. *Offset limbs*, say between 4 and $5.6$ times $2^{48}$, place each product in $[2^{100},2^{101})$ and fix its leading bit without a constant:

```
h = fma(u, v, C)      l = fma(−u, v, h)      uv = h − l          if 2^100 ≤ uv ≤ 2^101 − 2^54
```

No subtraction is left between the two FMAs. The first FMA adds the small constant $C$, confining $l$ to a binade, so both parts can still be summed as integers. The drawback is that formulas must keep their operands within such bands.

The offset is a multiple of $p$, and a subtraction per limb strips the exponent bits from the parts and offsets the result. The split is exact under every rounding mode for products in any fixed binade from $2^{53}$ to below $2^{104}$ that are at least $C$ below the binade's top, and under rounding to nearest the bound is $2^{105}$ ([Lean](../proofs/NistP/Field/Fma.lean)).

This lets Karatsuba use sums of limbs. A [test kernel for P-384](../bench/ablations/vector/fma384.py) in AVX2 has two levels, with 36 limb products and 276 operations in total, and its products fall in binades between $2^{100}$ and $2^{105}$. Sums of four limbs would fall outside that range, so the four innermost middle products multiply differences rather than sums and rely on the split with two constants, with $K$ near $1.5\cdot2^{102}$ or above. Two of these products share a column, and they are chained. That split is exact under every rounding mode when $uv+K$ lies in the binade of $2^{100}$ ([Lean](../proofs/NistP/Field/Fma.lean)). In the higher binades the generator checks the ranges for rounding to nearest.

On four cores this multiplication takes 0.89 to 0.96 of the time of a multiplication with two constants, and 0.93 to 0.96 of the time of a multiplication with chained columns (rows `splits`). These differences are in part within noise. The bands cost operations elsewhere: chained columns raise the multiplication from 276 operations to 286, but a whole doubling in the slope plane has 652 operations with them and 656 with offset limbs. The tightest product stays inside its binade throughout six loops of doublings with offset limbs, with [a margin of 0.7%](arguments/limb-margins/README.md#products-inside-their-binades).

### Requirements

Floating-point code has three requirements:

- The bounds presuppose rounding to nearest. The entry to the shared assembly sets the rounding mode (MXCSR, with exceptions masked), and the exit restores the caller's setting. Whoever takes the routines out of the shared assembly [must do the same](A-lifting.md#taking-parts-of-the-c-and-rust-implementations).
- Subnormals, infinities and NaNs must never arise, even in idle lanes or in calls that end [inconclusive](08-verification.md#fast-path-and-complete-path), as the bounds apply only to zero and normal numbers. Even when none occurs, constant timing is [not guaranteed](13-constant-time.md#assumptions-about-instruction-timing), and secrets are kept out of floating point on that account.
- Two copies of a value must be rounded from an identical exact sum. At a tie, the parity of the accumulated sum determines the result (an example in [Lean](../proofs/NistP/Field/Fma.lean)), so copies of a limb summed in different orders can come out different. With the high sum a multiple of $2^{48}$, a product produces a tie if and only if it is an odd multiple of $2^{47}$. Random limbs produce a tie around once per $2^{43}$ products, while the ends of a range such as $`\pm(2^{w-1}+64)`$ never produce one, so tests need sparse inputs such as $2^{47}$ times an odd limb ([argument](arguments/vector-lanes/README.md#ties)).

### Scaling, carries, squaring and the limit of the method

Limbs can be stored multiplied by powers of two, chosen to express the high part of a column already in the unit of the next column. Because the FMA that adds the low part also scales it, a merge involves no shift. A carry becomes three operations, beginning with `vreducepd` (AVX-512DQ); AVX2 rounds by a constant instead and needs four operations for a carry. Test kernels give such scales for [one element per lane](../bench/ablations/methods/doubles521.c) and for [an element in two lanes](../bench/ablations/vector/pairs.py), $a_0+a_1\theta$ with $\theta=2^{261}$ and $\theta^2=2$, each half of which has six limbs. Since a pair of these limbs spans exactly 87 bits, a three-way split aligns on pairs, and two halves are multiplied with [24 limb products](../bench/ablations/methods/blocks.c) rather than 36, in 0.76 to 0.86 of the time on four cores ([methods.csv](../bench/ablations/results/ice-lake/methods.csv) of each core, rows `blocks`).

Sums built on $K$, $C$ or similar constants carry integers in their low bits. As integers they can be added, masked and shifted at one cycle per step; on Ice Lake, floating point needs four. The multiplication in the two routines does its summing, folding and carrying on these integers, and then converts back to floating point with a blend and a subtraction per limb. Sums of elements do not leave floating point: they are carried by adding and subtracting $1.5\cdot2^{100}$, which rounds a limb below $2^{99}$ in size to a multiple of $2^{48}$.

On the eleven limbs of P-521, squaring is possible in 56 limb products. Write $a=a_0+tA+t^6B$, where $A$ and $B$ have five limbs each. Then
$`a^2=a_0^2+2a_0(tA+t^6B)+(t^2-t^7)A^2+(t^{12}-t^7)B^2+t^7(A+B)^2`$, which needs $11+15+15+15=56$ products, not 66. Eleven accumulators, each used twice, are shared by $A^2$ and $B^2$, as in the reduced refined Karatsuba of [2014/526](https://eprint.iacr.org/2014/526). With chained columns, this needs [300 operations instead of 311](../bench/ablations/results/methods-operations.csv) and takes 0.86 to 0.96 of the time on Ice Lake, Zen 4 and Zen 5 ([test kernel](../bench/ablations/methods/doubles521.c)). There is no gain on Granite Rapids.

Multiplying limbs of 48 bits in four operations achieves $48^2/4=576$ bit products per operation, equal to the rate for 24-bit limbs multiplied in one. Four operations on 52-bit limbs would give 676, but then a column holds ten products. Whichever bit the high sum is rounded at, the sufficient conditions above allow at most two products of centred 52-bit limbs, and a chained column of ten can lose bits from any start ([Lean](../proofs/NistP/Field/Lanes.lean) for $K=1.5\cdot2^{52+g}$, $`g<128`$; [by hand](arguments/vector-lanes/README.md#room-of-a-chained-column) for any integer $K$). The split that rounds toward zero handles 52-bit limbs at five operations per limb product: 500 operations for ten limbs, not counting any carry. 32-bit integers, at one multiplication and one addition per limb product, reach 392 with limbs of 28 bits and 420 with 29 ([rates](arguments/field-counts/out/rates.txt)).

## One element across lanes

Distributing the limbs of a single element across the lanes trades throughput for lower latency. A P-521 multiplication in 256-bit IFMA with this lane assignment costs 36 cycles on Ice Lake, whereas four multiplications run in parallel cost 27 cycles each. But its result is available after 45 cycles, compared with 106 (test kernels, [vector.csv](../bench/ablations/results/ice-lake/vector.csv), rows `chains`).

For tables, batches and most of $[k]G$, every lane is assigned an independent element. The doublings of $[k]P$, by contrast, form a dependency chain in which every step needs the result of the one before it, and for that reason all lanes must be fed from a single point. The [routines](#routines) for $[k]P$ with IFMA and AVX2, and those for $[k]G$ on P-521 with IFMA, end in a chain on which the formulas have few independent multiplications. On that chain they spread the limbs of an element across lanes. The [next section](#one-round-across-lanes) takes the other approach and distributes the multiplications of a single formula across lanes.

If the limbs of $a$ occupy the lanes of a register, a multiplication $ab$ loops over the limbs of $b$. Every limb of $b$ is broadcast to all lanes and multiplies a copy of $a$ rotated by the matching number of lanes. Moving the data adds operations, and on a dependent chain latency limits the speed as well as the ports.

### P-384 in one register

The eight limbs of P-384 fill a 512-bit register. Done the straightforward way, a multiplication has eight shifted rows and sixteen columns, twice the width of the register. Precompute $x^4a \bmod p$ once for a left factor $a$, with $x=2^{48}$ as before, and multiply the upper four limbs of $b$ by it in place of $a$: half of the shifts disappear. Limbs $j$ and $j+4$ of $b$ then need an equal shift and share accumulators.

<img src="../figures/10-row.png" width="540" alt="Top: eight rows of eight cells, each one column further right, over sixteen columns; blue for the limbs b0 to b3, orange for b4 to b7. Each row is a register times one broadcast limb of b. Middle: with x^4 a modulo p precomputed in place of a, the orange rows move four columns lower and lie under the blue ones, row pairs sharing accumulators; twelve columns remain. Their sum has eight columns in one register and four beyond, called h. Bottom: h returns in four copies via byte shuffles, at column 0 (plus, at no cost by the rotation itself), 32 bits above it (minus), at column 2 (plus) and 32 bits above that (plus), following x^8 = 1 - z + x^2 + z x^2.">

*Figure 10.6. Once $`x^4a`$ is precomputed, the eight rows of a P-384 multiplication (sixteen multiply-adds when low and high halves are counted) span twelve columns, down from sixteen.*

The four columns past the register, labelled $h$ in the figure, must be folded. As $x^8\equiv1-z+x^2+zx^2$, this takes four copies of $h$. The copy for the term 1 is already in place, since a rotation of $a$, unlike a shift, returns the overflow at the bottom of the register. The other three are placed by byte permutations.

Here merging, folding, carrying and operand preprocessing cost more than the multiplications. A doubling written this way ([test kernel](../bench/ablations/vector/ifma384rows.py)) has 302 operations, of which only 142 are multiply-adds, and 124 of these multiply-adds act on limb products ([counts](arguments/vector-lanes/out/rows.txt)). Saving a reduction matters more than saving a multiplication. This [doubling](02-doubling.md#comparison-and-measurements) has eight multiplications and six reductions. A form with a seventh reduction needs 339 operations, and one with seven multiplications and six reductions needs 318.

At 256 bits the eight limbs need two registers: the even limbs go in one, the odd in the other. A multiplication then takes 31 cycles in test kernels, and each of four multiplications in parallel takes 20. Its latency is 52 cycles; for the four in parallel it is 83. The last part of the [routine for $[k]P$ on P-384 with IFMA](../code/small/gen/rows384.go) is a chain of this form, again with eight multiplications and six reductions per doubling.

### P-521 with limb windows

At 256 bits, P-521's eleven limbs in ring order take up three four-lane registers. A rotation then moves limbs across registers, and because $t^{11}=2$, any limb that wraps around has to be doubled. For a fixed key, OpenSSL's [Poly1305 for IFMA](https://github.com/openssl/openssl/blob/master/crypto/poly1305/asm/poly1305-x86_64.pl) deals with a similar problem by storing three rotated copies of the key's limbs in memory. When the factor varies, we lay out its limbs in sequence from 10 down to 0, followed by doubled copies of limbs 10 to 7. Four consecutive entries taken anywhere in this sequence make up a rotated copy whose wrapped limbs are already doubled. Such a run is a *limb window*, and one `valignq` extracts it from two registers.

<img src="../figures/10-windows.png" width="540" alt="Top: a row of fifteen cells, limbs 10 down to 0 in three registers A0, A1, A2, then limbs 10 to 7 doubled (2A0). Below: eleven limb windows of four neighbouring cells, each one step further right; two of them are the first two registers used unchanged, the last three reach into the doubled cells. Right of each limb window, the three broadcast limbs of b by which it is multiplied for the output registers C0, C1, C2; twelve of these 33 are doubled, since t11 = 2. The cost is 2 registers, 9 valignq, 1 addition, and 33 broadcast–window pairs giving 66 multiply-adds.">

*Figure 10.7. Eleven-limb multiplication at 256 bits: each of the eleven limb windows of $`a`$ is multiplied by three broadcast limbs of $`b`$, one per output register.*

When a whole window wraps, the factor 2 can be applied to the limb of $b$ (as in the figure), to the window, or to the sum of such products; the [routines for P-521 with IFMA](../code/small/gen/rows521.go) form that sum first and then double it. The last lane of the third output register, $`C_2`$, is not used. The 33 window-limb pairs each have a low and a high half and give 66 multiply-adds. Twelve limbs would fill the registers evenly at a cost of 72.

Carries run in bit order. Limb $i$ has exponent $f=7i \bmod 11$. A carry therefore goes from $f$ to $f+7\equiv f-4$, which in most cases is the same lane of the next register; the other four go from neighbouring lanes to the first register ([Lean](../proofs/NistP/Field/Lanes.lean)), so carry propagation for a whole element takes one permutation.

Three 512-bit registers hold two interleaved P-521 elements. This lets one 128-bit broadcast from memory load a limb of each without occupying a vector port. On Zen 5, ifma computes [doublings and long runs of column steps](../code/small/gen/chain521.go) in this form.

A squaring involves no broadcast. The terms of column 6 of a squaring pair limbs placed symmetrically about limb 3: limbs 2 and 4, 1 and 5, 0 and 6, and so on cyclically. As 11 is odd, every column index is $2h$ modulo 11 for one $h$. Following Granger and Moss ([2011/444](https://eprint.iacr.org/2011/444), eq. 4.2), column $2h$ equals $`x_h^2+2\sum_{d=1}^{5}x_{h+d}\,x_{h-d}`$, where indices are taken modulo 11 and a factor 2 appears wherever they wrap. If the four lanes hold four consecutive values of $h$, the limbs $`x_{h+d}`$ make up one limb window and the limbs $`x_{h-d}`$ make up another. A squaring thus comes to six window products for each of three registers, each product with a low and a high half: 36 multiply-adds. The columns emerge with a stride of two; six two-source permutations [put the limbs back in order](../code/small/gen/rows521.go). A chain of squarings, such as the one in a square root, can instead keep its state in the order in which it sums the columns and gather the factors from that order by permutations, but no code does so. Timed in test kernels against squarings on limb windows, dependent squarings with broadcast limbs take 1.17 times as long on Ice Lake, 1.19 times on Granite Rapids and 1.08 times on Zen 5, while on Zen 4 the two are not ranked ([vector.csv](../bench/ablations/results/ice-lake/vector.csv), rows `across`). Skipping the broadcasts matters on Granite Rapids, where [dense loads lower the clock](11-machine.md#granite-rapids).

<details><summary>58-bit words in AVX2, and halves of an element in adjacent lanes</summary>

For dependent multiplications, the [routine for $[k]P$ on P-521 with AVX2](../code/small/gen/split521.go) holds an element as the nine 58-bit words of chapter 9. Eight of the output words fill two registers of four. Splitting each word into 29-bit halves gives three sums of products per register (low halves, high halves and sums of halves), 54 vector multiplications in all. Nine `mulx` produce the ninth word. Columns of the sums of halves can overflow 64 bits. Reduced modulo $2^{64}$, however, the cross terms are still exact for factors of one and two units of $2^{58}+2^{35}$ ([Lean](../proofs/NistP/Field/Tables521.lean)). The routine's factors go up to three units, within bounds that its generator computes and [its own proof](#proofs) covers, and its squarings take differences of halves.

A square root is a chain of 519 (on P-384, roughly 380) dependent squarings of one or two values. An element of P-521 can be stored as 520 bits $a=A+2^{260}B$ together with a sign that squaring discards. Then $2a^2\equiv2A^2+B^2+4AB\cdot2^{260}$, where $A$ and $B$ each consist of five full limbs and lie in adjacent lanes. Over 519 such steps the factors 2 accumulate to $2^{260}$. Multiplying by $2^{261}$, itself a rotation, removes them ([Lean](../proofs/NistP/Field/Lanes.lean)). The form is for public data only. It can lose a carry, so the caller must check the root, as in [chapter 8](08-verification.md#fast-path-and-complete-path). A [test kernel](../bench/ablations/methods/roots.c) has the form, and it spends 60 multiply-adds on each step for two elements in 256 bits. In compiled C, two roots take 0.53 to 0.95 of the time of one root in general registers ([methods.csv](../bench/ablations/results/ice-lake/methods.csv) of each core, rows `two roots`). If all lanes are filled, the form is [no faster than one element per lane](../bench/ablations/verification/README.md#square-roots), so it is meant for one or two roots. The [further calls](../code/small/C.md#further-calls) compute roots by ordinary squarings, several at a time.

</details>

## One round across lanes

Every multiplication becomes more expensive when an element is spread over the lanes. If the doubling formula is built from rounds of independent multiplications, a chain of doublings can assign one whole element to each lane. The multiplications of a round are distributed over the lanes, and the field code is the one from the first half of this chapter. curve25519-dalek is a polished example of this approach for Edwards curves. The price is paid between rounds, when results must move from lane to lane one limb at a time. In the example below, 48 of the [450 operations](arguments/executed-counts/out/counts.txt) of a doubling are the moves and the subtractions that the moves carry out.

### A doubling in two rounds of four

As an example, here is how [ifma](../code/small/gen/ifmaloops.go) implements the [doubling in the slope plane](02-doubling.md#the-slope-plane) (the projective plane of $(\sigma:t:e)$ from chapter 2) for P-384, in the handler of the instruction TWICE. Its state consists of four field elements $(\sigma,\eta,t,H)$, one in each lane, and a doubling runs as two rounds of four multiplications. Two subtractions come before the first round, $w=H-\sigma$ and $e=w-t$, and a third, $F=G-u$, is placed between the rounds, where $G=\sigma e$ and $u=w^2$ are outputs of the first round.

Although these subtractions take operands from different lanes, no permutation is needed. The results of a round are written to memory. Broadcasting from memory replicates a limb from one lane across all four and ties up no vector port, even when it serves as the second operand of a subtraction. Which lanes an operation writes is then set by a mask. The listing traces one limb through a doubling, ordering the lanes as [Figure 2.4](02-doubling.md#the-doubling-formula) does. For the first round it builds the factors $(e,e,w,t)$ and $(e,\sigma,w,t)$, and for the second, two rows of this kind. Besides loading $t$ into $A$, the first line loads $H$. A dot denotes an untouched lane; the middle column shows what the register holds after the step.

```
A = (t, t, t, t),  (H, H, H, H)                        loads
A = (H − σ, H − σ, H − σ, ·)     = (w,  w, w, t)       1 operation
A = (w − t, w − t, ·,     ·)     = (e,  e, w, t)       1
B = A with σ in the second lane  = (e,  σ, w, t)       1
C = A·B                          = (e₂, G, u, t₂)      round 1
D = (G, G, G, G)                                       load
D = (·, G − u, G − u, G − u)     = (G,  F, F, F)       1
C = C with η in the second lane  = (e₂, η, u, t₂)      1
C = C with F in the third lane   = (e₂, η, F, t₂)      1
C·D                              = (σ', η', t', H')    round 2
```

The listing has six operations for each of the eight limbs. The last move could be done as a second subtraction, which would cost the same.

No carry is applied to the differences $w$, $e$ and $F$ before they are multiplied. Their size allows this: not counting its bias, no limb of a product exceeds $9/8$ units of $2^{48}$, and the 52-bit multiplier accepts inputs below sixteen units.

The minuends are biased at the end of the round that computes them, which makes the differences non-negative for almost no extra work: every limb of $G$ is raised by two units, and every limb of $H$ is raised by three, as both $\sigma$ and $t$ are subtracted from $H$. The carry-removing shift, `vpshrdq`, draws a per-lane constant in from its other operand, one addition handles the lowest limb, and the [initial values](#accumulator-initialization-and-biased-limbs) arrange for the total to be a multiple of $p$.

On entry to the loop, $H$ is instead raised by $4p$, which adds three to four units to each limb. This keeps the limbs of $F$ between 0 and roughly 3 units, the limbs of $w$ and $e$ between 0 and 5.25, and the sums formed in a Karatsuba multiplication no larger than 10.5. The ranges of $\sigma$, $\eta$, $t$ and $H$ are stated [in the generator](../code/small/gen/ifma384.go), which follows them through the loop. The proof of the handler has such ranges for each stage ([Lean](../proofs/NistP/Small/X86/Ifma384Arith.lean)). The IFMA code of curve25519-dalek, working on limbs of 51 bits, finds its headroom the other way round, summing uncarried products and carrying before the next round.

### Rounds in other backends

The IFMA backends of the C, Rust and Go implementations use this doubling on both curves and run it at 256 bits, with six operations per limb and no permutation. On P-521, the products $\sigma$, $\eta$, $e^2$ and $t^2$, which enter the vector of a later multiplication, leave their rounds with the [biases for the Toeplitz split](#unsigned-differences) already applied. The masked operation that copies $t$ or a difference into that vector adds its bias.

In these IFMA backends the column step distributes its 17 multiplications across five rounds, with three apiece in the first three and four apiece in the last two. Here permutations, besides broadcasts and masks, move results between lanes. Most sums of products are built at a round's end, on P-521 before the carry.

[ifma128](../code/small/gen/narrow.go) works in two lanes and makes the eight multiplications of a doubling in four pairs, two of them squarings, by letting $\eta$ take its factor $F$ one turn late. On Zen 5, ifma uses eight lanes. It gives each of [four elements of P-384](../code/small/gen/chain384.go) two lanes, with limbs $j$ and $j+4$ side by side, so that moves within a multiplication stay inside 128 bits, and multiplies by schoolbook. A doubling then has 334 operations; at 256 bits it has 450. On P-521 a doubling with [two interleaved elements](#p-521-with-limb-windows) has 403 operations, compared with 622.

In floating point, [offset limbs](#offset-limbs) must stay within narrow bands, and any sum that leaves its band must go through a full carry. A variant of the doubling is suited to such limbs. In it, round 2 evaluates $(t^2-F)F$ rather than $F^2$, and each of $t$, $w$ and $e$ is a difference of two products ([`plane-dbl-two-terms-5m3s`](../formulas/catalogue/doubling/plane-dbl-two-terms-5m3s.formula), or a form with [other signs](../formulas/catalogue/doubling/plane-dbl-signs-neg-5m3s.formula)). On Zen 5, ifma doubles P-384 this way at 512 bits. The [routine for $[k]P$ in floating point](../code/small/gen/open384.go) has signed limbs with room for a sum of three terms, and it evaluates $F^2$.

Coordinates can also be stored scaled by fixed factors, with the factors folded into the formulas. The [routine for $[k]P$ in SVE2](../code/small/gen/svetimes.go), for example, stores $3X$ in the state and $(3x,18y)$ in the table. The signs can be chosen so that a sum is a difference of two newly computed products, and such a difference can enter a multiplication without a carry.

### Formulas for rounds

Saving a multiplication does not help much when the work proceeds in rounds, because an empty slot does not make a round any shorter and squarings are cheap only in a round made up entirely of squarings. At 512 bits, three registers hold two elements of P-521, so a round has two multiplications. Even the [seven-multiplication doubling](02-doubling.md#seven-multiplications) occupies four rounds and leaves one slot unused. No more than two of those rounds can consist of squarings. A doubling with eight multiplications, [six of them squarings](02-doubling.md#doubling-in-vector-lanes), fills three rounds with squarings. The routine in SVE2 doubles P-384 by such a formula, in three rounds of two lanes, two of them squarings, beside a multiplication and a squaring in general registers.

Counted in [test kernels](arguments/alternatives-fields/README.md#vector-code), the seven-multiplication form, planned with one round of squarings, comprises 385 operations, 237 of them multiply-adds, while the 2M + 6S form comprises 363 operations, 180 of them multiply-adds. Two doublings that share seven full rounds save a round and still come to 371.5 operations each. Measured on Intel's cores, the three agree to within roughly 5% ([summary.csv](../bench/ablations/results/summary.csv), rows `family`). Nath and Sarkar ([2020/378](https://eprint.iacr.org/2020/378)) describe a comparable trade-off for Montgomery ladders.

Another possibility, which we have only counted, is to compute a general multiplication in two slots of a round of squarings. Place $a$ and $b$ in adjacent lanes, and take as second operand a copy of the first with those two lanes exchanged. In the schedule of a squaring, the limb pairs $`i<j`$ then feed $`a_ib_j`$ into one lane and $`b_ia_j`$ into the other. If the diagonal is counted once, the sum of the two lanes is $ab$, and at no point are the squares of $a$ and $b$ needed ([program](programs/triangle_round.py)). A round holding three squarings and one multiplication, round 1 of the slope plane for instance, leaves no slot free for this.

## NEON and SVE2

How much NEON gains depends on how fast the core's scalar multiplier is. It is slow on Neoverse N1 and fast on V1, V2 and N3. On these cores general-register arithmetic runs on [separate pipes](11-machine.md#other-cores), so multiplying in general registers and in NEON in parallel is faster than multiplying in NEON only, although doing so [does not help on Intel's cores](#measured-cost-per-multiplication). The table gives the cycles of a P-384 doubling in [test kernels](../bench/tuning/arm/README.md), each in its best form and order of instructions ([arm.csv](../bench/results/tuning/arm.csv)). The doubling has eight multiplications in every row except the last row on V1, V2 and N3, which has seven and [folds and carries in NEON](09-field-scalar.md#assistance-from-neon).

| P-384 doubling, multiplications in | N1 | V1 | V2 | N3 |
|---|---|---|---|---|
| NEON | 842 | 501 | 484 | 801 |
| NEON, two in general registers | 610 | 421 | 406 | 585 |
| general registers | 1,103 | 421 | 402 | 445 |

Compared with a doubling that puts two multiplications in general registers, a doubling done entirely in NEON lasts 1.38 times as long on N1, 1.19 times as long on V1 and V2, and 1.37 times as long on N3. With all multiplications in general registers it lasts 1.81 times as long on N1, the same on V1 and V2, and 0.76 times on N3. The rows for NEON are the best of 192 orders, and the last row is the best of three. This favours NEON by up to 9%. Lenngren splits the work in this way for X25519 (as given in [2022/1303](https://eprint.iacr.org/2022/1303), Algorithm 1).

### Products in NEON

Arm's NEON has a 32-bit multiplier in two lanes. One instruction, `smlal`, multiplies two pairs of signed limbs and accumulates the products into two 64-bit sums. One factor can come from a chosen lane, so there is nothing to pay for a broadcast.

For P-384, two elements fit next to each other, each held as 14 limbs of 28 bits. Signed limbs and one level of Karatsuba cut the multiply-adds for two multiplications from 196 to 147, the reduction excluded. The reduction proceeds [from both ends](09-field-scalar.md#reduction-for-p-384). In seven steps, Montgomery's method clears the low columns while the high columns are folded in parallel, so each element is held multiplied by $2^{196}$. With $x=2^{28}$, the two ends rest on $p+1=2^4x-2^{12}x^3-2^{16}x^4+2^{20}x^{13}$ and $x^{14}\equiv2^8-2^{12}x+2^{20}x^3+2^{24}x^4$ ([Lean](../proofs/NistP/Field/Lanes.lean); [program](arguments/vector-lanes/lanes.py) for the 147 above and the 108 below). The limbs of a factor must span less than $2^{31}$ if the Karatsuba differences are to fit in 32 bits. A column has room for 128 products of $2^{28}$ by $2^{28}$, and since the top limb is short it collects at most thirteen full limb products; the product of the bounds on two factors thus has to stay below $128/13$, in units of $2^{28}$. The test kernels above use [this form](../bench/tuning/arm/limbs28.py).

The C and Rust implementations instead use [eight limbs of 48 bits](#p-384-in-eight-48-bit-limbs), and cut each limb into two pieces of 24 bits when it becomes a factor ([generator](../code/small/gen/pairs384.go)). With one level of Karatsuba two multiplications take 192 multiply-adds. The benefit is that neighbouring columns join into words at the limb boundaries, the fold is the same as for the 48-bit limbs, and short sums are factors without a carry.

Sixteen limbs of 24 bits, packed four per register, can also represent a single element. General registers then handle the product of the upper halves, which is one of the three products of one Karatsuba level. Folding proceeds from the top downward, and byte lookups cut the sums into limbs ([test kernel](../bench/ablations/methods/arm384.c)). For a dependent multiplication on N1, this form takes 158 cycles, compared with 294 for six words in general registers and 307 for the [backend neon](#arm-backends-of-the-c-and-rust-implementations). For independent multiplications neon is faster, at 100 cycles each compared with 153. On V1 and V2 the form with sixteen limbs takes 1.10 to 1.12 times as long as six words ([methods.csv](../bench/ablations/results/neoverse-n1/methods.csv), gcc).

One P-521 element is divided at bit 261 between the two lanes. Its 18 limbs of 29 bits are grouped into nine pairs $`(a_i,a_{i+9})`$. Each pair stands for $`a_i+\theta a_{i+9}`$, with $\theta=2^{261}$ and $\theta^2=2$. To multiply by $\theta$, the lanes are exchanged and one of them is doubled. The 324 limb products are computed in 162 multiply-adds, and the [three-way Toeplitz split](09-field-scalar.md#toeplitz-multiplication-for-p-521) lowers that to 108 ([generator](../code/small/gen/neon521.go)). The carry centres the limbs on zero. Before a column is cut to its width, it gains $2^{28}$, half the range of a limb, and the limb loses this amount again. The even columns add it themselves, while the odd columns receive it through the carry from the column below. We borrow the pairs from Hamburg's Ed448 code ([libdecaf](https://sourceforge.net/projects/ed448goldilocks/)), and the 261-bit halves from [Seo et al.](https://doi.org/10.1007/978-3-319-30840-1_11)

### Columns summed twice in SVE2

SVE2 multiplies 64-bit lanes. For P-384 it can adopt the eight 48-bit limbs of IFMA in signed form, with two elements in the two lanes of 128 bits.

Two sums are formed for every column. `mla` computes the exact sum modulo $2^{64}$. `sqrdmlah` accumulates the rounded upper word of twice each product, which approximates the sum from the top once one factor is shifted up. The instruction saturates, so the ranges must keep every partial sum that it forms, in the order in which the terms are added, within a signed word. The carry is read off the approximation. Removing the carry's contribution leaves a remainder that is representable as a signed word, and the sum modulo $2^{64}$ recovers it exactly ([Lean](../proofs/NistP/Field/Lanes.lean) covers the approximation error without saturation and this final step, assuming the remainder is representable).

Both sums compete for the same hardware multipliers, which makes two levels of Karatsuba worth using and cuts the limb products from 64 to 36. The idea dates from Montgomery ([1996](https://www.mersenne.org/various/intfft.txt)), and Becker et al. ([2021/998](https://eprint.iacr.org/2021/998)) pair such products for single-word moduli. `fmla` on the limbs as doubles could instead form the approximate sum for public data, but none of the code here does this.

### Arm backends of the C and Rust implementations

The C and Rust implementations provide three backends for Arm (sve, neon and words), and all three divide the multiplications between vector and general registers. They pick sve on any core with SVE2, using 128 bits per register regardless of vector length ([generator](../code/small/gen/sve.go)). The table gives the time of ECDH in the C implementation, in microseconds and without routines ([small.csv](../bench/results/small.csv), run `builds`); each column starts with the entry that detection chooses.

| backend, P-384 / P-521 | N1 | V1 | V2 | N3 |
|---|---|---|---|---|
| sve | | | 72 / 101 | 79 / 121 |
| words / neon, with words in general registers | | 92 / 132 | 85 / 119 | 98 / 144 |
| neon, with short limbs in general registers | 168 / 205 | 128 / 161 | 116 / 146 | 120 / 152 |

In sve, P-384 works with the eight limbs and the 36 limb products above (30 in a squaring). P-521 reuses the two sums, on nine signed limbs of 58 bits with the [three-way Toeplitz split](09-field-scalar.md#toeplitz-multiplication-for-p-521): 54 limb products, 45 when squaring ([generator](../code/small/gen/sve521.go)). Because `madd` and `smulh` produce [the same two sums](../code/small/gen/twosums.go) in general registers without a carry flag, one description covers both sides. `smulh` rounds down, erring by less than one unit per term.

Three multiplications execute concurrently, two in the lanes and one in general registers. They are drawn from one instruction of the [bytecode program that the C and Rust implementations run](A-lifting.md#the-c-and-rust-implementations) or from those after it, provided no factor is the result of another. A doubling in the slope plane is a single handler that puts four multiplications in the lanes and another four in general registers, and a column step takes [six rounds of up to three](../code/small/gen/svestep.go) multiplications. On V2 a [routine](../code/small/gen/svetimes.go) computes $[k]P$ on P-384 with the same products, and ECDH takes 62 µs.

Without SVE2, the split depends on the core. Some cores report DIT, the mode under which Arm lists instructions as data-independent in time, and the code [takes that as a sign](../code/small/MACHINE.md#backends) of a fast scalar multiplier. On these, general registers mostly multiply whole words. On the others, such as N1, products of words are slow, and general registers multiply the short limbs of the NEON format.

For P-521, neon has the limb pairs and the three-way split [above](#products-in-neon). In its doubling in the slope plane, five multiplications run in NEON alongside three in general registers, done [on words](../code/small/gen/twice521.go) or, as squarings, [on limbs](../code/small/gen/limbs521.go); products are subtracted in column form before the carry. The column step squares on limbs in general registers on every core. Other multiplications are done three at a time where an instruction has as many, with one of them in general registers. With DIT, squarings and what is left over are handled in pairs, and the second of each pair is done by schoolbook multiplication on nine words. Switching from words to short limbs makes ECDH take 1.22 times as long on V1, 1.43 times as long on Apple's M2 and 1.09 times as long on the M4, and 1.08 and 1.14 on their efficiency cores, which report the bit too (virtual machines; run `mac`, without routines).

For P-384 on cores with DIT, [words](09-field-scalar.md#c-and-rust-implementations) represents each element as six words. Where four multiplications are independent, [two of them go to NEON](../code/small/gen/four384.go) and are cut into pieces of 24 bits on the way. The data stored in the NEON lanes is spread across two words, which keeps a short value from looking like an address to [a data-dependent prefetcher](13-constant-time.md#data-dependent-prefetchers). On the other cores, neon represents elements as 48-bit limbs, with two multiplications in the lanes beside one [on pieces in general registers](../code/small/gen/limbs384.go). Both double in the slope plane on 48-bit limbs, as sve does, with four multiplications on each side. Such limbs can look like addresses, but every point that this handler doubles is public.

### Arm backends of the Go implementation

The Go implementation uses the same layout for SVE2 as for NEON, with nine limbs of 58 bits or eight of 48 and two elements sharing each register ([trios_arm64.go](../go/trios_arm64.go)). SVE2 multiplies them as above, using two sums. Without SVE2, NEON [splits each limb into halves](../go/_asm/arm64/halves.go) of 29 or 24 bits, and two multiplications call for 216 multiply-adds on P-521 and 192 on P-384. One or two additional multiplications run in general registers, making a doubling two rounds of four and a column step [six rounds of three](../go/_asm/arm64/rounds.go). Because a limb of 48 bits can be shaped like an address, P-384 stays in general registers on Apple's cores and where the system names neither SVE nor who made the core.

## Alternatives

An operation count ranks forms only for the techniques that it includes. One level of Karatsuba on P-521 saves 24 of 307 operations if its merges are done by shift and addition; without accumulator initialization and biased limbs, the saving is no more than three ([count](arguments/vector-lanes/README.md#karatsuba-without-its-two-devices)). The entry marked as an estimate comes from a [manual count](arguments/vector-lanes/README.md#estimates-for-p-384-with-one-element-in-a-512-bit-register).

| idea | disadvantage | when it might be preferable |
|---|---|---|
| symmetric multiplication using IFMA, after Granger and Scott ([2014/852](https://eprint.iacr.org/2014/852)) | 66 limb products, though with 110 biased differences | separate ports serve the additions |
| P-384 in radix $2^{52}$ | merges are avoided, but exact carries appear, and so do folds that are not aligned to bytes; [slower](#p-384-in-eight-48-bit-limbs) in [test kernels](../bench/ablations/vector/README.md) | $p$ has terms whose exponents are all multiples of 52 |
| IFMA folds for P-384, Montgomery or two-ended | more operations in the Montgomery forms ([212 instead of 203, and with Karatsuba 219 instead of 190](../bench/ablations/results/ice-lake/vector-kernels.csv)); four Montgomery steps alongside the fold time within about 5% of it, except at 512 bits on Intel's cores, where they are 8 to 9% slower (the kernels are those of the row above, each in its best form) | the prime is of no special form ([2026/393](https://eprint.iacr.org/2026/393)) |
| residues, or a number system with $\gamma^8=2$, for P-384 | estimated at 320 operations per doubling with residues and 368 with the number system, before channels are reduced or limbs are merged and carried; the doubling in one register has 302 in all | again, a prime of no special form |
| twelve limbs spread over the lanes, for P-521 | [72 multiply-adds among 102 to 106 operations](arguments/alternatives-fields/out/vector.csv) for two elements in 512 bits; eleven limbs have 66 among 94 | even filling of the registers is required, as with two halves of six limbs in floating point |
| a floating-point transform, with rounding (see below) | elements double in length | a few transforms serve many multiplications |
| leaving out part of a P-384 reduction | in the doubling, every reduced value is a factor or a term of one, and uncarried limbs exceed 52 bits | the value feeds nothing but additions |
| carrying via memory (a store, a reload at an offset of one byte, then $\mathrm{hi}(\cdot,2^8)$ for limbs of 52 bits or $\mathrm{hi}(\cdot,2^{12})$ for 48) | [store-to-load forwarding](11-machine.md#instruction-scheduling) does not work, and the reload is left waiting | a large number of multiplications are in flight |
| limbs of 24 bits, an exact FMA computing each product | four times as many products at a quarter of the cost each, but twice as many limbs to add and carry | the floating-point format is a few bits wider |
| FMA in the role of a second IFMA unit | IFMA runs on both ports of these servers | a core offers one IFMA port together with an extra FMA port |

The floating-point transform represents an element by 24 digits of 21 or 22 bits, small enough for every column to fit in a double-precision number. The ring $t^{24}=2$ does not split over the integers but does over the reals, into two real and three complex rings of degree 3, since $t^3$ is a root of $y^8-2$ ([Lean](../proofs/NistP/Field/Lanes.lean)). The construction is Crandall and Fagin's weighted transform on a very small scale.

Its results are inexact; rounding recovers them if the error stays below 1/2, as it does on the inputs tested; no bound is proved. A [program](arguments/rounded-transform/transform.py) uses 415 operations when both operands are new and 303 when the matrix entries of one operand are stored, while the exact multiplication needs [406](#chained-columns). An element spans 24 registers, up from 11, doubling what sums, table lookups and clearing cost.

## Implementation

The C, Rust and Go implementations store elements in one format per backend and curve. In C and Rust, some handlers and the routines work internally with other formats and lane assignments.

### C, Rust and Go implementations

In the table for the C and Rust implementations, the number following a format gives how many limb products one multiplication needs.

| backend | P-384 | P-521 |
|---|---|---|
| ifma, ifma128 | [8 × 48, one Karatsuba level merged with the fold](../code/small/gen/ifma384.go): 48 | [eleven limbs in ring order, two Toeplitz levels](../code/small/gen/ifma521.go): 75 |
| avx2 | [16 × 24, two Karatsuba levels](../code/small/gen/avx2384.go): 144 | [18 × 29, three-way and Toeplitz split](../code/small/gen/avx2521.go): 162 |
| neon | [8 × 48 in pieces of 24, one Karatsuba level](../code/small/gen/pairs384.go): 192 | [18 × 29 in pairs, three-way split](../code/small/gen/neon521.go): 216 |
| words | [six words](../code/small/gen/words384.go): 36; [in lanes](../code/small/gen/four384.go) as neon | not used |
| sve | [8 × 48, two Karatsuba levels](../code/small/gen/sve384.go): 36 | [9 × 58, three-way split](../code/small/gen/sve521.go): 54 |

On x86-64, ifma and avx2 pack four elements into 256 bits, which serves independent points and rounds of four multiplications alike. Each has one multiplication per curve and two loops that call it. One loop runs consecutive doublings in the slope plane, and the other runs column steps. Squarings in the loops and on P-384 are done by that same multiplication. In C and Rust the instruction for squarings has dedicated code on P-521 ([66](../code/small/gen/ifmasquare.go) and 126 limb products), and ifma128 squares with dedicated code throughout. The next table gives the vector operations that these parts [execute](arguments/executed-counts/out/counts.txt), with the multiplications or multiply-adds among them in parentheses. On Ice Lake the port bound is a third of each total, which for a multiplication is 17 and 24 cycles per element in ifma and 48 and 50 in avx2.

| | ifma, P-384 | ifma, P-521 | avx2, P-384 | avx2, P-521 |
|---|---|---|---|---|
| four multiplications | 201 (98) | 289 (150) | 576 (144) | 597 (162) |
| doubling, two rounds | 450 (196) | 622 (300) | 1,232 (288) | 1,384 (324) |
| column step, five rounds | 1,229 (490) | 1,728 (750) | 3,544 (720) | 3,819 (810) |

Working on two elements at a time, ifma128 has the same multiplications, 808 and 1,018 operations in a doubling, and 1,973 and 2,700 in a column step.

In [ifma](../code/small/gen/ifma.go), the shared body receives its factors in registers and reads its initial values from a table named by the caller. For P-521 it returns columns, leaving each caller to add its sums and carries. A 512-bit-wide copy handles runs of eight elements [on some cores](../code/small/MACHINE.md#settings-by-core), and on Zen 5 the two loops have [their own forms](#rounds-in-other-backends) at that width.

The generator of the shared assembly follows limb ranges through the multiplications, sums and loops of [ifma](../code/small/gen/graph.go), the multiplications and sums of [avx2](../code/small/gen/follow.go), the routines with IFMA, with AVX2 and in floating point, and the scheduled handlers [on Arm](../code/small/gen/twosums.go). It stops if a value that has to fit its word might not, or if a factor might exceed the multiplier's width. Its tests follow the ranges through the text of neon and sve. The products across lanes in AVX2 are bounded by a formula and tested at the ends of their ranges, and a few ranges are argued in comments ([details](../code/small/gen/README.md#ranges-of-limbs)).

The Go implementation's x86-64 code comes from [a separate generator](../go/ASSEMBLY.md#generators). It has the same limbs and splits, except that its AVX2 code for P-521 uses [twenty limbs](#twenty-26-bit-limbs). It has no `mulx` backend, and it also uses AVX2 on Intel's cores that have it and lack AVX-512 IFMA ([backends by processor](../code/small/README.md#backends)).

### Routines

A routine runs a whole $[k]G$ or $[k]P$ on [the kinds of core](../code/small/MACHINE.md#routines) where it was measured to be faster than the bytecode programs. The table covers the routines that multiply in vector registers. In the table, "lanes" stands for work on independent elements or on rounds, and "chain" stands for the dependent doublings and additions that end the routine.

| routine | lanes | chain |
|---|---|---|
| [$[k]G$, P-384, IFMA](../code/small/gen/comb384.go) | [four elements](../code/small/gen/lanes.go), 8 × 48 | rounds of four |
| [$[k]P$, P-384, IFMA](../code/small/gen/split384.go) | slope plane in rounds of four, then [four columns](../code/small/gen/columns384.go) | [one element in two registers](../code/small/gen/rows384.go) |
| [$[k]G$](../code/small/gen/comb521.go) and [$[k]P$](../code/small/gen/paired521.go), P-521, IFMA | four elements, eleven limbs, two levels | [limb windows, three registers](../code/small/gen/rows521.go) |
| [$[k]G$, P-521, IFMA, Zen 5](../code/small/gen/wide521.go) | eight elements in 512 bits | column steps on [two interleaved elements](../code/small/gen/chain521.go) |
| [$[k]P$, P-521, AVX2](../code/small/gen/times521.go) | [four elements](../code/small/gen/windows521.go), 18 × 29 | [58-bit words in halves](../code/small/gen/split521.go) |
| [$[k]G$ and $[k]P$, P-384, floating point](../code/small/gen/open384.go), public data only | [four elements](../code/small/gen/doubles.go), 8 × 48 | [rounds of four](../code/small/gen/rounds384.go) |
| [$[k]P$, P-384, SVE2](../code/small/gen/svetimes.go) | [table](../code/small/gen/svetable.go), three products at a time | pairs, 8 × 48, beside general registers |
| [$[k]G$, P-384, AArch64](../code/small/gen/a64comb384.go) | pairs in NEON beside words in general registers | the same |

With IFMA, the steps on independent elements have their own multiplications, such as squarings and $ab+cd$ in one set of sums, and steps with the same instructions share one text. The other routines multiply in general registers ([chapter 9](09-field-scalar.md#routines)). The choice of routine and of width for a core depends on the clock, the instruction decoder and the SMT sibling thread, which are the subject of [chapter 11](11-machine.md).

### Proofs

The identities and bounds marked Lean are theorems about integers and a model of rounding, using no axioms other than the standard ones. Their statements appear in [the list of theorems on fields](../proofs/theorems/Field.md), while the table sorts the files by topic.

| topic | files |
|---|---|
| IFMA columns, merges and operand bounds | [Ifma](../proofs/NistP/Field/Ifma.lean), [Operands](../proofs/NistP/Field/Operands.lean), [Variants](../proofs/NistP/Field/Variants.lean), [Edges](../proofs/NistP/Field/Edges.lean) |
| biased limbs and constants | [Carry](../proofs/NistP/Field/Carry.lean), [FmaMore](../proofs/NistP/Field/FmaMore.lean), [Tables521](../proofs/NistP/Field/Tables521.lean), [Reduce384](../proofs/NistP/Field/Reduce384.lean) |
| split multiplications, limb windows, their counts and bounds | [Products](../proofs/NistP/Field/Products.lean), [Towers](../proofs/NistP/Field/Towers.lean), [Tables521](../proofs/NistP/Field/Tables521.lean), [Counts](../proofs/NistP/Field/Counts.lean), [Bounds](../proofs/NistP/Field/Bounds.lean) |
| the fold of P-384 on 48-bit limbs | [Reduce384Limbs](../proofs/NistP/Field/Reduce384Limbs.lean) |
| ten limbs | [TenLimbs](../proofs/NistP/Field/TenLimbs.lean), [Variants](../proofs/NistP/Field/Variants.lean), [Edges](../proofs/NistP/Field/Edges.lean) |
| splits in floating point | [Fma](../proofs/NistP/Field/Fma.lean), [Binary64](../proofs/NistP/Field/Binary64.lean) |
| whole multiplications in floating point | [FmaKernel](../proofs/NistP/Field/FmaKernel.lean), [FmaSym](../proofs/NistP/Field/FmaSym.lean), [FmaToep](../proofs/NistP/Field/FmaToep.lean), [FmaToep4](../proofs/NistP/Field/FmaToep4.lean), [FmaRange](../proofs/NistP/Field/FmaRange.lean), [Fma384](../proofs/NistP/Field/Fma384.lean), [Edges](../proofs/NistP/Field/Edges.lean) |
| lanes, chained columns and Arm | [Lanes](../proofs/NistP/Field/Lanes.lean) |

Rounding in these theorems has no exponent limits. *Every rounding mode* means any rounding that leaves a representable number unchanged and maps any other number to one of its two representable neighbours. Lean shows that rounding to nearest even and rounding toward zero have this property. In round-to-nearest-even mode this rounding agrees with [the processor model](../proofs/README.md#the-processor-models) for a fused multiply-add whose exact result is zero or has magnitude between $2^{-1022}$ and $2^{1023}$. It also agrees for multiples of a power of two scaled into that range. Theorems about whole multiplications in floating point assume that the factors have exact limbs. Those on P-521 treat the schoolbook form, the symmetric form and two arrangements of the two-level Toeplitz split, one of which is the arrangement in [a test kernel](../bench/ablations/methods/doubles521.c), and they extend to the processor model's rounding. Those on P-384 cover the schoolbook form under every rounding mode, with either two constants or one pair of offsets.

The theorems about the vector code itself are relative to our models of the processors. If the comb tables of points (those of $G$, and in ECDH those of the peer's point) are correct, [the operations on secrets of the C and Rust implementations](../proofs/NistP/Small/README.md) (key generation, ECDH, signing) return the correct result unless a key or nonce is out of range or $r$ or $s$ is zero, in which case they refuse. Lean proofs establish this for the shared assembly that runs the [bytecode program](A-lifting.md#the-c-and-rust-implementations) handling the secret, in ifma ([P-521](../proofs/NistP/Small/X86/SecretIfma521.lean), [P-384](../proofs/NistP/Small/X86/SecretIfma384.lean)), ifma128 ([P-521](../proofs/NistP/Small/X86/SecretIfma128521.lean), [P-384](../proofs/NistP/Small/X86/SecretIfma128384.lean)), avx2 ([P-521](../proofs/NistP/Small/X86/SecretAvx2521.lean), [P-384](../proofs/NistP/Small/X86/SecretAvx2384.lean)), neon ([P-521](../proofs/NistP/Small/A64/Main521.lean), [P-384](../proofs/NistP/Small/A64/Main384.lean)), words ([P-384](../proofs/NistP/Small/A64/Main384w.lean)) and sve ([P-521](../proofs/NistP/Small/A64/Main521s.lean), [P-384](../proofs/NistP/Small/A64/Main384s.lean)). The result also holds for the calls that go through routines, each of which is [proved to return the multiple](../proofs/NistP/Routines/README.md) for scalars from 1 to $n-1$. The two floating-point routines, called with MXCSR at 0x1fbf (rounding to nearest, exceptions masked), also encounter only zeros and normal numbers ([Lean](../proofs/NistP/Routines/Doubles/Main.lean)). Proofs on a disassembly of the linked bytes show that the Go implementation's assembly routines for IFMA, AVX2, NEON and SVE2 return the specified residues and limb ranges within the same models, for the arguments and conditions that the theorems list ([Lean](../proofs/NistP/GoSmall/Asm/README.md#theorems)).

The claims and their assumptions are stated in SOUNDNESS.md for [the C and Rust implementations](../SOUNDNESS.md#c-and-rust-implementations) and [the Go implementation](../SOUNDNESS.md#go-implementation). In the C implementation, the C that surrounds the assembly is proved in [listed cases](../SOUNDNESS.md#limits-for-the-c-and-rust-implementations) or with a *stand-in*, a function that takes the place of a call of the assembly and has the properties proved of that call. The test kernels have tests but no proofs.
