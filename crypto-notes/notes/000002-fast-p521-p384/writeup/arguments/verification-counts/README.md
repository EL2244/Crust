# Operation counts for verification

These counts of field multiplications support what [chapter 8](../../08-verification.md) and [appendix C](../../C-dead-ends.md) of [this note](../../../README.md) say about recodings, triplings, batch methods and slow paths in signature verification on P-384 and P-521. Methods are run on integers or on discrete logarithms, their sums are checked, and their operations are priced at the [costs](#costs) given below. The calls of our [C implementation](../../../code/small/C.md) are counted as its portable backend executes them. `sh run.sh`, which needs a C compiler, writes `out/` from fixed seeds.

| program | output | what it counts |
|---|---|---|
| [recoder.py](recoder.py) | [recoder.txt](out/recoder.txt) | a recoder in sliding windows that writes a [list of steps](../../08-verification.md#fast-path-and-complete-path), the check of the list and the chain that runs it; three planted faults, each caught by one part of the check alone |
| [chains.py](chains.py) | [chains.txt](out/chains.txt) | on a chain of doublings: windows from the top; fractional windows; common positions for the halves of the scalar of $G$; digits of $G$ placed at occupied columns (positions at which another scalar has a digit), with [half-size scalars](../../08-verification.md#half-size-scalars) and in ECDSA with full-length scalars |
| [triplings.py](triplings.py) | [triplings.txt](out/triplings.txt) | a joint chain in bases 2 and 3, with the chain of doublings for comparison |
| [batches.py](batches.py) | [batches.txt](out/batches.txt) | [five ways](#batches) to sum a [batch](../../08-verification.md#batch-verification) |
| [paths.py](paths.py) | [paths.txt](out/paths.txt) | the calls for verification on ordinary inputs and on [slow ones](#slow-paths) |

[counted.py](counted.py) calls [counted.c](counted.c), which counts what the [bytecode programs](../../../code/small/MACHINE.md) execute.

## Costs

Costs are given in field multiplications, with squarings counted as multiplications, and are taken from the [formula catalogue](../../../formulas/README.md) if it contains the formula.

| operation | cost |
|---|---|
| doubling | 8 on P-384 and 7 on P-521 (on which [the further sums of the shorter form](../../02-doubling.md#seven-multiplications) are cheap); the code uses 8 on both curves |
| tripling | 14 |
| addition on the chain | 11 |
| affine sum that shares an inversion | 6 |
| sum and difference | 9 |
| affine doubling | 7 |
| square root | 394 on P-384, 519 on P-521 |
| table of 20 points for joint digits | 139 plus its two roots |
| inversion | 78 |

The cost of an inversion is within [the range for scalar code](../../03-addition.md#levels-with-an-inversion). batches.txt also repeats its comparisons with inversion costs of 60, 100 and 200, the last of which is a cost in vector code. In batches a lattice reduction counts as one more inversion, since in scalar code the reduction takes about as long as an inversion ([stages of a claim](../../../bench/ablations/results/ice-lake/further.csv), [inversion](../../../bench/ablations/results/ice-lake/programs.csv)). Elsewhere the reduction is not counted, and neither are recoding and the moving of points. Leaving out the moving of points favours affine sums, which load and store both operands.

## Positions of digits

$G'=[2^h]G$ is a second fixed point with a separate table. The scalar of $G$ is split at bit $h$, at about half its length, and the high half multiplies $G'$. As in chapter 8, the positions determine the digits. "Cheapest" positions are found by a dynamic program over all positions at which the digits are compatible with the table. They bound the savings of any rule for choosing positions. Positions chosen jointly for $G$ and $G'$ are counted but not summed back.

## Batches

All keys are distinct, and roots and hashes are left out.

| method | accumulators | additions per signature off the last chain, P-384 / P-521 | columns of the last chain |
|---|---|---|---|
| signed sums of seven points, as in `fastp_check_claims` | one per bit position, a band of 96 or 88 at a time | 103 / 120 in a group of 83 | 384 / 528 per group |
| signed sums of eight points, with weights shifted apart as in the [example scheme](../../../examples/schnorr/SPEC.md) ([model in Lean](../../../proofs/NistP/Protocol/BatchApi.lean)) | one per bit position | 104 / 120 in a call of 24 or 32 | 390 / 521 |
| sixteen odd multiples of each point | one for five positions | 135 / 163, or 143 / 171 with tables around centres | 78 / 105 |
| weights from the lattice of each challenge, joint digits of three bits | one for three positions | 128 / 151 | 86 / 109 |
| buckets (Pippenger) | all in memory | 113 / 144 at 64 signatures, 69 / 87 at 1,024 | the windows |

The additions in the table are counted as follows on P-384. For seven points, a group of 83 has 24 tables of $14+6+64$ additions, 11 rows of 384 for $G$ and the keys after the first row, and 12 rows of 192 for the points $R$, which gives $(24\cdot84+11\cdot384+12\cdot192)/83=103$. For eight points, $(6\cdot156+4\cdot390)/24=104$. Five-bit columns take $77+26+2\cdot16=135$, for the digits of the key, for the digits of the weight and for two tables made by repeated addition. Tables around centres take more additions, but in five levels instead of sixteen, and so need fewer inversions. The comparisons below use the cheaper of the two, which, up to 32 signatures, means the tables around centres.

At 64 signatures the multiplications per signature on P-384 and on P-521 are 894 and 1,052 with seven points, 709 and 834 with eight points, and 766 and 970 with buckets. The code uses a plan with seven points that fits the memory of the bytecode interpreter, and fitting that memory makes the plan more expensive:

- It inverts once for each band, which means 1.2 times per signature on P-384 and 1.5 times on P-521. Eight points need 0.4 inversions per signature on P-384 and 0.3 on P-521.
- It makes each of its entries as a single sum, at a cost of 6, whereas pairs of sums and differences cost 4.5 each.
- Its weights span two bands, and no two groups share a last chain.
- Its count includes the test that the points lie on the curve, which costs about 11 per signature.
- Its column step takes 17, whereas the other methods double and add.

For small batches, the last chain determines the comparison. The table shows at which numbers of signatures a method is cheaper. In the code, the cost per signature jumps where a table of seven points begins.

| method | cheaper than eight points | cheaper than the code |
|---|---|---|
| five-bit columns | up to 11 to 14 | at most sizes up to about 16, or up to 24 to 31 if five rows share an inversion |
| joint digits | up to 14 to 21 | at most sizes up to 30 or beyond |
| buckets | for most sizes up to 10, and again from 128 on P-384 and from 192 on P-521 | for most sizes from 21 on P-384 and from 42 on P-521, and for all sizes tried from 42 on P-384 and from 56 on P-521 |

Pricing an inversion at 60 to 100 moves the bounds relative to eight points by a few signatures, and the bounds relative to the code by up to two tables of seven.

Weights $w$ that shorten $wc$, where $c$ is the challenge (the hash of $R$, $A$ and the message), together with $ws$, the coefficient of $G$, lie in a lattice of dimension three and determinant $n^2$. A set of $2^{128}$ such weights calls for entries of $(2\log_2n+128)/3$ bits, 390 on P-521, while two dimensions get by with $(\log_2n+128)/2$, about 325.

## Slow paths

The counts are for the portable backend, which has no [routines](../../../code/small/MACHINE.md#routines). If routines run, an [inconclusive](../../08-verification.md#fast-path-and-complete-path) call has spent their time before these counts begin.

A [vanishing sum](../verification-cases/README.md#slow-inputs) sends `fastp_verify` through its complete path, which costs 1.35 times the multiplications of an ordinary call. The longest path, at 1.6 times, needs both a collision in the comb and $[k_1]G=[k_2]A$; paths.py finds a valid signature of this kind under a key made for it. The same signature is the slowest input known for [stored multiples](../../08-verification.md#a-precomputed-multiple-of-the-key): it costs 2.8 times an ordinary call with 2 points, 3.1 times with 3 points and 4.6 to 4.8 times with 6 points. With odd $y$, it is also the slowest input known for a [guessed parity](../../08-verification.md#half-size-scalars-for-ecdsa), at 2.6 times. After [per-key tables](../../08-verification.md#per-key-tables) the vanishing sum costs 1.5 ordinary calls without tables. The sum over all paths is 1.8, and we have no input that takes all of them.
