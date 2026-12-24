# Range checks only on the accumulator: code

These programs give the timings, sizes and prices in Sections E to G of [lattice commitments to sets, with range checks only on the accumulator](../../../notes/recursion/accumulator-only-ranging.md). That page defines the terms: pages, slots, pending commitments and ties in Sections C.2 and C.3, and the seal in Section D. The C and C++ programs need x86-64 with AVX-512 and carry-less multiplication, and `seal.c` also needs IFMA, VBMI and GMP.

## The fold

`fold/` is a prototype of the fold of Section C, over $\mathbb{Z}[X]/(X^{162}+X^{81}+1)$ with $q=2^{36}-347$. It has a prover, a Fiat–Shamir verifier and a decider, and takes its arithmetic from [shared/ring-fold](../../shared/ring-fold). From `fold/`, run:

    sh build.sh && ./fold    # 42 columns with three named sets: timings, then tampering tests
    TIMING=1 ./fold          # timings only
    ./product_tree           # times products of set polynomials, on the file of sets that ./fold writes
    sh tamper.sh             # builds four variants and prints the lines stored in tamper.out

Environment variables read by `build.sh` set the shape of a step.

| Variable | Default | Meaning |
| --- | --- | --- |
| `MODE` | 2 | 0 evaluates each named set at a point. 1 takes a union or difference of the children's pending commitments, or an explicit list, and leaves the output pending (the code's output calls this a handle); it needs `NSET=2`. 2 checks a union of named sets with all three folded; it needs `NSET=3`. |
| `NSET` | 3 | The number of slots: 0, 2 or 3. |
| `LIMB` | 1 | The number of limbs in the commitment's floating-point FFT. Two limbs are exact on every valid column, and one only on typical columns ([the bound](../../shared/ring-fold/README.md#rounding-in-the-commitment)). |
| `NFQ`, `NKB` | 3, 17 | The numbers of fresh range-checked columns and of binary columns. |

Each build has one shape and one format. Chains of steps start from base instances (T1). The verifier enforces T2, T3, T4 and T7 for its shape, and hashes the identifier, the children's whole instances and the statement before the first challenge (T5). It and the decider refuse values that are not reduced. The decider checks the import log against the honest names of the test lists. There is no partition, forward or repeat-free bit. The binary columns hold random bits, and one random linear claim on them stands for $\Pi$. So a name's chain ends at its first stage, under one ring row of $A$, and the verifier receives that stage and hashes it with Keccak. Sets use the page's base-13 format, and pages hold base-8 digits. The matrix $A$ is expanded from a fixed label, and test data come from a fixed seed.

### Reading tamper.out

Each test changes one thing and runs a step. Its verdict is 3 if the verifier and the decider both accept, 2 if only the verifier does, 1 if only the decider does, and 0 if neither does. So anything but 3 is a rejection. The decider's verdict includes its check of the import log.

| Test | What is changed |
| --- | --- |
| `a1` | A digit of a child's accumulator leaves its range, and the next digit compensates. |
| `a2` | A cell of a fresh range-checked column leaves its range. |
| `a2+trueV` | The same, with the true evaluation of that column. |
| `a3` | A digit of a quotient by the ring's modulus. |
| `a4` | The claimed evaluation of the binary columns. |
| `a5`, `yS` | The value $y_i$ of a digit column; of a set's column. |
| `a6`, `a9` | The evaluation $V_i$ of a binary column; of a set's column. |
| `a7` | A set's value at $\zeta$. |
| `a8` | The commitment of a set's column. |
| `z+1`, `z+2` | A cell of a child's accumulator rises by 1; by 2. |
| `v`, `v2` | One of a child's two final sumcheck values. |
| `rhs`, `dv` | One of a child's two values $`\tau_{\gamma}`$. |
| `ys` | A child's $`y^{*}`$. |
| `G`, `C`, `D` | A cell of a child's page; a commitment in it, with the page recommitted; the page's commitment. |
| `D+trueC`, `+lie` | A child's page commitment, while the step keeps the true one; the same, with the $`\tau_{\gamma}`$ that the verifier expects. |
| `v@12`, `v@end`, `+v2` | A child's final value, with the prover fitting its messages to the false claim for 12 rounds; for all; and solving the final check. |
| `ys@5`, `ys@end` | The same over $F$. |
| `otherRoot` | The final value $v$ becomes $1-v$, which has the same $\mathrm{Rng}$. |
| `pageOfOtherV`, `+unreduced`, `pageOfOtherC+unreduced` | A page holds another value than the decider is given; the decider is given a value above $q$ with the page's low bits. |
| `unreducedK`, `unreducedF` | A message is sent in an unreduced form. |
| `zOutOfRange` | A binary column has large cells, so that no accumulator is in range. |
| `nameOfOtherSet` | A name's chain starts from the digits of another set's commitment. |
| `wrongLink` | The first stage of a name has another set's output. |
| `copyDigitOutOfRange` | A digit in a name's chain leaves its range, and the next digit compensates. |
| `citesOtherName`, `+lie` | The statement cites another set's name for a slot; the same, with that set's chain and a $`\tau_{\gamma}`$ that fits it. |
| `importWrongSize`, `importUnknown`, `childImportUnknown` | An import has a false size; is the name of no list; a child's import is. |
| `sizeAboveN` | A set's stated size exceeds $n$. |
| `outputWrongSize` | A union's output has a false size. |
| `falseEval`, `falseEvalAtZero` | The stated values of the evaluations; one at the point 0. |
| `wrongO`, `wrongO+lie` | One element of a union's output; the same, with the value at $\zeta$ that the true union would have. |
| `inputValue` | The claim on a child's pending commitment. |
| `swapInput`, `swapInput+trueInputClaim` | A slot holds another set than the one it links; the same, with the child's claim changed to fit. |
| `wrongOut@producer`, `@consumer` | A pending output is the wrong set. The verdicts are those of the step that makes it and of the step that links it. |
| `wrongOut+trueClaim`, `+rightTables` | The same, with the claim that the wrong set meets; with the prover's tables of the right set. |
| `outCommitment` | The commitment of a pending output. |
| `wrongQuot`, `wrongQuot'`, `quotOfSmaller` | The output of a difference, in either order; a difference with the larger set removed. |
| `listNotEncoded`, `listLimbTooLong` | A List record holds a value outside the image of $\iota$. |
| `unknownRecord`, `linkFlag2` | The statement names no record; has a link flag of 2. |
| `linkDead`, `inputNotLinked` | An input of a union links a dead source; is not linked. |
| `dropQuotient`, `dropUnion` | A child's pending quotient is dropped; a pending union is, which rule T4 allows. |
| `wrongList` | The output of a List record is another set. |
| `pageDigitOutOfRangeSameValue` | A digit of a child's page leaves its range, and the next digit compensates. This is accepted by design, since pages are read only modulo $q$. |
| `honest` | Nothing. |

The line `hashed` changes the first and the last byte of each field of a child's instance, of the statement, and of the messages of phases 0, 1 and 3, and counts the changes that move the folding challenges.

## The seal

`seal/seal.c` does the sealer's work outside the circuit, at the parameters of Sections D.1 and G.1: digits, both commitments, the stages of a name, the values at $\zeta$, the combinations $z$ and $t$, and one term of $\mathrm{Qt}$. It also makes the checks of $\mathrm{Ver}$ on the combination, and a stranger's check of a received set. Its columns are random polynomials, its matrices, challenges and secret functionals come from a test generator, and it has no bags or hashes. Its first line is its compile command. [`seal.out`](seal/seal.out) holds its standard output: 20 honest combinations, tests that change one value each, openings that break only a norm, and sets sent under another's name.

## Times and prices

`sh kernel_times.sh build` builds nine shapes of the fold, the product tree, the seal and [the kernel for a seal's opening](../../sets/inherited-multiset-names/discharge). Then `sh kernel_times.sh run` prints [`kernel_times.out`](kernel_times.out), in about four minutes. `python3 prices.py` multiplies those times by the counts of Sections G.2 and G.4, and prints [`prices.out`](prices.out).

## Sizes and bounds

`python3 sizes.py` prints `sizes.out`. It computes the probability in hypothesis H4′, the heights after Theorem 4, the constants of Lemma 6 and Theorem 5(c), the core-SVP block sizes (with [shared/lattice_size.py](../../shared/lattice_size.py)), the bits that Theorem 2 gives and the chance that a cell of $z$ overflows. It also samples the median of the seal's filter, from which it derives the norms for Proposition 11(b) and Corollary 10.
