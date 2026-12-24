# Graupel with power residue classes

We present a variant of [Graupel](graupel.md). Its nonce generator identifies each hidden residue by a high power modulo a large prime. Graupel's generator uses the arc modulo 769 for the same purpose. The trade-off is a dependence on a recent assumption. The variant is built on [Graupel](graupel.md) and [its seed generator](graupel-seed.md).

## Background

Graupel produces its nonces under fully homomorphic encryption (FHE), starting from an encrypted seed that is hidden from all parties. Its messages total a few kilobytes, but generating nonces is slow. Two steps account for most of the computation:

- Table lookup. The residues modulo 769 lie on a cycle, and an arc is a stretch of consecutive residues along it. At a hidden residue, the generator evaluates a polynomial whose output is the arc in which that residue lies.
- Lifting. For Graupel's rejection test, which operates modulo $`769^4`$, the lookup result has to be lifted from 769 to that modulus.

Both steps are carried out on packed ciphertexts, which store one value in each slot and let an operation act on all slots in parallel. Graupel's ring gives four coefficients to a slot, so degree 61,440 holds 15,360 slots.

A second cycle appears among Graupel's FHE keys, and it demands circular security. [A chain of keys](graupel-seed.md#assumptions-closer-to-ml-dsa) breaks off at the point where a cycle would close. Its security needs no assumption beyond ring-LWE, but with it nonce generation is even slower. The variant below makes nonce generation cheaper, and thereby makes the cycle-free chain of keys the natural form.

## Power residue classes

A prime $`p`$ yields as many slots as there are coefficients when it splits completely in a cyclotomic ring, and it splits completely when the ring's conductor, the order of its root of unity, divides $`p - 1`$. A prime that splits in this way is larger than the ring's degree. Arcs are then out of the question, because modulo a large prime the polynomial defining an arc has very large degree.

Raising to a power stays cheap for any prime. For $`p = 419{,}329`$, twelve multiplications over eleven levels send a nonzero residue $`M`$ to $`M^{1792}`$. Because $`p - 1 = 234 \cdot 1792`$, the result is one of 234 roots of unity, and we refer to this root as the power class of $`M`$. This partitions the nonzero residues into 234 classes, each with 1,792 members, and leaves 0 outside them all.

A lookup table maps classes to values, and the generator evaluates its tables at the class of a hidden residue. There are only 234 classes, so a lookup is again a polynomial of low degree. Evaluation opens nothing, as in Graupel, which lets one seed last.

## The assumption

The residues read by the generator must be indistinguishable from fresh residues for anyone who does not hold the seed. A new assumption underpins this. If the assumption fails, the security argument sketched below no longer stands. The key can then be lost as well: a coordinator who finds the seed can compute all the blocks, and the values of the rejection test that signing opens (see [Signing](#signing)) then become linear equations in the key.

In LWE, a small added error hides an inner product. Oracle RSDP hides it with an error drawn from a small multiplicative subgroup, which here consists of the sixteen sixteenth roots of unity modulo $`p`$. All sixteen belong to the class of 1, because 1,792 is a multiple of 16.

Stated precisely, the assumption is that pairs $`(\mathbf{a}, \langle\mathbf{a}, \mathbf{k}\rangle + e)`$ are indistinguishable from uniform when the secret $`\mathbf{k}`$ and the vectors $`\mathbf{a}`$ are uniform and the error $`e`$ in each pair is uniform in the subgroup. This is the definition given by [Johansson, Khairallah and Nguyen, 2025](https://eprint.iacr.org/2025/021) (Definitions 1 and 2). The problem is the oracle version of the restricted syndrome decoding problem, which is the problem behind the code-based signature scheme CROSS. A limit on the number of samples is part of the assumption, because the same authors note (section 2.2) that with the field fixed and the number of queries unbounded the problem is solvable in polynomial time.

This assumption is where the design is weakest. Proposed instances use the modulus 127, or moduli reaching 2,017 in [Baldi et al., 2024](https://eprint.iacr.org/2023/385) (Table 1), with dimensions from 22 to 150, on 70 to 251 samples or under a bound on queries. Our instance uses modulus 419,329 and dimension 255, on $`2^{57.6}`$ samples for each of the 27,648 secrets into which the seed splits, and these parameters are unstudied. The lattice estimator gives no estimate for the problem, algebraic attacks and a solver for many samples have been published ([Johansson, Guo and Nguyen, 2025](https://lucris.lub.lu.se/ws/files/219155690/dissertation_VU_Final.pdf)), and we cannot point to a reduction to it from a lattice problem.

[Our ranking of assumptions](../ground/assumptions.md) puts Graupel's generator on rung 3, LWE at other parameters, and the generator of this variant on rung 4a, another studied problem.

## Why sixteen errors suffice

The assumption has only 16 errors, but a class holds 1,792 residues. A small example makes clear why this is enough.

Modulo the prime 13, the map sending each nonzero residue $`M`$ to $`M^4`$ sorts the twelve nonzero residues into three classes: $`\lbrace 1, 5, 8, 12 \rbrace`$, $`\lbrace 2, 3, 10, 11 \rbrace`$ and $`\lbrace 4, 6, 7, 9 \rbrace`$. Two values share a class precisely when one equals the other times a member of the first class, and $`-1 = 12`$ belongs to that first class. The class of a value is thus determined by the value up to sign, and the two errors $`\pm 1`$ do the job that the sixteen roots do for the real prime.

From a sample of the assumption, here with errors $`\pm 1`$, the reduction builds an output of the generator:

1. It chooses a residue $`\gamma`$, for instance 4.
2. It gets a sample $`y = \langle\mathbf{a}', \mathbf{k}'\rangle + e`$ in dimension one lower, where $`e = \pm 1`$.
3. It assembles the vector $`(\mathbf{a}', y)`$. The inner product of this vector with the secret $`(-\mathbf{k}', 1)`$ is $`e`$.
4. It scales the vector by $`\gamma`$. The inner product is now $`\pm\gamma`$, a member of the class of $`\gamma`$.
5. Its output is the scaled vector and the class of $`\gamma`$, in the same format as a real output.

For uniform $`y`$, the scaled vector says nothing about the class. A real seed would not end in a known 1 as this secret does, and a random invertible map disguises the difference. Graupel's reduction for arcs is organised in the same way, except that it shifts where this one scales.

### The residue 0

A lookup table that gives 0 a distinct value leads to an exact equation for the seed.

Scaling never produces 0: no error is 0. The only way for the reduction to reach 0 is to subtract two samples, and two errors $`\pm 1`$ differ by 0 or $`\pm 2`$, which it cannot tell apart. This leaves 0 no choice but to share its value with the class of 2. On the other two classes the table is free. If the errors had been all of the first class, their differences would reach both the class of 2 and the third class, and the table would have little freedom left.

The same is true for the real prime, with sixteen errors and much larger classes. [One variant of Graupel's generator](graupel-powers.md#costs) works with power residues modulo 769, and there [a class](../../code/calc/graupel/cosets.py) has precisely 16 residues, forming one coset of the subgroup of errors. Here the step is to allow a class to be any union of such cosets. Denote by $`\zeta`$ a generator of the errors. Any nonzero difference falls in the coset of $`1 - \zeta^j`$ for some $`0 \lt j \lt 16`$, and the exponents $`j`$ and $`16 - j`$ lead to the same coset. Together these facts limit the differences to at most eight classes, at any prime. Our tables are odd, matching Graupel's step maps, which are odd in the residue: a class $`U`$ and its opposite $`-U`$ are assigned opposite values, and 0 is assigned 0. A table must then be 0 on the classes the differences reach, and by oddness on their opposites. For $`p = 419{,}329`$, the eight powers $`(1 - \zeta^j)^{1792}`$ for $`1 \le j \le 8`$ are distinct, and no two of them are opposite. This forces 16 of the 234 classes to 0 and leaves the table free on the other 109 opposite pairs.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/side-classes-dark.svg">
  <img src="../../figures/side-classes.svg" width="640" alt="Left, the residues modulo 13 fall into three classes of four by their fourth power, and each class is two pairs of opposite residues. With the errors plus and minus 1, zero must share its value only with the class of 2. Right, 234 classes modulo 419,329 lie on a circle. Sixteen of them share the value zero, and a table is free on the other 109 opposite pairs.">
</picture>

Figure 1: the set of errors may be much smaller than a class, and 0 is merged only with the classes in which differences of errors lie. In the right panel, solid marks show these eight classes and dashed marks show their opposites.

## Block structure

The generator operates on blocks of 72 attempts, where an attempt means one nonce used with one challenge. A block is built from six ciphertexts of residues:

- four give entries, raw values from which the mixing step produces nonce coefficients;
- one gives signs;
- one gives the test's noise $`E`$ together with the MAC keys for the online phase.

The steps are [those of Graupel](graupel-seed.md#evaluating-the-generator) (inner products, lookups, lifting and mixing), with four changes.

### Slots

With the conductor equal to $`p - 1`$ itself, the ring has degree 110,592 and the same number of slots. That is roughly seven times Graupel's slot count at less than twice its degree.

### Lifting

Because the test works modulo $`p^2`$, lifting rises by one power of the prime rather than three, and only a first derivative needs to vanish. A single odd polynomial, evaluated at the class, carries out both the lookup and the lifting. Its values and a vanishing derivative are fixed at 0 and at the 234 roots, which gives degree $`2 \cdot 235 - 1 = 469`$.

### Lookups per entry

Each entry needs two lookups, down from four. Two tables on 109 pairs yield coarser entries than Graupel's, and two changes make up for this. The mixing step spreads each coefficient over 73,728 entries, up from 20,480, and each party's dither (the random noise it adds) has twice the variance. Because dithers accumulate across the signers, in large groups the response meets the verifier's bounds less often.

### Mixing

The entries occupy two ciphertexts. A periodic complementary pair first mixes 18 entries in each. Such a pair is two sequences of 18 signs with cancelling periodic autocorrelations, which makes the rows orthogonal. After that come eleven butterflies, each of which rotates the slots of one ciphertext and forms its sum and difference with the other. Every butterfly doubles the count of entries that each output depends on, for a total of $`36 \cdot 2^{11} = 73{,}728`$. Mixing involves nothing but rotations and additions.

### Signs

A second power, with 56 classes, divides the nonzero residues into eight equal-sized cells. Since eight cells carry three bits, each cell determines three signs.

The argument on the residue 0 fixes one of the cells: among these 56 classes the differences of errors reach seven, and these seven form a cell together with 0. Because that cell also holds 0, a sign read from a single residue is biased by $`1/p`$, more than Graupel's rejection theorem permits. In a product of independent signs the biases multiply. For this reason each hidden sign is formed as a product over two slots, and each bit of the test's mask $`r`$ as a product over four.

## Signing

Graupel uses conditional release to keep the response masked after a false report or a rejection. This design has none. It runs Graupel's [checked form](../../security/generator-lock.md#3-the-checked-form) instead, in which the parties check two things in the open, in the same way SPDZ checks MACs:

- the report, in which the parties open the test's value $`v`$ and the coordinator reports it as $`v'`$;
- the verdict on whether the attempt passes the test.

For every attempt the block provides one-time MAC keys, eleven per check, together with the products of these keys with the parts of the test. The report is checked by opening the keys $`\alpha_j`$ and the products $`\alpha_jv`$ and testing whether $`\alpha_jv' = \alpha_jv`$ modulo $`p^2`$. The parties reject any $`v'`$ that is 0 or at least $`p^2`$. Were such a value accepted, a fault that zeroes the products $`\alpha_jv`$ would let the false report 0 or $`p^2`$ pass and a rejected response be released. The verdict is checked the same way, with keys $`\beta_j`$, on the two lists of cells of the checked form, which each party forms from $`v'`$. Both congruences are tested, because with one list alone a fault that moves it by one passes exactly the rejected attempts. A party opens its shares for the verdict check only if the report's check held, because the chance that the test accepts at a false $`v'`$ depends on the key.

Each party evaluates the block itself, on a coin that the signers toss. It turns every output into its share at once, keeps only the parts that later steps read and erases the rest, since the other slots hold secret values. As in Graupel, all parts of $`\mathbf{w}`$ are fixed under commitments before any part opens, and $`\mathbf{w}`$ opens under the approval check. A block and an attempt serve once, and an attempt is erased after use, because one nonce under two challenges gives the signing key.

The ordering of these steps is critical. No party opens its key shares until the coordinator's reply has fixed the report, the sums of the parties' masked shares and the list of their commitments. A party takes one reply in each round and runs both checks on the values that it kept from it. It tests that its own commitment stands in the list and that each opener opens the kept commitment. Since no key share opens before that reply, cheating parties settle on their errors before the keys are revealed, and a false report gets through only if those errors happen to satisfy all eleven keys. A party's response is sent only after the second check shows a pass. Once the message is known, all a party does is add stored values with public weights.

## Security

The security argument follows Graupel's sequence of games. It assumes a dealer, classical queries, and static corruption of the coordinator and of up to $`T - 1`$ signers. The argument is a sketch with some steps left unproved. Besides the new assumption, it needs ring-LWE for one more key, the opening key, whose ring is shared with no other key. It further depends on KMAC and SHA-3, and on either ring-LWE for a chain of up to 60 additional keys or circular security for one key cycle, on an instance that is open. Each row of the public table has a uniform half and an error of its own, and the table holds one switching key for each source, map, target and level, since two rows under one key that share a half show the difference of their contents. A table serves one signing key, because two keys on one seed pool their samples under one cap. Every step meant to show that the public table of keys and ciphertexts is pseudorandom is unproved except the one that replaces the keys one at a time, namely [the hybrid over a chain of keys](../../lean/Graupel/KeyChain/Statement.lean#L63 "Graupel.KeyChain.Claim"). Lean proves that hybrid for any chain in which each row is affine in that row's key. It neither expresses this table as such a chain nor covers a key cycle. In addition there are three open hypotheses: a bound on the noise of the circuit, the rejection theorem for the new lookup tables, and the compatibility of the test with that theorem, whose conditions must be met by the test's noise, mask and window. Graupel's theorems read Graupel's constants, and at ours one condition on the test has to be loosened, at a price that is open. A message counts as signed once $`\mathbf{w}`$ has been opened, which is weaker than the usual notion. The argument is calibrated for $`2^{58}`$ attempts and $`2^{52}`$ blocks. Because a begun block counts once at every honest signer, 17 honest signers hit the block cap at $`2^{54}`$ attempts. The block cap is what limits the samples of the assumption, and the design has no counter for attempts or blocks.

## Cost

Relative to [Graupel](graupel.md), the variant would save computation but not bytes, whose counts match those of the checked form. If the keys form a chain, the new block structure and the large prime would both trim computation, and a key cycle is unnecessary.

## Limitations

From most to least serious:

- The assumption is a recent one, applied here at parameters that have not been studied. Its security margin is uncertain, and dimension 255 could turn out to be too small.
- The public table is large, with gigabytes of keys and ciphertexts. A dealer generates the keys, and there is no proof for generating them without one. The large keys live in a ring we chose, and their secrets are sparse.
- Faults can go unnoticed. Empty MAC keys, or a check that is skipped, let rejected responses out undetected. A fault that separates the opened $`v`$ from its copy inside the products $`\alpha_jv`$ reveals their difference ([Faults](../../security/generator-lock.md#faults)). A signer that has been cloned or reset can reveal the key.
- Blocks are big. One cheating party suffices to spoil an attempt or cut a batch short, and it escapes identification. If a signer drops out, a restart happens or the signer set changes, all parties lose a block's work.

## Related designs

Like this variant, [Opened powers](graupel-powers.md) evaluates tables at roots of unity, but it opens a power in the clear. The opened power makes for a shallower circuit and a smaller public table, but it brings many more bytes and a seed valid for one signer set and a limited number of signatures. The variant here opens nothing inside the block, and its table is larger.

## Credits

Generators built from power residue symbols have a long history ([Damgård, 1988](https://doi.org/10.1007/0-387-34799-2_13), who already computes the power, like [Gold](https://eprint.iacr.org/2024/1955)). They also appear in MPC ([Cascudo and Schnyder, 2021](https://eprint.iacr.org/2020/183)). [Geelen et al., 2023](https://eprint.iacr.org/2022/1364) use polynomials that vanish modulo a prime power to make lifting shorter.

Graupel borrows its encrypted nonce from the threshold scheme [THED](https://eprint.iacr.org/2026/638), which is designed for passive parties and takes its nonces from an encrypted PRF. Graupel and this variant of it make the idea work against active adversaries.
