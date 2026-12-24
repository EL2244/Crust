# The extractable digest

This page is about an extractable digest, a short linear hash of a set of ML-DSA signatures. In a security proof its public parameters can be replaced by parameters with a trapdoor that decodes one chosen signature. If the digest appears in the statement of an aggregate proof, a reduction needs only soundness to get a forgery, and never has to observe random-oracle queries. [Aggregation](aggregate.md) is the starting point of the construction.

## Why soundness is not enough

An aggregate swaps many signatures for one proof that they verify. That is not enough for a reduction to ML-DSA, whose output has to be a forged signature. The statement "each key has a valid signature on its message" is [always true](aggregate.md#extracting-the-forged-signature) and so cannot provide one. Every key and message has valid signatures, and the difficulty lies in finding one. For that statement, a sound proof shows nothing.

Normally an extractor reads the witness off the prover's random-oracle queries. That method does not work in two cases we care about. In an [outer proof](moraine-two-layer.md) that verifies other proofs, a circuit evaluates the hash of those proofs, and the extractor has no queries to look at. Queries from a quantum prover leave no record, and a reduction that simulates a compressed oracle in their place ends up far larger than the attacker.

Our answer is to extend the statement. The extended statement carries a short hash of all the signatures and claims that they verify *and* hash to this value. The hash takes public parameters, and inside the proof these can be replaced, indistinguishably, by parameters with a *trapdoor*: a secret that recovers one chosen signature from the hash value. The hash value is named an *extractable digest*. If the statement is true, the trapdoor decodes a valid signature, and nothing beyond soundness is needed.

## A small example

All arithmetic is modulo 1,000, and signatures are one-digit numbers $`x_j`$. Key $`j`$ has a public pair $`(g_j, g'_j)`$, and the digest is the two sums $`\mathsf{D} = \sum_j g_j x_j`$ and $`\mathsf{D}' = \sum_j g'_j x_j`$. Within the scheme, the pairs are uniform.

The reduction in the proof instead draws a secret $`K`$ and small errors $`e_j`$, and puts $`g'_j = K g_j + e_j`$. For the key $`j^\ast`$ it wants to read, it adds a scaling factor of 100 on top. The uniform parts cancel out:

```math
\mathsf{D}' - K\mathsf{D} = 100 x_{j^\ast} + \sum_j e_j x_j .
```

As in LWE decryption, the left side will be called the *phase*. The holder of $`K`$ can compute it from the digest. It is the chosen digit times the scaling factor, plus the noise $`\sum_j e_j x_j`$. Rounding to the nearest multiple of 100 recovers the digit whenever the noise is less than half the scaling factor, which here is 50.

Concretely: $`K = 7`$, the errors are $`(1, -1, 1)`$, the digits are $`(3, 8, 9)`$, and the second key is read. The noise is $`3 - 8 + 9 = 4`$ and the phase $`100 \cdot 8 + 4 = 804`$, and rounding recovers the digit 8.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/aggregate-select-dark.svg">
  <img src="../../figures/aggregate-select.svg" width="640" alt="Three one-digit signatures are multiplied by three public pairs and summed to a digest. To the holder of a trapdoor the pairs encrypt the bits 0, 1, 0, so the digest decrypts to the second signature.">
</picture>

**Figure 1.** Pairs that each encrypt one bit under LWE give a digest that encrypts the selected signature. Arithmetic is modulo 1,000.

For the holder of $`K`$, each pair encrypts one *selector bit*, equal to 1 at the key being read and to 0 elsewhere (0, 1, 0 in Figure 1). The pairs $`(g_j, K g_j + e_j)`$ are LWE samples. Once $`K`$ is a long secret vector, they are indistinguishable from uniform. They hide which key was selected, and even whether a key was selected. In private information retrieval, a client fetches one entry of a database without the server learning which. In those terms the pairs are a query and the digest is the server's answer.

The real scheme has no trapdoor holder. Its pairs are outputs of a hash, and pairs with a trapdoor occur only inside the security proof. This substitution is the counterpart of [programming the random oracle](../ground/proof-recipe.md) in proofs of signing. [Damgård et al., 2021](https://eprint.iacr.org/2020/1110) apply the same idea to a commitment key derived from a hash, which their proof replaces by one with a trapdoor.

## Encoding a signature as digits

The digits have to be small, because every digit multiplies an error and the noise is made up of those products. The first step, accordingly, is to write a real signature as small numbers.

An ML-DSA signature is made up of the challenge hash $`\tilde{c}`$, the response $`\mathbf{z}`$ of five polynomials, and the hint $`\mathbf{h}`$ of six polynomials of bits. We recast it as eleven polynomials of digits, in the way lattice multi-signatures do before hashing ([Fleischhacker et al., 2023](https://eprint.iacr.org/2023/1820), sections 3.1 and 3.2, where the digits are also centred).

- Ten of the polynomials carry $`\mathbf{z}`$. Each coefficient of $`\mathbf{z}`$ has roughly $`2^{20}`$ possible values. After a shift that makes it start at zero, it equals a low digit of at most 1,654 plus 1,024 times a high digit of at most 1,022. Because $`1654 + 1024 \cdot 1022`$ equals precisely the width of the range accepted by FIPS 204, each accepted value can be written in such digits, and any digits inside their bounds yield a $`\mathbf{z}`$ that passes the norm test.
- The eleventh polynomial has one byte per coefficient; the byte at position $`i`$ packs the six hint bits at position $`i`$ with two bits for coefficient $`i`$ of $`c`$, the challenge polynomial that $`\tilde{c}`$ expands to.
- The hash $`\tilde{c}`$ is not included. Recomputing the high bits from $`c`$, $`\mathbf{z}`$, $`\mathbf{h}`$ and the public key, and hashing them together with the message, reproduces $`\tilde{c}`$.

So a signature that the verifier accepts packs into digits in range, and these unpack to the same signature under the same key and message.<sup>[Lean](../../lean/Digest/Main.lean "Digest.Main.packing")</sup>

## Full parameters

The modulus is replaced by a 46-bit number $`P`$, whose choice is given below, and numbers are replaced by polynomials in $`R_P = \mathbb{Z}_P[X]/(X^{256}+1)`$. The following table pairs each part of the example with its counterpart.

| In the example | In the digest |
|-|-|
| modulus 1,000 | a 46-bit $`P`$, with entries in $`R_P`$ |
| digit $`x_j`$ | a matrix $`\mathbf{X}_j`$ of 2 rows and 6 columns, holding the eleven digit polynomials of signature $`j`$, one cell empty |
| pair $`(g_j, g'_j)`$ | a matrix of 2 columns: an upper block $`\mathbf{G}_j`$ of 16 rows above a lower block $`\mathbf{G}'_j`$ of 2 |
| secret $`K`$ | a trapdoor $`\mathbf{K}`$ of 2 rows of 16 polynomials |
| errors $`e_j`$ | matrices $`\mathbf{E}_j`$ shaped like $`\mathbf{G}'_j`$ |
| step 100 | $`\Lambda = \lfloor P/1655 \rfloor`$, since the largest digit takes 1,655 values |

The digest is made up of two sums, $`\mathsf{D} = \sum_j \mathbf{G}_j\mathbf{X}_j`$ and $`\mathsf{D}' = \sum_j \mathbf{G}'_j\mathbf{X}_j`$, and the reduction defines

```math
\mathbf{G}'_j = \mathbf{K}\mathbf{G}_j + \mathbf{E}_j, \qquad \mathbf{G}'_{j^\ast} = \mathbf{K}\mathbf{G}_{j^\ast} + \mathbf{E}_{j^\ast} + \Lambda\mathbf{I} .
```

With these choices the phase $`\mathsf{D}' - \mathbf{K}\mathsf{D}`$ equals $`\Lambda\mathbf{X}_{j^\ast}`$ plus noise, and rounding it recovers every digit of the signature under key $`j^\ast`$.

Under MLWE at these parameters, the trapdoor matrices cannot be distinguished from uniform ones.<sup>[Lean](../../lean/Digest/Main.lean "Digest.Main.hides")</sup> Every row of $`\mathbf{K}`$ is an MLWE secret of rank 16 whose coefficients lie in $`[-1, 1]`$, and the errors are in $`[-6, 6]`$. Hence each $`\mathbf{K}\mathbf{G}_j + \mathbf{E}_j`$ is indistinguishable from uniform, and adding $`\Lambda\mathbf{I}`$ to a uniform matrix leaves it uniform. The replacement is done in two hybrid steps, one per row of $`\mathbf{K}`$.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/aggregate-shapes-dark.svg">
  <img src="../../figures/aggregate-shapes.svg" width="640" alt="A key has an 18 by 2 matrix, a signature is a 2 by 6 matrix of digit polynomials, and their product is a digest of 107 polynomials.">
</picture>

**Figure 2.** Regardless of how many sign, the digest holds 107 polynomials, 96 in the upper block and 11 in the lower. The upper block carries no digits; they are all in the lower block (whose twelfth cell would decode the empty one, and is dropped). Every cell is a single polynomial of degree less than 256.

Counting cells gives the size, which is independent of the number of signers. With 16 rows and 6 columns, the upper sum has 96 polynomials. The lower sum has 2 rows and 6 columns; dropping the one of its twelve cells that would decode the empty cell leaves 11. Rounding as for a compressed ML-KEM ciphertext keeps the top 24 of the 46 bits and adds the discarded parts to the noise. Rounded this way, the 107 polynomials occupy $`107 \cdot 256 \cdot 3 = 82176`$ bytes for up to 4,096 signatures, roughly the length of 25 signatures.

### Number of key columns and the ring variant

The columns of the key matrix correspond one to one with the rows of $`\mathbf{X}_j`$. With $`c`$ key columns, $`\mathbf{X}_j`$ has $`c`$ rows, and needs $`\lceil 11/c \rceil`$ columns to hold eleven polynomials. The digest has $`16 \lceil 11/c \rceil`$ polynomials in its upper block and 11 in its lower one, and a key has $`(16 + c) \cdot c`$. As key columns are added, the digest gets shorter and the data for a key gets longer (Table 1).

The trade-off goes away over a ring of degree 4,096. If an element of this ring is split into 16 polynomials of degree below 256, it multiplies as a $`16 \times 16`$ block of such polynomials with only 16 free entries. Two ring elements are then all a key needs, and one element contains all the digits of a signature. Both the digest and the key data come out short.

The ring form is instantiated twice. The instance for [two layers](../../specs/two-layer-variants.md#1-the-ring-digest) reuses the modulus $`P`$, the digits and the distributions of the module form, and it appears in Table 1. The instance for [the flat forms](../../specs/moraine-flat.md) uses the prime modulus $`2^{41} - 1318911`$, digits no wider than seven bits, secret coefficients in $`[-8, 8]`$ and errors in $`[-128, 128]`$.

The downside concerns the assumption. Assumptions are ordered by [their distance from ML-DSA](../ground/assumptions.md), nearest first: ML-DSA-65's own lattice problems, MLWE at other sizes, and other studied problems. The module digest needs MLWE at sizes chosen for it. For the ring form the assumption is ring-LWE, the rank-one case over the large ring, which falls among the other studied problems.

| Key columns | Shape of $`\mathbf{X}_j`$ | Polynomials in the digest | Polynomials for a key | Assumption |
|-|-|-|-|-|
| 1 | 1 × 11 | 187 | 17 | MLWE at other sizes |
| 2 | 2 × 6 | 107 | 36 | MLWE at other sizes |
| 11 | 11 × 1 | 27 | 297 | MLWE at other sizes |
| ring of degree 4,096 | one element | 27 | 32 | ring-LWE |

**Table 1.** Digests at lattice dimension 4,096 (rank 16 in degree 256, or rank 1 in degree 4,096), counted in polynomials of 256 coefficients.

## Worst-case noise bound

All that soundness guarantees is that *some* digits verify and sum to the digest. These digits are hidden from the reduction, and a prover may have picked digits that correlate with the errors. This forces the decoder to return the correct digits for any choice of digits in range. For that reason the noise bound is a worst-case bound, not a typical one. [Hubáček and Wichs, 2015](https://eprint.iacr.org/2014/669) impose the same condition on their hashes (binding for all inputs, Definition 3.1). [Ganesh et al., 2023](https://eprint.iacr.org/2022/1618) (section 1) describe the folklore approach to extraction under soundness alone, for which an encryption scheme with perfectly correct decryption is necessary.

The modulus follows from this worst case. Digits picked to work against the errors shift the phase much further than honest digits do, and the parts that rounding drops add as much again. If digits were counted from zero, $`P`$ would need 47 bits.<sup>[computed](../../code/calc/aggregate/overview.py)</sup>

Centring spares that bit. Digits and dropped parts range upward from zero, which is why the decoder subtracts the midpoint of each range: that halves the largest magnitude. By linearity of the digest, subtracting a midpoint $`m`$ from every digit needs only $`m`$ times the public sums $`\sum_j \mathbf{G}_j`$ and $`\sum_j \mathbf{G}'_j`$. All told, the decoder needs $`\mathbf{K}`$ but none of the errors.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/aggregate-noise-dark.svg">
  <img src="../../figures/aggregate-noise.svg" width="640" alt="The phase on a number line with steps of Lambda. With digits counted from zero, the ranges of neighbouring digits overlap. With digits centred, the ranges are disjoint.">
</picture>

**Figure 3.** For any trapdoor and any witness, the centred ranges are disjoint. Module form, 4,096 signers or fewer.

With centring, $`P`$ can have 46 bits, and we choose $`P = q q'`$, the product of ML-DSA's prime $`q`$ and one other prime. A proof system then checks the sums modulo each prime, using the [tools](proving-mldsa.md) it has for the signatures.

Decoding in the module form always succeeds. Suppose a trapdoor sits at $`j^\ast`$ and the signers, at most 4,096 of them, have distinct addresses. Then the digits at $`j^\ast`$ of every in-range digit set that sums to the digest are exactly the ones the trapdoor decodes.<sup>[Lean](../../lean/Digest/Main.lean#L18 "Digest.Main.decoding")</sup> In particular, if valid signatures sum to the digest, the decoded digits unpack into a valid signature under that key. The ring form is looser. There one element packs all eleven digit polynomials, which makes the noise add up all eleven bounds. In the module form the noise adds only the two bounds in one column of $`\mathbf{X}_j`$. In the ring form decoding is certain for up to [1,988 signers](../../lean/Digest/Main.lean#L31 "Digest.Main.members"), and for up to 4,096 it leans on a tail bound on the errors. With the trapdoor drawn at random, the probability of a decoding failure is bounded by $`2^{-2800}`$ for the two-layer ring form at 4,096 signers and by $`2^{-276}`$ for the flat forms (three times that on registered keys).<sup>Lean: [decoding](../../lean/Digest/Main.lean#L32 "Digest.Main.ringDecodes"), [tails](../../lean/Aggregate/Main.lean "Aggregate.ringTails"), [registered](../../lean/Aggregate/Registered/Main.lean "Aggregate.Registered.classical")</sup>

The statement owes its content to the trapdoor. If the matrices are uniform, signatures under 26 keys held by the attacker contain more free bits than the digest has altogether. Even so, each of the six columns of the digest depends only on the corresponding column of digits. The sixth column has 17 polynomials with 24-bit coefficients, and one polynomial of 10-bit digits from each signer enters it. That column therefore needs 41 keys, and from 41 keys upward the count holds for all sets of columns.<sup>[computed](../../code/calc/aggregate/overview.py)</sup> On the strength of this count and nothing else, we conjecture that for uniform matrices almost every value is the digest of valid signatures under at least 41 keys. No proof depends on this conjecture. Soundness comes into play only after the matrices have been exchanged for trapdoor matrices.

## Key addresses and the security bound

The reduction fixes the trapdoor matrices before the attacker starts, while the attacker chooses its key lists afterwards, which rules out placing the trapdoor at a position in a list. Instead, each key sets the matrices that go with it. The first 8 bytes of $`tr = H(\mathsf{pk})`$, the hash of the key that FIPS 204 defines, form the key's *address*, and a random oracle $`H_{\mathrm{mat}}`$ sends each address to a key matrix $`(\mathbf{G}, \mathbf{G}')`$. Wherever the target key is listed, its trapdoor matrices come with it. Two keys that share an address cannot both belong to one list; their digits would add.

There are $`U`$ honest keys, and the one thing the reduction guesses is which of them is the target. Knowing the target's address before the attacker starts, the reduction fixes all $`2^{64}`$ answers of $`H_{\mathrm{mat}}`$ at the outset, all of them in trapdoor form under one trapdoor. A classical reduction samples each answer lazily, at its first use. Each row of $`\mathbf{K}`$ appears in two MLWE samples at every address, matching the two columns of the key matrix, for a total of $`2^{65}`$. Fixing the table at the outset also holds up against [quantum queries](../methods/quantum.md), under plain MLWE and in both the flat and the two-layer forms, because in each layer the distinguisher reads all of the table by a circuit, from the bits the instance has to spare. The forger, too, has to answer from this table. At category 3 the forger does this from memory read in superposition; failing that, the proof loses between 6 and 11 bits at NIST's smallest depth limit.<sup>[proof](../../proofs/aggregate-quantum.md#6-forms-that-show-a-digest); [computed](../../code/calc/aggregate/quantum-terms.py)</sup>

Most papers on hashes with a trapdoor like this one put the trapdoor at a position in a list, and the form of this digest for [unregistered keys](unregistered-keys.md) does the same. In sections 5.2 and 5.4, [Farber Brodsky et al., 2024](https://eprint.iacr.org/2024/899) program the set-up with a function that picks the positions from the key list; their keys must then carry a trapdoor.

Where the digest is part of the public statement of one proof, the argument for each target key $`u`$ proceeds in three steps:

1. switch to trapdoor matrices, at the expense of two MLWE steps;
2. treat the accepted statement as true, losing the soundness error $`\varepsilon_{\mathrm{snd}}`$ of the proof;
3. decode a forgery under a standard key (a key of FIPS 204 as published, with nothing modified), which contributes $`\mathsf{Adv}^{\mathrm{uf}}_u`$.

Against classical attackers the result is

```math
\mathsf{Adv} \le \sum_u \left( 2\mathsf{Adv}^{\mathrm{mlwe}} + \varepsilon_{\mathrm{snd}} + \mathsf{Adv}^{\mathrm{uf}}_u \right) .
```

This bound is for the module digest,<sup>[Lean](../../lean/Aggregate/Main.lean "Aggregate.flatDigestBound")</sup> which no built one-proof form shows. Flat Moraine with a digest, in its built form, shows a ring digest instead. Its bound trades the two MLWE terms for one ring-LWE term and $`2^{-276}`$ for each key.<sup>[Lean](../../lean/Aggregate/Flat/Main.lean "Aggregate.Flat.digestBound")</sup> No step rewinds or records oracle queries, and the last term also appears in the bound for a [plain list](../across/frontier.md) of signatures. [Two-layer Moraine](moraine-two-layer.md) keeps the digests hidden inside an outer proof's witness. Linearity lets the [tree](merging.md) that merges aggregates add the digests up.

## Necessity of a trapdoor

A trapdoor is unavoidable for a broad class of constructions. The argument concerns an outer proof over inner proofs whose provers hold the signatures. It takes as given that only the outer proof uses an oracle, that provers hold no secret, that signatures are strongly unforgeable, and that extraction is classical, straight-line and black-box.

The extractor must then return the signature that an inner prover was given and no other, because a different one would be a new signature produced without the key. A black-box extractor covers every attacker, including one that signs with uniform nonces, and for that attacker nearly every bit of a signature is entropy. Suppose all signers shared one set-up, with errors kept small and messages fixed in advance. The inner output would then have to contain practically a whole signature for each signer none of whose signatures is held by another prover. For a shorter output the set-up must depend secretly on the target: it must be a [private retrieval query](../walls/aggregation-bounds.md#short-inner-proofs-require-a-hidden-trapdoor), as the trapdoor pairs of Figure 1 are.

## Basing the digest on ML-DSA-65's lattice problems

The module digest is based on MLWE at sizes chosen for the digest. This section examines whether it could be based on the lattice problems of ML-DSA-65 instead.

Any linear digest that decodes each digit independently of the others, and does so for every witness, is subject to one inequality. Here $`n_s`$ signers use key matrices with $`n_c`$ columns (two, above), digits go up to $`B`$ (1,654, above), the errors are $`e`$ and the modulus is $`P`$. A noise coefficient is a sum of $`256 n_s n_c`$ products, each of an error and a centred digit of size $`B/2`$, and it has to stay below half of the scaling factor $`P/(B+1)`$. To a first approximation,

```math
n_s \cdot n_c \cdot B(B+1) \lt \frac{P}{256 \cdot \mathbb{E}\lvert e \rvert} .
```

Noise and modulus appear in the inequality only as a ratio, and the ratio in ML-DSA-65 leaves room. The difficulty lies in the number of samples. One secret, used for all keys, ends up in thousands of MLWE samples. In an ML-DSA-65 key the secret appears in six, the rows of $`\mathbf{t}`$.

Three alternatives are possible, and each has a downside.

- Encrypting the selector bits under a public key, in the manner of ML-KEM, brings the count down to six samples. The ciphertexts carry more noise, and with that noise the inequality admits [a few dozen signers at most](../../security/machinery.md#8-graupel-and-the-extractable-digest).
- A small table can give each key one of a few hashed positions, which lowers the number of samples. [Hohenberger, Waters and Wu, 2025](https://eprint.iacr.org/2025/1548) (Construction 4.5) do this for an aggregate from pairings. A reduction must then guess which of its positions the target takes, so three positions for each key multiply the forgery term of the bound by three (a sketch).
- One variant of the [two-layer construction](moraine-two-layer.md) uses no lattices. The signatures themselves sit in its inner statement, hidden in the outer witness, and the outer proof hashes them. As a result, a signature read from the outer witness is a forgery or else evidence that an inner proof of a visibly false statement was accepted (argued as a sketch). The outer proof gets larger as the number of signers rises.

Among the digests we know, none based on the lattice problems of ML-DSA-65 is shorter than its signatures and decodes for every witness under all but a negligible fraction of trapdoors.

## Limits

- **MLWE at different parameters.** The digest's MLWE has a 46-bit modulus, rank 16 and $`2^{65}`$ samples, and the ring degree is the one parameter it has in common with ML-DSA-65. The assumption behind the digest is accordingly MLWE at other sizes, priced in [the table of instances](../../security/margins.md#instances). The two-layer form also assumes, for the [inner game](moraine-two-layer.md#security) that its inner proof must win, a premise with no known reduction.
- **A trapdoor decodes one key.** A trapdoor placed at two addresses of one signer set returns the sum of their digits, so no two keys can share it, and the proof counts each term once for every honest key, $`U`$ times in total. In the two-layer case the proof can instead plant trapdoors at sparse, randomly selected addresses and count a run only when the target is the sole such key in its set. In the MLWE and inner-game terms, the factor $`U`$ is then replaced by about $`e \approx 2.7`$ times the size of a set. That is some 11,000 for blocks of 4,032 keys, which means no gain for fewer honest keys than that. The forgery terms continue as a sum over all $`U`$ keys and may lose 1.44 bits, a factor of $`e`$, in the worst case. The premise on the inner game is also strengthened.<sup>[proof](../../security/recursion-inner-game.md#planting-at-a-random-set-of-addresses); Lean: [bound](../../lean/Aggregate/Built/Main.lean "Aggregate.Built.setOnDemand"), [rates](../../lean/Aggregate/RandomSet/Main.lean "Aggregate.RandomSet.rates")</sup> For a short digest with an inner game that asks for soundness only, no form we know of pays once under [adaptive corruption](../across/adaptive.md).
- **The matrices exist before the keys.** [Advice](unregistered-keys.md) is a string that an attacker precomputes with unbounded effort. The addresses of keys that the attacker controls are known in advance, and advice on the matrix hash can use this to distinguish a trapdoor table from a real one, after which the MLWE step no longer goes through. Against classical attackers the proof covers [precomputation that is counted](../../proofs/aggregate-precomputation.md#counted-work), and no string we know of exploits the gap.
- **Addresses can collide.** With 64-bit addresses, two keys with the same address turn up after about $`2^{32}`$ tries, and the two cannot both appear in one list. A given key is hit after $`2^{64}`$ tries, or after about $`2^{43}`$ following a one-time precomputation of $`2^{64}`$, and one among $`U`$ after $`2^{64}/U`$. A copy of a key listed first gets its address at no cost, unless key registration makes each key sign the names of its owner and of this registration, encoded injectively, under a context used for nothing else from the key's generation on. None of this leads to a forgery. However, a collision can keep a member off a list, and when a quorum is set as a fraction of the list, [a member kept out lowers it](../../proofs/aggregate.md#11-inputs-around-the-built-calls).
- **Fixed size.** The digest is as long as 25 signatures, which limits its space saving to large sets or to use under an outer proof.
- **The digest is not hiding.** It is computed deterministically from the signatures, and on its own it authenticates nothing.

## Credit

Hashes that bind their input at one hidden position are due to [Hubáček and Wichs, 2015](https://eprint.iacr.org/2014/669). [Hohenberger, Koppula and Waters, 2015](https://eprint.iacr.org/2014/745) (section 6) aggregate signatures with the sum we use here, each signature times its encrypted selector bit. Their check is an obfuscated program, and ours is a proof. Lemma 3.9 of [Kalai et al., 2023](https://eprint.iacr.org/2022/1320) states that in this setting soundness implies extraction, a step left implicit in [Choudhuri, Jain and Jin, 2021](https://eprint.iacr.org/2021/808) and [Kalai, Vaikuntanathan and Zhang, 2021](https://eprint.iacr.org/2021/788). The commitment key derived from a hash, and replaced in the proof by one with a trapdoor, is that of [Damgård et al., 2021](https://eprint.iacr.org/2020/1110), and we write signatures as centred digits as [Fleischhacker et al., 2023](https://eprint.iacr.org/2023/1820) do.

[Aggregation](aggregate.md) · [Two-layer Moraine](moraine-two-layer.md) · [Merging](merging.md) · [Unregistered keys](unregistered-keys.md) · [Specification](../../specs/extractable-digest.md) · [Proofs](../../proofs/aggregate.md#3-the-digest) · Lean: [model](../../lean/Digest/Main.lean), [code](../../lean/ties/Refine/Digest/Main.lean)
