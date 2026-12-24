# The extractable digest

This specification defines a linear digest of ML-DSA-65 signatures with a hidden trapdoor. [Flat Moraine](moraine-flat.md), [two-layer Moraine](moraine-two-layer.md), [its variants](two-layer-variants.md) and [the aggregate proof](../proofs/aggregate.md) take from it the matrix of a key, the encoding of a signature as digits, the digest and its words, the trapdoor with Decode, and the remainders of the ring form. Honest parties run sections 2 to 4, and section 5 has no role outside the security proof. [Lean](../lean/Digest/Statement.lean) defines all algorithms after hashing (Encrypt inside `world` and `shift`, Fits inside `IsTrapdoor`), [Rust](../code/aggregate/digest) implements them, and [test vectors](../code/aggregate/digest/vectors/digest.txt) fix the bytes. The Lean Unpack skips step 1 and defers the bounds on digits to the relation. The Rust Unpack rejects digits outside their bounds and any key that is not 1,952 bytes long. With that exception, the Rust code refines the Lean definitions<sup>[Lean](../lean/ties/Refine/Digest/Main.lean)</sup>.

## 1. Parameters

| Symbol | Value | Meaning |
|-|-|-|
| $`q`$, $`q'`$ | 8,380,417 and 8,257,537 | ML-DSA's prime, and a second prime; both are 1 mod 512 |
| $`P`$, $`R_P`$ | $`q q' = 69{,}201{,}603{,}452{,}929`$, $`\mathbb{Z}_P[X]/(X^{256}+1)`$ | modulus (46 bits) and ring |
| $`\Lambda`$ | $`\lfloor P/1655 \rfloor = 41{,}813{,}657{,}675`$ | decoding step |
| $`\mathbf{B}`$ | rows (1654, 1654, 1654, 1654, 1654, 1022) and (1022, 1022, 1022, 1022, 255, 0) | bounds on the digits |
| $`\rho`$ | 4,195,894 | remainder that the relation allows |
| $`\Omega`$ | $`64 \cdot 1{,}048{,}183`$ | radix of rounding |
| $`T_{\max}`$ | 4,096 | most signatures in one digest |

A *key matrix* has an upper block $`\mathbf{G} \in R_P^{16 \times 2}`$ and a lower block $`\mathbf{G}' \in R_P^{2 \times 2}`$. The *digits* of a signature form a matrix $`\mathbf{X} \in R_P^{2 \times 6}`$ whose entry $`(a, g)`$ has coefficients from 0 to $`\mathbf{B}_{a,g}`$. Digit $`i`$, for $`i`$ from 0 to 10, is entry $`(\lfloor i/6 \rfloor, i \bmod 6)`$, and entry $`(1, 5)`$ is zero. A *digest* has an upper block $`\mathbf{D} \in R_P^{16 \times 6}`$ and a lower block $`\mathbf{D}' \in R_P^{2 \times 6}`$ without its entry $`(1, 5)`$, which makes 107 *entries*. Integers are written low byte first. In the algorithms, f[u] is coefficient u of f.

$`H`$ is SHAKE256. The functions sigDecode, sigEncode, SampleInBall, UseHint and w1Encode, the matrix $`\mathbf{A}`$ and the vector $`\mathbf{t}_1`$ of a key of 1,952 bytes, and $`d = 13`$ are those of FIPS 204 (August 2024) for ML-DSA-65.

Uncode maps each 20-bit string to a value from 0 to 1,048,182, and Code selects a string for each such value, so a circuit that holds the 20 bits needs no range check.

```
Code(z):    if z < 2^19 return z, else return z - 523895 + 2^19
Uncode(y):  return (y mod 2^19) + 523895 * floor(y / 2^19)
```

## 2. The matrix of a key

$`H_{\mathsf{mat}}`$ is SHA-512 in counter mode. It belongs to a different family from SHAKE, so that a proof can treat it as a random oracle independent of ML-DSA's own hashes.

```
Address(pk):   return the first 8 bytes of H(pk, 64)

H_mat(addr):   block j = SHA-512(label || j || 1 || addr) for j from 0 to 905, where label is the string
               aggregate/matrix filled with zero bytes to 128 bytes, and j and 1 have 4 bytes each;
               return the first 57,936 bytes of the blocks in order

MatrixOf(x):   x is a stream of 57,936 bytes
1. Cut x into 9,656 integers of 6 bytes, reduce each mod 2^46, and keep those below P, in order.
2. If fewer than 9,216 are kept, return none.
3. Coefficient u of entry (t, a) is kept value 256 (2 t + a) + u, for t < 18, a < 2, u < 256.
   Rows 0 to 15 are G, and rows 16 and 17 are G'.
```

The matrix of $`\mathsf{pk}`$ is $`\mathsf{MatrixOf}(H_{\mathsf{mat}}(\mathsf{Address}(\mathsf{pk})))`$. On a uniform stream MatrixOf returns none with probability $`2^{-250.4}`$<sup>[computed](../code/calc/aggregate/spec-numbers.py)</sup>, and a bound of $`2^{-240}`$ is proved<sup>[Lean](../lean/Digest/Main.lean#L20 "Digest.Main.rarelyShort")</sup>. A caller rejects a key with no matrix, a set of keys in which two addresses are equal, and a digest over more than $`T_{\max}`$ signers, beyond which the decoding theorem says nothing. It also rejects a key whose address equals that of a key already admitted: such a collision blocks every list that contains both, so the [intake of keys](moraine-two-layer.md#11-what-the-caller-must-ensure) rejects the later one. A caller of the Rust code additionally rejects a key that is not 1,952 bytes long or on which the code stops an entry of $`\mathbf{A}`$ (section 3); [the bound on the code's calls](../lean/ties/Refine/Digest/Statement/Games.lean) assumes this.

## 3. Signatures as digits

```
Pack(sig):
1. (c~, z, h) = sigDecode(sig). Fail unless sig has 3,309 bytes, a well-formed hint and |z| <= 524,091.
2. c = SampleInBall(c~).
3. For m < 5 and each u, with y = Code(z_m[u] + 524,091) and top = floor(y / 2^19):
       digit_m[u]     = (y mod 1024) + 631 top
       digit_(5+m)[u] = (floor(y / 1024) mod 512) + 511 top
4. digit_10[u] = sum over k < 6 of 2^k h_k[u], plus 64 if c[u] = 1, plus 128 if c[u] = -1.

Unpack(pk, M', X):
1. Fail if a digit passes its bound.
2. z_m = digit_m + 1024 digit_(5+m) - 524,091; h_k[u] = bit k of digit_10[u]; c[u] = bit 6 - bit 7.
3. Fail if h has more than 55 ones.
4. mu = H(H(pk, 64) || M', 64); w1 = UseHint(h, A z - c t1 2^d); c~ = H(mu || w1Encode(w1), 48).
5. Return sigEncode(c~, z, h).
```

The weight of the top bit splits as $`523{,}895 = 631 + 1024 \cdot 511`$. The digits hold $`c`$ in place of $`\tilde{c}`$, which suffices to recompute $`\tilde{c}`$. If ML-DSA.Verify_internal accepts $`(\mathsf{pk}, M', \mathsf{sig})`$, then Pack succeeds and Unpack returns $`\mathsf{sig}`$<sup>[Lean](../lean/Digest/Main.lean)</sup>. Pack stops at the bound of `mldsa` on SampleInBall (256 bytes), and Unpack at its bound on ExpandA (336 candidates for each entry of $`\mathbf{A}`$). FIPS 204 (Appendix C) permits both, and Pack or Unpack then fails. The theorem in Lean holds at all bounds on these loops, for signatures that Verify accepts under the same bounds ([bounds in Lean](../lean/BOUNDS.md#s4)). Since Unpack runs no SampleInBall, the first bound affects only provers: they omit a signature that needs 257 to 264 bytes, which [the inner relation](moraine-two-layer.md#4-messages-and-the-verification-predicate) would admit on a message of at most 71 bytes. Digits within their bounds always give a $`\mathbf{z}`$ that passes the verifier's norm test.

## 4. The digest

For a set $`S`$ of at most $`T_{\max}`$ signers, the *exact sum* is

```math
\begin{pmatrix} \hat{\mathbf{D}} \cr \hat{\mathbf{D}}' \end{pmatrix} = \sum_{j \in S} \begin{pmatrix} \mathbf{G}_j \cr \mathbf{G}'_j \end{pmatrix} \mathbf{X}_j .
```

Entry $`(t, g)`$ of the upper block has the number $`e = 16 g + t`$, and entry $`(a, g)`$ of the lower block has $`e = 96 + 6 a + g`$. Rounding keeps 24 of the 46 bits of each coefficient.

```
RoundDown(x):  return floor(Code(floor((x mod Omega) / 64)) / 2^16) + 16 Code(floor(x / Omega))
RoundUp(y):    return 64 Uncode(2^16 (y mod 16)) + Omega Uncode(floor(y / 16)), mod P

Digest(S):
1. Compute the exact sum, with coefficients from 0 to P - 1.
2. For entry e, b < 6 and w < 16, word 96 e + 16 b + w holds in its bits 4 k to 4 k + 3 (k < 16)
   nibble b of RoundDown(coefficient 16 w + k of entry e).
3. Return the 10,272 words of 64 bits (82,176 bytes).

Read(words):   coefficient u of entry e is RoundUp of its six nibbles. Every string of words can be read.
               Entry (1, 5) of the lower block reads as zero.
```

**The relation.** Digits $`(\mathbf{X}_j)_{j \in S}`$ *open* a digest if each lies within its bounds, and each coefficient of the exact sum equals that of the digest, as read, plus a remainder from 0 to $`\rho`$, modulo $`P`$. The digits open the digest that step 3 returns<sup>[Lean](../lean/Digest/Main.lean)</sup>. Honest rounding drops $`l + 64 m`$ with $`l \lt 64`$ and $`m \lt 2^{16}`$. The inner proof's circuit holds $`l`$ in a low or a high digit, and a low one may reach 1,654, so the relation allows $`\rho = 1654 + 64 \cdot 65535`$. A digest has many openings, one opening opens many strings (a coefficient may have up to four), and nothing here says that an opening holds valid signatures. The proof that comes with the digest must show both: that the digits open it, and that Verify_internal accepts $`\mathsf{Unpack}(\mathsf{pk}_j, M'_j, \mathbf{X}_j)`$ for each $`j \in S`$.

## 5. The trapdoor

$`\mathsf{CBD}_1`$ draws each coefficient as one fair bit less another, and $`\mathsf{CBD}_6`$ as the sum of six such draws. In the vectors, the entries of a matrix are drawn row by row from a string of bytes, whose bits are read in pairs, low bit first. The proof draws $`\mathbf{K} \in R_P^{2 \times 16}`$ from $`\mathsf{CBD}_1`$, marks one address, and programs $`H_{\mathsf{mat}}`$ at every address: it draws a uniform stream x and a uniform $`\mathbf{G}`$ afresh, runs Encrypt, and answers with Plant.

```
Encrypt(K, G, marked):  draw E (2 x 2) from CBD_6; return G' = K G + E, plus Lambda I if marked

Plant(x, G, G'):        if MatrixOf(x) is none, return x; else write the 9,216 coefficients, in order,
                        over the low 46 bits of the first kept integers of x

Fits(K, G, G', marked): G' - K G, less Lambda I if marked, has coefficients from -6 to 6

Decode(K, sum of (G_j, G'_j) over S, words):
1. Let X0 have every coefficient of entry (a, g) equal to ceil(B[a, g] / 2).
2. (C, C') = Read(words) + rho / 2 in every coefficient - (sum of G_j, sum of G'_j) X0.
3. Phase = C' - K C.
4. Digit (a, g)[u] = floor(((Phase[a, g][u] + Lambda X0[a, g][u] + floor(Lambda / 2)) mod P) / Lambda).
   Entry (1, 5) is zero.
```

$`\mathbf{K}`$ is a *trapdoor for $`j^\ast`$ in* $`S`$ if its coefficients lie in $`\lbrace -1, 0, 1 \rbrace`$, $`j^\ast \in S`$, $`\lvert S \rvert \le T_{\max}`$, and Fits holds for each $`j \in S`$, with $`j^\ast`$ alone marked. Anyone who is given $`\mathbf{K}`$ can test this.

## 6. Properties

**Decoding.** If $`\mathbf{K}`$ is a trapdoor for $`j^\ast`$ in $`S`$, then every opening of a digest has $`\mathbf{X}_{j^\ast}`$ equal to the output of Decode<sup>[Lean](../lean/Digest/Main.lean#L18 "Digest.Main.decoding")</sup>. To see it, let $`\mathbf{Y}, \mathbf{Y}'`$ be the remainders less $`\rho/2`$. Then

```math
\mathsf{Phase} = \Lambda (\mathbf{X}_{j^\ast} - \mathbf{X}_0) + \sum_{j \in S} \mathbf{E}_j (\mathbf{X}_j - \mathbf{X}_0) + \mathbf{K} \mathbf{Y} - \mathbf{Y}' .
```

The centred digits of one column are at most $`827 + 511`$ in size together, so a coefficient of the noise is at most $`4096 \cdot 256 \cdot 6 \cdot 1338 + (16 \cdot 256 + 1) \rho / 2 = 17{,}013{,}256{,}987`$, which is $`0.814 \cdot \Lambda / 2`$. The bound holds for all digits, errors and remainders in range, with no chance of failure. It must hold for all of them: a proof that is only sound says that some opening exists, and the adversary may have chosen it. The bound stays under $`\Lambda/2`$ up to 5,990 signers<sup>[computed](../code/calc/aggregate/overview.py)</sup>.

**Planting.** MatrixOf returns the planted matrix, or none if the stream gave none, and a uniform matrix planted in a uniform stream leaves the stream uniform<sup>[Lean](../lean/Digest/Main.lean#L19 "Digest.Main.planting")</sup>.

**Hiding.** A test that tells the table of matrices under $`\mathbf{K}`$ from a uniform table yields a distinguisher for decisional Module-LWE, at a loss of a factor 2 (one step for each row of $`\mathbf{K}`$)<sup>[Lean](../lean/Digest/Main.lean#L21 "Digest.Main.hides")</sup>. The instance has rank 16 over $`R_P`$, a secret from $`\mathsf{CBD}_1`$, errors from $`\mathsf{CBD}_6`$ and two samples for each of the $`2^{64}`$ addresses. It shares the polynomial $`X^{256}+1`$ with ML-DSA, and differs in modulus, rank, distributions and number of samples, so it stands on rung 3 of the [ladder of assumptions](../ideas/ground/assumptions.md), the rung of Module-LWE at other distributions or sizes. Its cost is estimated at 297 bits in the classical core-SVP model<sup>[estimated](../security/margins.md#instances)</sup>. Adding $`\Lambda \mathbf{I}`$ at one address leaves a uniform table uniform, so the mark is hidden too.

## 7. The ring form

The same design runs in one ring of degree 4,096, $`\mathbb{Z}_P[X]/(X^{4096}+1)`$. A key has one pair of ring elements in place of $`(\mathbf{G}, \mathbf{G}')`$, and coefficient $`16 u + i`$ of its one digit element holds coefficient $`u`$ of digit $`i`$, with zeros for $`i \ge 11`$. The upper element keeps 32 bits of each coefficient, and the lower one keeps 20 bits at the places of digits.

| | Module form | Ring form |
|-|-|-|
| Digest | 10,272 words | 2,928 words |
| Hiding | Module-LWE, rank 16, degree 256, two steps | ring-LWE, degree 4,096, one step<sup>[Lean](../lean/Digest/Main.lean#L28 "Digest.Main.familyHides")</sup> |
| Remainders allowed, upper and lower | 4,195,894 for both | 25,590 and 67,084,670 |
| Signers, with no chance of failure | 5,990<sup>[computed](../code/calc/aggregate/overview.py)</sup> | 1,988<sup>[Lean](../lean/Digest/Family/Statement.lean)</sup> |
| Signers, with a tail bound on the errors | | 4,096, but for a chance under $`2^{-2800}`$<sup>[Lean](../lean/Digest/Main.lean#L32 "Digest.Main.ringDecodes")</sup> over the draw of the errors |

The remainders are $`1654 + 64 (255 + 119)`$, where 119 is the low byte of the top bit's weight, and $`1022 + 64 \cdot 1048182`$. The tail is a Chernoff bound on the errors of one address, with the secret and the remainders at their worst, summed over $`2^{64}`$ addresses and the 4,096 coefficients. The trapdoor of the ring form is one element from $`\mathsf{CBD}_1`$, with one error from $`\mathsf{CBD}_6`$ and one sample for each address. Ring-LWE stands on rung 4a, the rung of other studied problems, and this instance is estimated at 297 bits in the classical core-SVP model<sup>[estimated](../security/margins.md#instances)</sup>. One [family of statements](../lean/Digest/Family/Statement.lean) covers both forms. The crate of this file implements the module form.

No steps are given for the ring form here. [The ring digest](two-layer-variants.md#1-the-ring-digest) specifies what differs from two-layer Moraine, whose registration and check contain the tests on addresses and caps. Its steps are normative, and its Decode uses the remainders above.
