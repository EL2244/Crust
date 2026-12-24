# Two further sources for opened powers

Below are sketches of two ways to generate the fresh hidden values that [Graupel with opened powers](graupel-powers.md) consumes. One relies on sparse noise under ring-LPN, and the other derives the per-epoch seed from Graupel's generator. Readers are assumed to know [Graupel](graupel.md) and [Graupel with opened powers](graupel-powers.md).

- **Sparse noise** expands a few hidden terms into many values. Together with a smaller ring after the message, it aims at less work for a signer set that signs many times.
- **A seed from arcs** has Graupel's generator produce the epoch's seed. Nothing is uploaded by any party, and starting a new signer set is cheap.

## Sources in Graupel with opened powers

[Graupel](graupel.md) evaluates the signer under homomorphic encryption. A ciphertext holds many values, one per *slot*. Every slot in [Graupel with opened powers](graupel-powers.md) begins with a hidden value $`u`$. The parties decrypt and publish a power of $`u`$, termed the *opened power*. The power conceals a root of unity, which encrypted look-up tables read. For security, $`u`$ must be pseudorandom even given every opened power.

We use *source* for the step that fills ciphertexts with fresh values $`u`$. A source works epoch by epoch, an *epoch* being a run of signatures by one signer set. In opened powers, the signers upload and check an encrypted seed every epoch. Each slot afterwards squares an inner product of that seed with public values. Most of the work lies in this source.

Since the later steps read nothing but $`u`$, any source can be used that meets these three conditions:

- its outputs are pseudorandom even given all of them;
- each output is used at most once;
- zero outputs cause no harm. A zero $`u`$ has a zero power, which the opening reveals.

The setting is unchanged from opened powers, with $`T`$ of $`N`$ parties signing, $`T - 1`$ static corruptions plus a corrupt coordinator, a dealer, and the unmodified FIPS 204 ML-DSA-65 verifier. Two hypotheses about the circuit are unresolved. With these sources, they have to extend over more steps.

For either source, the key-switching keys can be arranged in two ways. A cycle like Graupel's needs circular security. [A chain of keys](graupel-seed.md#assumptions-closer-to-ml-dsa), in which each step switches to a new key, leaves no cycle but makes the public table of keys several times larger.

## Outputs from sparse noise

### Construction

The construction starts from four long polynomials $`e_0, \dots, e_3`$ over a large field. Each is divided into equal segments, and every segment holds a single nonzero term at a hidden position. Noise of this form is known as *regular*, and its *weight* is the number of terms in the four polynomials combined. Three of the polynomials are multiplied by public random polynomials $`h_1, h_2, h_3`$, which make up the *code*, and all four are added:

```math
e_0 + h_1e_1 + h_2e_2 + h_3e_3 .
```

Assuming ring-LPN (learning parity with noise over a ring), this sum is pseudorandom. Hence its values can fill the slots as the outputs $`u`$, with each of the three conditions satisfied. Every sum draws fresh noise in all four polynomials, so no bound is needed on the number of samples per secret. If three of them were kept from sum to sum, enough sums would give them by linearization. Each party marks an output as used when it first takes it. Each party also derives the code itself, by hashing a name of the sum that is fixed only after the upload described below. A code supplied by the coordinator can leave the opened powers with a few values only. Nothing leaks from an opened zero, which is only one value of a pseudorandom sum.

### Computing a draw under encryption

The hard part is to compute this sum under encryption while hiding the positions of the terms.

The ciphertext ring has degree 65,536. A plaintext is a polynomial in $`X`$ with 16,384 coefficients, a quarter of that degree, just as for opened powers. The noise polynomials must be longer than this, and a second variable $`Z`$ accordingly ranges over ciphertexts; one sample of the noise, a *draw*, fills 256 ciphertexts with outputs.

At weight 256 a polynomial has 64 terms and so 64 segments, with four ciphertexts to a segment. A term has $`2^{16}`$ possible positions, with 14 bits naming a coefficient among 16,384 and 2 bits naming one of the four ciphertexts.

There are four steps in computing a draw.

1. *Constants.* In each epoch the signers make one checked upload, and that upload feeds three draws. Adding a ciphertext to its image under $`X \mapsto -X`$, or taking the difference of the two, pulls the even coefficients of its plaintext apart from the odd ones, and further automorphisms split these again. When the splitting is done, each of the 16,384 coefficients, a hidden *constant*, has a ciphertext to itself. This is how [Angel et al., 2018](https://eprint.iacr.org/2017/1142) expand a query.
2. *Bits.* The square of a constant is opened, but the constant's sign is not, and that hidden sign defines a hidden bit $`b_j`$.
3. *Terms.* For a bit of 1 the factor $`1 + b_j(X^{2^j} - 1)`$ is $`X^{2^j}`$, and for a bit of 0 it is 1. Multiplying such factors together gives a monomial whose position is hidden; for the bits 1, 0, 1 the product is $`X \cdot 1 \cdot X^4 = X^5`$. A term is positioned by 16 bits, and one additional constant acts as its coefficient. This constant is never squared, since a known coefficient gives a linear equation for its segment. Every constant has one role in one draw and serves once.
4. *Outputs.* Each party evaluates the four polynomials with $`Z`$ set to a 256th root of unity, carrying out one evaluation for every ciphertext of outputs, and applies the code there. The roots used here are powers of $`X`$. Multiplication by a power of $`X`$ permutes coefficients and changes signs and has no other effect, so it introduces no encryption noise.

### Checking the opened squares

In step 2 the coordinator could report a false square. The value $`b_j`$ is then not a bit, and under one of the two signs its factor can vanish at chosen slots. For this reason the squares are checked before any output is opened.

Opened powers already use this check, in which random linear combinations of the differences between reported and true values are multiplied by hidden multipliers. The multipliers in this case are further constants. None of them is ever squared, because opening a square would make a multiplier known up to sign. The weights of the five combinations come from a joint random challenge after the report, the results are committed before they are opened, and each multiplier serves one check.

### Cost

Each of a term's 16 bits requires roughly three key switches: one to split off its constant, one to square it and one to multiply its factor in. Step 4 multiplies only by public values and needs no key switch. It follows that placing the terms accounts for most of the work in a draw, while computing more outputs from each draw adds comparatively little. Sparse noise is consequently well matched to long draws and, by extension, to signer sets that sign many times. However, it leaves the uploads and their check in place: every epoch has a slow start, and the check contributes an error term to the bound.

## A seed without uploads

### Motivation

Uploads break Graupel's rule that a party decrypts only what it has computed. Beyond that, they need a second shared key and a check of their own.

An alternative source for the epoch's seed is [Graupel's generator](../../security/generator.md). The generator arranges the residues modulo 769 around a circle, and an encrypted look-up locates the *arc* holding a hidden residue. When the residue is written between $`-384`$ and $`384`$, the quarter of $`[0, 384]`$ in which its absolute value lies encodes two hidden signs.

### One look-up per epoch

A coin identifies the epoch. The public table holds a long-term encrypted seed. From it each party forms 30,720 residues and runs the arc look-up once over them. The encrypted seed of an epoch is thus a public function of the table and the coin, which anyone can rebuild. So each signer adds a freshly drawn piece of its own to the coin, checks that this piece is in it, and serves only an epoch that it began itself and still holds in memory. An epoch run again on an old coin repeats its nonces, and one nonce under two challenges reveals the key.

The generator works modulo 769 and the later steps modulo $`769^4`$. For those steps the signs are lifted to the modulus $`769^4`$, and in lifted form they are the epoch's seed. The lift must be exact: digits left above a sign would depend on the keys, and opened powers would show them. Each party hashes all public vectors itself, from the epoch's name and coin, and for an output also from its kind and number, so that no two outputs of a seed ciphertext share their vectors. The look-up and the lift happen once per epoch. They require a ring of twice Graupel's degree, and that ring's keys account for most of the public table.

The remaining steps are those of opened powers: inner products with the epoch's seed, opened powers and look-up tables. The difference is in the modulus: $`769^4`$ is a prime power, which has one advantage and two drawbacks.

### Lifting through the opening

Modulo 25 the unit 2 factors as $`7 \cdot 11`$, with 7 a fourth root of unity and 11 congruent to 1 modulo 5. In 16, the fourth power of 2, the 7 cancels and the 11 is laid bare, and the quotient of 2 by the public 11 is 7.

The same split exists modulo $`769^4`$, where a unit is a 768th root of unity times a number congruent to 1 modulo 769. An opened power makes the second factor public, and division by that factor leaves an exact root of unity. No further lift is needed.

In the main form, 256th powers are opened and the tables read 256 cells. Tables that read all 768 cells open the 768th power. Its lowest digit in base 769 is always 1, just as 16 is 1 modulo 5, and that digit need not be sent.

### Zero outputs

A 769th of all values is zero modulo 769. Such a zero shows up in the opened power, and there is no root to extract from it. A ciphertext of 15,360 slots would contain close to 20 such zeros.

The fix is to make $`u`$ a norm. Graupel's slots contain pairs $`\varphi = \varphi_0 + \varphi_1\sqrt{-7}`$. The norm $`\varphi_0^2 + 7\varphi_1^2`$ can vanish modulo 769 only when both components do, for $`-7`$ is not a square modulo 769. That is why we let $`u`$ be the norm of an inner product with the seed. A zero then turns up in only one ciphertext in 39. A ciphertext with a reported zero is dropped, and a spare, opened and checked in the same batch, stands in for it by a fixed rule. An unreported zero fails the check.

The argument for norms goes through the same step as the one for squares. In the square case, the errors $`\pm 1`$ both have square 1. In the norm case, all four errors $`\pm 1 \pm \sqrt{-7}`$ have norm 8. The reduction takes an LWE sample with such an error $`e`$ and scales it by a uniform unit $`g`$. The inner product comes out as $`ge`$, and its norm, 8 times the norm of $`g`$, is known to the reduction, so norms of inner products are pseudorandom under module-LWE of degree 2 with binary errors.

The signs fill two seed ciphertexts, two signs to a slot, and 1,920 slots make one secret of rank 1,920. As in the square case, errors like these tolerate few samples, so a cap limits each seed ciphertext to 25 ciphertexts of outputs. The signs of the seed included, that makes about 26 samples per unknown. The first quarter holds one residue more than the others, and an inner product that is no unit shows an equation on the seed. The reduction takes each such case as one known entry, which lowers the rank by about five in the mean.

### Errors in the top digit

Written in base 769, a value has four digits. A false value reported by the coordinator can differ from the true one in the top digit only; in that case the difference is a multiple of $`769^3`$. The check multiplies such a difference by a hidden multiplier, and the product can assume only 769 values. As a result, a single random combination is less likely to detect the error than it is modulo a prime. The probability that one combination misses such an error is approximately $`2/769`$, compared with $`2/P`$ modulo a prime $`P`$. With 16 combinations the chance of a miss comes to roughly $`2^{-137}`$, matching what the four of opened powers give modulo a 36-bit prime. Our choice is 23, which brings it to about $`2^{-197}`$.

Graupel's *lock*, the encrypted value from its generator that carries the bit of the rejection test, is shaped by the same fact. In a fresh lock a coordinate carries nine bits, and the test bit enters only through the top digit, so the bit cannot be read from a lock left closed. The lock's multipliers are coefficients of an unopened ciphertext of norms, and half of these coefficients repeat the others up to sign. The lock uses only the free half: the difference of two coordinates with one multiplier would show the [token](graupel-turns.md#tokens-in-place-of-released-strings) of a rejected attempt.

### A variant under a new assumption

The argument for norms relied on a single property of the errors, namely that they share a common norm, which is a unit modulo 769. $`\mathbb{Z}[\zeta_7]`$ contains 224 short elements $`e`$ with $`e\bar{e} = 58`$: the products $`\pm\zeta_7^if_1f_2f_3f_4`$, where $`f_1 = \zeta_7 + \zeta_7^2 + \zeta_7^4`$, the others are $`\zeta_7^2 - \zeta_7 - \zeta_7^5`$ and its images under $`\zeta_7 \mapsto \zeta_7^2`$ and $`\zeta_7^4`$, and each factor may be conjugated. We refer to these as *errors of one norm*. Since each of them spans three slots, the secret needs rank 1,280 rather than 1,920, and the work goes down. This set has no known reduction, which places this variant on rung 4b.

## Security

Assumptions are ranked in rungs. Rung 3 is MLWE at other distributions or sizes, 4a is another studied problem, and 4b is a premise with no known reduction.

- *Sparse noise.* The generator is ring-LPN with regular noise, which sits at rung 4a. As we have not estimated its hardness at this weight, it has no more support here than 4b.
- *Seed from arcs.* The signs depend on LWE modulo 769 of Graupel's kind, in dimension 511 (rung 3). The norms depend on module-LWE of degree 2 with binary errors at roughly 26 samples per unknown. Formally this is rung 3, but no reduction is known at this number of samples.
- *Both.* On a chain of keys the encryption is ring-LWE (4a), with no written bound, and on a cycle it is circular security (4b).

Only a sketch of the argument is given. It uses the games of opened powers plus one extra step that replaces the outputs by fresh values.

- *Sparse noise.* After the upload check the constants are uniform, and the opened squares leak nothing about their signs. Next, ring-LPN replaces each draw by uniform outputs. The hybrid over all draws, at most seven in each of $`2^{54}`$ epochs, loses 57 bits.
- *Seed from arcs.* Because each party decrypts only what it has computed, Graupel's games remove the keys. After that, LWE modulo 769 makes the signs fresh and module-LWE does the same for the norms. The hybrid over the sixteen secrets of each of $`2^{54}`$ epochs loses 58 bits.

## Cost

The point of comparison is [Graupel](graupel.md) itself on a chain of keys. It also has no cycle and sends fewer bytes than either source. Any advantage of the sources must therefore lie in other respects.

- For a signer set that signs many times, *sparse noise* aims at less work and a smaller public table. Some of what it gains over the uploaded seed is due to a smaller ring after the message, an option equally available to the uploaded seed.
- *The seed from arcs* aims at a smaller saving in work. Unlike the uploaded seed, it does without a second shared key. Beyond that, its only gains are a first signature for a new signer set that is cheaper in bytes and rounds, a smaller *online error* (the part of the bound that is fixed or grows only with the number of runs), and some bytes per signature. This makes it a good match for signer sets that change often.

For both sources, opened powers make up most of the bytes. One power is opened per look-up, and each table entry needs two look-ups. With one look-up per entry these openings would be halved, but it is an unresolved question whether a table for a single look-up can satisfy the certificate of the rejection theorem. [Power classes](graupel-power-classes.md), a form of Graupel without opened powers, retain Graupel's byte count but require a much larger table and an assumption at sizes that no study covers.

## Limitations

- **No full hardness estimate for either generator.** The weight of the sparse noise is not taken from a published figure for this security level. The public lattice estimator covers neither ring-LPN nor algebraic attacks on binary errors with few samples. For the arcs, at this number of samples BKW is cheaper than the lattice attacks, at 415 bits by [an idealized count](../../code/calc/margins/arcs_bkw.py) versus 473 in gates ([output](../../code/calc/margins/arcs_bkw.out)). The weight 256, the rank 1,920 and the cap of 25 are therefore placeholders, and all costs depend on them. Anyone who later solves one draw or one seed learns its nonces and the key.
- **The look-up tables and the circuit are open.** The sketch assumes look-up tables that match the scales of each prime and, on 768 cells, satisfy the certificate of the rejection theorem. The two hypotheses of opened powers have not been settled, and with these sources they must cover more steps.
- **The signer's records of used outputs are held in memory.** An epoch serves one signer set, and a restart loses it. If the only honest signer is cloned within an epoch, the copy repeats a nonce, which reveals the key.
- **The setting requires a dealer.** No dealerless key generation is given for these sources.
- **The model is narrow.** The sketch covers static corruption and classical queries only. A single cheater can waste epochs, draws and attempts, and is not identified.

## Related work and approaches that fail

[Boyle et al., 2019](https://eprint.iacr.org/2019/448) expand short seeds under homomorphic encryption; sparse noise is one such expansion. It uses the same assumption as [silent squares](silent-squares.md), another sketch that derives squares from ring-LPN, here without leakage and with two clauses that we add: up to five named terms of the noise may be set to zero, and a segment spans several ciphertexts of a draw.

Other sources fail, for three recurring reasons.

- Because a mask or seed linear in long-term secrets adds its samples to theirs, it provides no expansion.
- The parties could hold shares of every monomial of a long-term seed and compute powers directly, with no ciphertexts. However, there are as many monomials as linearization needs to recover the seed, so they run out precisely at the point where linearization becomes possible.
- Pairwise correlation functions do without ciphertexts, yet at the rates estimated by [Hasler and Reisert, 2025](https://eprint.iacr.org/2025/2002) (Table 2) they require gigabytes per partner and minutes per attempt.
