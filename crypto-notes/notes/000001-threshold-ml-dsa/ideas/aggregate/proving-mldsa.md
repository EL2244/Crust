# Proving stock ML-DSA signatures in a hash-based proof

An [aggregate](aggregate.md) is a proof, with SHAKE evaluated inside the circuit, that the FIPS 204 verifier accepts many stock signatures, by which we mean signatures of unmodified FIPS 204. The techniques described here let a hash-based proof check thousands of such signatures each second. Verification involves two kinds of work, namely polynomial products modulo $`q`$ and Keccak on bits. Either one is inexpensive in its native field and costly in the other. For this reason each signature is committed once, as bits, and the proof is split into two halves. In the Boolean half the bits are read over binary fields and the hashing is run. In the ring half those same bits are read as integers modulo $`q`$, and the polynomial equations are checked. The [cross-field link](../published/published-aggregation.md), a short check, establishes that the two halves read identical bits. It operates in the exponent of a binary field and has a dedicated section further down.

Verification of a signature $`(\tilde{c}, \mathbf{z}, \mathbf{h})`$ goes through these steps. ExpandA expands the key's 32-byte seed into the matrix $`\mathbf{A}`$, while SampleInBall derives the challenge polynomial $`c`$ from the hash $`\tilde{c}`$. From $`\mathbf{t}_1`$, the high part of the key, the verifier computes $`\mathbf{w}' = \mathbf{A}\mathbf{z} - c\mathbf{t}_1 2^d`$. UseHint rounds every coefficient of $`\mathbf{w}'`$ to a multiple of $`2\gamma_2 = (q-1)/16`$, taking the adjacent multiple instead wherever the hint bit is set. Hashed together with $`\mu`$, a hash of key and message, the result must reproduce $`\tilde{c}`$. In addition, $`\mathbf{z}`$ must be short and $`\mathbf{h}`$ may contain no more than 55 ones ([ML-DSA](../ground/mldsa.md)). The Boolean half is given the hashes and the rounding, and the ring half the equation for $`\mathbf{w}'`$.

Earlier work already splits proofs between two fields. [Zhang and Zhang, 2026](https://eprint.iacr.org/2026/2936) link two commitments through parity checks. [Abou Haidar et al., 2026](https://eprint.iacr.org/2026/2472) keep the hash apart from the ring relation when proving a single signature. The [Hekate](https://github.com/oumuamua-labs/hekate) code and [Alloul, 2026](https://eprint.iacr.org/2026/2739) also prove batches with SHAKE included. Note 000012 proves [one ML-DSA-87 signature under a hidden key](../../../000012-pq-zcash/notes/signing/stock-mldsa-proof.md) inside a private proof, which is itself verified by the recursive proof of a payment. The setting here has public keys and many signatures.

[Two-layer Moraine](moraine-two-layer.md) aggregates by means of two proofs, of which the one operating on the signatures is the subject here. This inner proof is long but quick to generate. It is verified by a second, short proof, the outer proof, which executes the inner proof's verifier as a binary circuit and is described in [a separate page](outer-proof.md). Alongside the verifier's equations, the inner proof checks an [extractable digest](extractable-digest.md), a lattice hash of the signatures from which a security proof is able to decode a single signature.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/aggregate-slot-dark.svg">
  <img src="../../figures/aggregate-slot.svg" width="640" alt="One signature is committed once as bits. The Boolean half reads seven bits of each coefficient of w' and h and runs UseHint, SHAKE and SampleInBall. The ring half reads the bits of z, w', h and c as integers through a link in the exponent and checks the ring equation and the digest.">
</picture>

**Figure 1.** One signature as it appears in the inner proof, with each square a single committed bit of one coefficient and 64 bits to a word. The ring half checks two equations, the verifier's and the digest, and consults the hint solely for the digest. Dark discs indicate rounding and the hash.

## Proof-system background

The prover commits to a large table by encoding it with a Reed-Solomon code and hashing the codeword into a Merkle tree. The table can equally be viewed as a polynomial, its multilinear extension. This polynomial has degree one in each variable, and at the bits of $`i`$ it takes the value of entry $`i`$. When the table has two entries $`a_0, a_1`$, the extension is the line $`a_0(1 - x) + a_1x`$. Later, a proximity test shows that the committed word is close to a codeword. The same test opens the table at a random point, reporting the value of this polynomial there.

A sumcheck reduces a claim about a sum over all positions of the table to such an opening, in as many rounds as there are variables. A zerocheck is a sumcheck whose purpose is to show that the constraints all vanish. GKR strings sumchecks together layer by layer through a circuit, and the circuit's inner layers are never committed.

A random challenge is drawn in each round, and an unlucky challenge may let a false claim pass. This small chance is each round's soundness error. The target for it is $`2^{-218}`$. The [two-layer theorem](moraine-two-layer.md#security), which bounds a forger of two-layer Moraine, is why the target is so strict. That bound contains a term for the inner proof, counted as many times as there are keys, in a reduction that also replays all the honest parties' work. For an ideal hash that term follows from the per-round error, and [a premise](../../security/recursion-inner-game.md#the-premise) carries it over to the real hash. A round that does not meet the target gets a proof of work (grinding) at its end. A cheating prover repeats that work at each fresh draw of the challenge, so one bit of grinding compensates for one missing bit.

## The exact relation

The signature is never revealed, and its bytes are not parsed anywhere in the circuit. All the proof asserts is that some triple $`(\tilde{c}, \mathbf{z}, \mathbf{h})`$ passes the verifier's checks. This statement is the exact relation. Nothing more is needed, because a passing triple has a unique encoding. Three observations keep the relation small.

### Ranges from bit weights

The standard requires that each coefficient satisfy $`\lvert z \rvert \le 524091`$. Suitably weighted bits encode a range with no comparison. Three bits of weights 1, 2 and 2 are an example: their subset sums are the integers from 0 to 5 and no others. For $`z + 524091`$ we use twenty bits, with weights $`1, 2, \dots, 2^{18}`$ and $`523895`$. Every integer from 0 to $`2 \cdot 524091`$ is a subset sum of these weights, and no other integer is.<sup>[computed](../../code/calc/aggregate/notes.py)</sup> Any setting of the twenty bits gives a $`z`$ in range, with no comparison to prove.

### UseHint from seven bits

UseHint reads seven bits: five that place $`w'`$ on a coarse scale, the hint, and one flag. At first sight, rounding $`\mathbf{w}'`$ is a division by $`2\gamma_2`$. But $`q = 32\gamma_2 + 1`$, so a multiplication by 32 brings the quotient into the low bits.

Placed on a circle, the residues modulo $`q`$ are cut into 32 intervals of width $`\gamma_2`$. Interval $`i`$ is the set of $`w' = i\gamma_2 + r`$ with $`1 \le r \le \gamma_2`$. Between them the intervals cover all residues but 0. The congruence $`32\gamma_2 \equiv -1`$ gives $`32w' - 1 \equiv (31 - i) + 32(r - 1)`$. The five low bits identify the interval, and the upper part locates $`w'`$ inside it. For a coefficient $`w'`$ with hint bit $`h`$ we decompose

```math
32w' - 1 \bmod q = a + 32a', \qquad 31 - a = 2j + e, \qquad a \lt 32, \quad e \in \lbrace 0, 1 \rbrace .
```

Here $`a = 31 - i`$, so $`2j + e`$ is the index $`i`$ of the interval in which $`w'`$ lies, and $`a'`$ gives its position in that interval. Consecutive multiples of $`2\gamma_2`$ are two intervals apart, which puts $`w'`$ between the multiples $`j`$ and $`j + 1`$ of $`2\gamma_2`$. The bit $`e`$ indicates the nearer of the two, and the hint exchanges them. The identity $`\mathsf{UseHint}(h, w') = j + (e \oplus h) \bmod 16`$ holds for all $`2q`$ pairs of hint bit and coefficient.<sup>[computed](../../code/calc/aggregate/notes.py)</sup>

The decomposition determines $`a`$ uniquely only if $`a + 32a'`$ is smaller than $`q`$. The upper part is split as $`a' = a'' + x`$. Eighteen bits, weighted in the way shown above, give $`a'' \lt \gamma_2`$, and $`x`$ is a flag. The flag matters only for $`w' = 0`$, the residue that belongs to no interval. The circuit accepts $`x = 1`$ only when $`a = 0`$, and $`a + 32a' \lt q`$ then holds whether or not the flag is set. Seven bits reach the Boolean half: the five bits of $`a`$, the hint and the flag. The eighteen bits of $`a''`$ stay in the ring half.

### Ten Keccak permutations per signature

The hash with the most permutations is ExpandA, which needs 150. Both it and the 15 permutations that hash the key to the 64 bytes $`tr`$, the starting point of $`\mu`$, are taken out of the proof. In two-layer Moraine, [key registration](moraine-two-layer.md) expands and hashes every key a single time, outside any proof, and commits to the result. [Longfellow](https://datatracker.ietf.org/meeting/125/materials/slides-125-cfrg-longfellow-zk-00)'s circuit for one signature also leaves ExpandA out.

Three hashes stay inside the proof. Each uses one permutation for every block of 136 bytes. The block counts are one or two for $`\mu`$, seven for $`\tilde{c}`$, and one or two for SampleInBall. With the minimum number of blocks for each, the total is nine permutations. A tenth permutation handles the second block of either $`\mu`$ or SampleInBall.

This makes ten permutations enough for every formatted message of up to 207 bytes, with the size measured as FIPS 204 hashes it, header and context string included. A message of at most 71 bytes goes into the first block of $`\mu`$. That leaves the tenth permutation to SampleInBall and lets it read 264 bytes. Past 71 bytes, the limit for SampleInBall is 136 bytes, below the 221 that Appendix C of FIPS 204 sets as the least bound for an implementation. The probability that an honest signature goes beyond this limit is below $`2^{-140}`$,<sup>[computed](../../code/calc/aggregate/spec-numbers.py)</sup> and any signature that does is excluded.

Per signature, everything above occupies one slot of 8,064 committed words ([layout](../../specs/aggregate-inner-proof.md#4-oracles-and-the-start)). Because every constant is multiplied by a selector bit, a slot that is zero throughout, selector included, is valid, and nothing has to be filled into unused slots.

## Keccak over binary fields with committed rounds

The Keccak state consists of 25 lanes of 64 bits, laid out as five rows of five lanes. One permutation applies 24 rounds to this state. The state after every round is committed as part of the witness. With that, four of a round's five steps become affine maps on committed bits. The remaining step, chi, is where all the products occur. To each lane it adds the bitwise product of the next two lanes in its row, with one of those two negated. A single zerocheck of the kind used in Spartan ([Setty, 2019](https://eprint.iacr.org/2019/550)) spans all slots, rounds and lanes.

Three published techniques make it fast.

- With a univariate skip ([Gruen, 2024](https://eprint.iacr.org/2024/108), section 5.1), the six variables that index the bits of a lane are handled as one variable of higher degree. This disposes of them in a single round while every value is still a bit, which keeps the prover's inner loop in byte arithmetic.
- When bits are summed under weights that are linearly independent over $`\mathrm{GF}(2)`$, the sum is zero only if every bit is zero. This lets fixed weights take the place of some of the zerocheck's random coordinates ([Dao and Thaler, 2024](https://eprint.iacr.org/2024/1038)). Our design follows the proof system [Binius64](https://www.binius.xyz/blueprint/backend/ands), which joins this with the univariate skip on 64-bit words in the 256-element field that AES uses.
- Because every slot uses the same circuit, the linear part consists of a single matrix the size of one slot. Flock ([Bünz, Rothblum and Wang, 2026](https://eprint.iacr.org/2026/1329)) takes the same approach.

A row of chi holds five products of neighbouring lanes, and one identity lowers this count to two. Each lane $`i`$ is scaled by a field element to give $`\mathsf{L}_i`$. The elements are chosen so that the five products receive weights linearly independent over $`\mathrm{GF}(2)`$, and one sum tests all of them. In characteristic 2 one has

```math
\sum_{i \bmod 5} \mathsf{L}_i \mathsf{L}_{i+1} = (\mathsf{L}_2 + \mathsf{L}_4)(\mathsf{L}_0 + \mathsf{L}_3) + (\mathsf{L}_1 + \mathsf{L}_2)(\mathsf{L}_0 + \mathsf{L}_1) + \mathsf{L}_1^2 ,
```

and a square is linear in the bits. As a result, two products are enough for five ANDs.<sup>[computed](../../code/calc/aggregate/notes.py)</sup> It is an instance of a classical result: a quadratic form in five bits needs no more than two products, that is, half the number of bits rounded down (Mirwald and Schnorr, 1992, recalled in section 3 of a [CHES 2016 paper](https://www.iacr.org/archive/ches2016/98130222/98130222.pdf)).

## Ring equations checked at one point

In each slot, the ring half verifies the six rows of $`\mathbf{A}\mathbf{z} - c\mathbf{t}_1 2^d - \mathbf{w}'`$, together with a seventh row binding the slot's $`tr`$ to the registered key. Its other job is the digest, which expresses each signature in small digits $`\mathbf{X}_j`$, multiplies these by a public matrix $`\mathbf{G}_j`$ of the key, and adds the results across signers to form 107 polynomials $`\mathsf{D}`$.

A native verifier multiplies polynomials with the number-theoretic transform (NTT). Inside the proof no NTT is proved, and one quotient is shared by all ring equations. Products of polynomials are expanded without reduction, and the equations are summed with random weights into one polynomial of degree 510. Unless the weights were unlucky, divisibility of that polynomial by $`X^{256} + 1`$ implies that all equations hold.

After receiving the quotient from the prover, the verifier tests the identity at a random point of the extension field $`\mathbb{F}_{q^9}`$ of degree 9. The proof for zkDilithium, a variant of Dilithium, makes the same test in degree 6 for one signature ([Policharla et al., 2023](https://eprint.iacr.org/2023/414)). The field has about $`2^{207}`$ elements, which puts the error probability of a test at this degree at about $`2^{-198}`$, and 21 bits of grinding close the gap.<sup>[computed](../../specs/aggregate-inner-proof.md#11-round-errors)</sup> A sumcheck over the slots reduces what is left to claims of two kinds. Claims on the committed bits are resolved by [the link](#linking-bits-to-integers-in-the-exponent). The 18 values that depend on the registered keys are resolved as [the section on keys](#registered-keys-as-an-exact-codeword) explains.

The digest is computed modulo $`qq'`$, for a second prime $`q'`$ of the same size, since it needs a modulus of 46 bits. An equation that holds modulo each prime also holds modulo $`qq'`$, so the same program runs twice on the same bits, once with each prime. The 107 sums also need committed bits. These come from 64 slots kept spare with no key, whose bits for $`\mathbf{z}`$ hold the sums instead. Rounding the digest saves bytes and adds no constraint. The high bits of each sum appear in the statement, and the low bits are kept in the witness.

## Linking bits to integers in the exponent

The ring half works with integers, whereas the committed values are bits in characteristic 2, where $`1 + 1 = 0`$. Integer arithmetic can be encoded in the exponent of the multiplicative group of $`\mathrm{GF}(2^{256})`$. As an example, 13 is 1101 in binary, and for a random $`g`$, $`g^{13} = g^8 \cdot g^4 \cdot g`$. For an arbitrary exponent, each bit $`a_i`$ chooses a factor,

```math
g^{a} = \prod_i \left( 1 + a_i (g^{2^i} + 1) \right), \qquad a = \sum_i 2^i a_i ,
```

which is a product of terms of low degree in the committed bits, proved with GKR. When $`a_i = 1`$, the two ones cancel and leave the factor $`g^{2^i}`$. When $`a_i = 0`$, the factor is 1.

The output of the ring half is a set of claims, each asserting that a weighted sum of committed bits takes a stated value modulo a prime. Over the integers, such an equation $`a \equiv a' \pmod q`$ is rewritten as $`a = a' + qu`$ with a committed $`u`$, and the check is $`g^a = g^{a'} (g^q)^u`$, with $`g`$ drawn at random as a challenge. If the two sides differ and lie below $`2^{60}`$ or so, the check can pass only when $`g`$ is a root of a nonzero polynomial of that degree, an event of probability about $`2^{60}/2^{256} = 2^{-196}`$. Adding 22 or 23 bits of grinding reaches the target of $`2^{-218}`$.<sup>[computed](../../code/calc/aggregate/round-errors.py)</sup> Nine random bases check the nine coordinates of an element of $`\mathbb{F}_{q^9}`$ within one product.

The method comes from integer multiplication in Binius ([Irreducible, 2024](https://www.irreducible.com/posts/integer-multiplication-in-binius)). It also serves as a link in BitZ ([Bloemen et al., 2026](https://eprint.iacr.org/2026/2141)) and edaBitE ([Baum and Beckmann, 2026](https://eprint.iacr.org/2026/2473)). MPC answers the same need with edaBits, random integers shared both as a value and bit by bit ([Escudero et al., 2020](https://eprint.iacr.org/2020/338)).

The inner proof uses the link a second time, to lighten the outer proof. In that proof, the verifier of the inner proof runs as a binary circuit, and its thousands of products in $`\mathbb{F}_{q^9}`$ would dominate that circuit. Instead, the inner prover commits to the verifier's arithmetic in the form of a table. Each row of this arithmetic table claims that some value plus a multiple of the prime equals a sum of products of other rows. One sumcheck in the exponent tests all rows. With the table committed, the inner verifier reads, hashes and multiplies in binary fields and performs no arithmetic modulo $`q`$.

The wiring, a record of which rows feed which, is also a large fixed table. Its value at one random point is needed by the inner verifier, which does not compute it. The inner verifier accepts the value on trust and forwards the point and the value as a [deferred claim](moraine-two-layer.md), to be tested natively by the final verifier.

## Registered keys as an exact codeword

A registered key occupies 112 kB, stored as rows of 256 coefficients: 37 rows hold the expanded key and 72 hold its digest matrix $`\mathbf{G}_j`$, which has 36 polynomials modulo each of $`q`$ and $`q'`$.<sup>[computed](../../code/calc/aggregate/notes.py)</sup> Registration encodes every row as a Reed-Solomon codeword modulo $`q`$ and $`q'`$ and commits to them all under a single Merkle tree. An honest party built that commitment, or else any holder of the list can rebuild it. Hence the key list is an exact codeword and needs no proximity test, as Fractal observes of its honestly generated index ([Chiesa, Ojha and Spooner, 2020](https://eprint.iacr.org/2019/1076), proof of Theorem 8.2).

The ring check needs no more than one random linear combination of the registered rows, to which the prover commits. Because the commitment is to the coefficients of the combination, anything the prover sends determines a codeword. A wrong codeword matches the true one on a fraction of positions that cannot exceed the code's rate (message length over codeword length), which here lies between $`2^{-8}`$ and $`2^{-4}`$. Each query opens a single position of the key tree, which supplies the true value, and compares the two codewords at that position. Using 25 to 50 queries and 17 to 19 bits of grinding brings the error under $`2^{-218}`$.<sup>[computed](../../code/calc/aggregate/round-errors.py)</sup> A closing sumcheck binds the combination to the 18 key-dependent values left over from the ring check.

## Cost and comparison

Together, the two layers prove 683 ML-DSA-65 signatures with a 60.9 kB proof, generated in 3.6 s on 8 threads and verified in 0.78 ms. A single outer proof over four inner proofs covers 10,923 signatures in 77.9 kB,<sup>[measured](../../benchmarks/designs/moraine-two-layer.md)</sup> and the total proving time is 10.1 s.<sup>[computed](../../code/calc/aggregate/notes.py)</sup> Table 1 places our proofs alongside two from the literature.

| Prover | Scheme | Signatures | Proof | Proving time | Check |
|-|-|-|-|-|-|
| inner proof alone, with its digest | ML-DSA-65 | 683 | 820 kB | 0.43 s, 8 threads | 8.6 ms, or in circuit |
| both layers | ML-DSA-65 | 683 | 60.9 kB | 3.6 s, 8 threads | 0.78 ms |
| both layers, four inner proofs | ML-DSA-65 | 10,923 | 77.9 kB | 10.1 s, 8 threads | 1.4 ms |
| [Zhang and Zhang, 2026](https://eprint.iacr.org/2026/2936) | ML-DSA-44 | 32,768 | 1.6 MB | 2.7 s, 16 cores | no time cited |
| Geode ([Alloul, 2026](https://eprint.iacr.org/2026/2739)) | ML-DSA-87 | 65,536 | 6.8 MB; 8.3 MB with a quantum bound | 11 min or more | above native |

**Table 1.** The first three rows use the module digest, registered keys and distinct messages, on an Intel server with AVX-512; all their figures except the 10.1 s are measured.<sup>[measured](../../benchmarks/designs/moraine-two-layer.md)</sup> Proving times exclude set-up and add up all proofs on one machine: the 10.1 s is four times the longest inner proof with its check, plus the outer proof.<sup>[computed](../../code/calc/aggregate/notes.py)</sup> Checks are warm, on one thread, except for the inner proof's check, which is timed once per run in a pool of 8 threads; in two-layer Moraine that check runs inside the outer circuit instead. Zhang and Zhang ran on AVX2. We cite no machine for Alloul's times.

Security levels differ between rows. Each round of our outer proof has error probability $`2^{-142}`$, and the level, 128.5 bits of classical work, is set by collisions of 256-bit digests ([Table 1 of the proof](../../proofs/aggregate.md#9-concrete-security)). NIST takes collisions of a 256-bit hash as the reference for category 2, yet [our quantum bounds](../../security/margins.md#lists-aggregates-and-seeds) reach only category 1, short of ML-DSA-65's category 3. Alloul gives, for the larger proof, a probability of failed extraction under $`2^{-129}`$ at $`2^{64}`$ quantum queries, a much stronger bound.

Zhang and Zhang's own figures at ML-DSA-44 show them proving faster than we do. For the comparison we treat each of our threads as a core and use signatures proved per core-second as the measure. Registration is excluded from our times; it requires 2.2 s for 1,024 keys and 20 to 21 s for 16,128.<sup>measured: [1,024](../../benchmarks/designs/moraine-two-layer.md#wall-register-t683-n1024-f682-form-module-threads8-messages-one), [16,128](../../benchmarks/designs/moraine-two-layer.md#wall-register-t10923-n16128-f10922-form-module-threads8-messages-one)</sup>

- Relative to both layers at 10,923 signers, their rate in signatures per core-second is five to six times ours, and their proofs use seven times as many bytes per signature. At ML-DSA-87 they remain 3.7 times faster.<sup>[computed](../../code/calc/aggregate/notes.py)</sup>
- Compared with both layers at 683 signers, their rate is 32 times that of our smallest proofs, or 9 times that of two-layer Moraine's [fast parameters](moraine-two-layer.md#performance). At a much larger batch, their 49 bytes per signature come in under our 89.<sup>[computed](../../code/calc/aggregate/notes.py)</sup> The outer proof, at 3.1 of the 3.6 s, accounts for most of the gap in speed.
- Our inner proof, without the outer layer, is more than three times slower than theirs at 683 and 10,923 signers, and 2.4 times slower at 4,032, the count at which its slots are full.<sup>[computed](../../code/calc/aggregate/notes.py)</sup> Their rate is 764 signatures per core-second (496 at ML-DSA-87).<sup>[computed](../../code/calc/aggregate/notes.py)</sup> Their design resembles our [lattice aggregate](lattice-aggregate.md) more than it does the inner proof.

General-purpose proving is considerably slower. A zkVM proves that a conventional program executed correctly, with its cost measured in processor cycles. A developer's [profile of a zkVM guest](https://medium.com/@phillyj1026/building-a-zero-knowledge-verifier-for-dilithium-signatures-ntt-gadget-implementation-in-sp1-6c50ab262836) shows 5.6 million cycles per signature (the rows themselves sum to 1.1 million). For a post-quantum zkVM, Magnetar ([Setty, 2026](https://eprint.iacr.org/2026/2423)) for instance, the reported rate on a laptop is between 7 and 13 million cycles per second.

## Limitations

- The tables must encode the standard exactly. Each shortcut above is another detail to get right, and forgery under every key can follow from [one circuit fault](aggregate.md). A slot circuit that omits the rows tying $`c`$ to SampleInBall, for example, still accepts every honest object ([run](../../code/experiments/attacks-moraine/variants/flat-gap-1.out)). The [proof of the rounds](../../proofs/aggregate-rounds.md#10-what-does-lean-cover) spells out which tables and rounds Lean covers. For the claim that the tables in the code equal those models, part of the evidence is testing.
- An honest key list is a precondition. The bound presumes that registration built the key codeword, which a verifier either recomputes or trusts. A second assumption of the theorem is that no proposer chooses the [salt](moraine-two-layer.md#the-protocol), a random input to the hash of the inner proof, and there is no way to test a drawn salt. For a salt hashed from the list, the argument against quantum attackers passes through a variant of the [inner game](moraine-two-layer.md#security), and that variant is not known to reduce tightly to the game.
- The error of $`2^{-218}`$ is proved under the assumption of uniform challenges. In the code, the challenges are the output of a hash that runs inside the outer circuit. Applied there, the bound [supports a heuristic](moraine-two-layer.md) but proves no step of the two-layer theorem. Against quantum attackers, that theorem is conditional on [a second heuristic](moraine-two-layer.md#limits), concerning the record of queries to the hash that the outer proof uses as its oracle.
- The provers' code has tests for completeness but no proof of it.
- Speed varies with vector units and memory. No theorem covers the vector kernels. In one process, registering 16,128 keys and proving 10,923 signatures once reaches a peak of 8.9 GB, and the portable build of the verifier checks 683 signers on one message in 30 ms.<sup>[measured](../../benchmarks/designs/moraine-two-layer.md)</sup>

## Further material

- Each round is set out in the [specification of the inner proof](../../specs/aggregate-inner-proof.md), and each bound in the [round errors](../../proofs/aggregate-rounds.md#9-the-inner-proof).
- The circuits, the provers, the verifier and a reference verifier written from the specifications are in the [code](../../code/aggregate/).
- The [outer proof](outer-proof.md) makes the opposite choices. This proof is long, and that one is short.
- [Unregistered keys](unregistered-keys.md) do away with registration, and ExpandA and its permutations go back into the slot.
- The [lattice aggregate](lattice-aggregate.md) needs no link in the exponent: one commitment, read modulo 2 and modulo $`q`$, links the two halves with no further protocol.
