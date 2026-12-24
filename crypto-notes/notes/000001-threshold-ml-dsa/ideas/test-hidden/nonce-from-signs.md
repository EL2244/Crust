# A Gaussian nonce from secret signs

Below we explain how Moulin's signers generate a jointly secret nonce that is nearly Gaussian. The computation runs modulo a prime $`P`$, after which the signers switch the nonce to ML-DSA's modulus $`q`$ with no exchange of messages. The construction depends on [the single-scalar test](one-scalar-test.md). An *attempt* in Moulin pairs one nonce with one challenge. Acceptance or rejection of the attempt is decided by a single number $`\theta`$, the log-ratio of the nonce's density as drawn to its density under the shift $`\pmb{\nu}`$ that the key adds to it. For the test to hide the key, no party may know the nonce, and the nonce has to be Gaussian in its 2,816 coordinates, which correspond one-to-one to the coefficients of $`\mathbf{s}_1`$ and $`\mathbf{s}_2`$.

The nonce construction begins with a uniform random sign, the cheapest jointly secret short value we are aware of, and proceeds as follows:

1. one multiplication produces each secret sign;
2. sums of signs, passed through one large linear map that the parties compute locally on their shares, give a near-Gaussian;
3. the result moves from the computation's prime to $`q`$ with no communication.

Most of Moulin's cost lies in these steps. Applied to cubes, the same technique generates keys with the standard distribution. A capacity argument gives a bound on the number of signs that a construction of this kind must spend.

## Why local randomness does not suffice

Alternatively, each party could draw its own coins and derive the nonce from them. Each of the following three approaches of this kind falls short.

- **A sum of Gaussian pieces,** one contributed by each party, works only for small groups. If $`T - 1`$ parties are corrupt, a single piece stays secret, and the sum is $`\sqrt{T}`$ times wider than that piece. As a result, under key-independent simulation, the number of attempts [grows exponentially](../walls/local-nonces.md) with $`T`$. The exponent grows as $`T^{3/2}`$ if the pieces go unchecked, and as $`T`$ if a single joint test runs on proved scores. Here a party's score means the log-ratio computed for that party's piece in isolation ([Glaze](glaze.md)).
- **A sum of uniform pieces** modulo a prime is completely hidden by any single piece, yet it is not short.
- **A function of degree** $`D`$ in local coins that stays short improves only slightly on the sum of Gaussian pieces, in which the secret piece carries a $`1/T`$ share of the variance. Provided that $`2^D`$ times its width stays below the modulus, such a function hides the nonce at most $`D`$ times better, with variance as the measure.

Unless the degree grows until $`2^D`$ times the width exceeds the modulus, local coins are not enough. Below that degree, [a design must open something](../walls/joint-nonces.md), use oblivious transfer, encrypt, deal nonces in advance or assume an honest majority. Moulin takes the first option and opens squares.

## Secret signs from opened squares

We compute modulo an odd prime $`P`$ and denote a secret-shared value by $`[a]`$. The protocol runs as follows:

1. sample a uniform $`[a]`$;
2. obtain $`[a^2]`$ using one multiplication;
3. open $`a^2`$ and abort if the result is zero.

Because the square determines $`a`$ up to its sign, $`[a]/\sqrt{a^2}`$ is a uniform secret $`\pm 1`$ for a fixed public square root.<sup>[Lean](../../lean/Moulin/Gadgets/Main.lean#L5 "Moulin.sign_uniform")</sup> Modulo 7, for instance, the square 2 is consistent with $`a = 3`$ and with $`a = 4`$. Division by the root 3 maps these to $`1`$ and $`-1`$ respectively.

A single honest party is sufficient, because its share makes $`a`$ uniform regardless of the other shares. Since opening exposes all of $`a`$ except its sign, each opened square hides exactly one bit. This technique is due to [Damgård et al., 2006](https://doi.org/10.1007/11681878_15). A bit follows as $`(1 + \text{sign})/2`$.

Certain distributions are exact sums of a small number of signs. Half the sum of four signs, for example, has the distribution of a coefficient of an ML-KEM-768 or ML-KEM-1024 key. This is how a committee generates the keys for [timelocks](../seeds/timelocks.md). [Kraitsberg et al., 2018](https://eprint.iacr.org/2018/1034) took the same approach, building binomial secrets from shared random bits. A wide Gaussian, by contrast, has to be approximated.

## Approximating a Gaussian: moment matching and mixing

By the standard needed here, which must hold over $`2^{60}`$ attempts, a simple sum of signs is a poor approximation to a Gaussian.

We measure the distance one degree at a time. For a single coordinate, we divide its density by the Gaussian density and expand the ratio in Hermite polynomials, which are orthogonal with respect to the Gaussian. Since an exact Gaussian has ratio 1, each coefficient beyond degree 0 quantifies a departure from it. The coefficient of degree $`k`$ is zero when the moments up to order $`k`$ agree with those of a Gaussian. Moment matching handles the low degrees and mixing handles the high degrees, so every coefficient ends up small (Figure 1).

**Moment matching.** To each coordinate goes one independent *entry*, which a small circuit computes from 14 signs and 7 bits, a total of 21 signs. The entry is formed by adding two terms:

- a weighted sum of the 14 signs;
- another weighted sum of those same signs, times the count of ones among the 7 bits.

Without the product term, a sum of signs would have tails that are too light, and the product term thickens them. We pick the 28 integer weights, a pair attached to each sign, to bring the Hermite coefficients of degrees 4, 6 and 8 below $`2^{-30}`$.<sup>[computed](../../code/calc/moulin/hermite.py)</sup> For differential privacy, [Dwork et al., 2006](https://doi.org/10.1007/11761679_29) (section 3) obtained Gaussian noise from simple sums of shared coins.

**Mixing.** An attempt's test depends on the nonce $`\mathbf{x}`$ only through its inner product with the shift $`\pmb{\nu}`$. Each of these inner products must be close to Gaussian, and the central limit theorem says that a sum of many independent entries is. A *block* groups four attempts and holds $`4 \cdot 2{,}816 = 11{,}264`$ entries. The block's entries are multiplied by a Hadamard matrix (a $`\pm 1`$ matrix whose rows are orthogonal). We build ours as the Kronecker product of two Hadamard matrices, of orders 44 and 256.

On shares a linear map costs nothing, since every party applies the matrix to the shares it holds. In the result $`\mathbf{x}`$, each coordinate is a sum of 11,264 independent entries. Once the low degrees are cleared, a coefficient of degree $`k`$ up to 24 is reduced by a factor near $`11264^{k/2 - 1}`$, in line with the central limit theorem.

**A final secret sign.** Every coordinate of $`\mathbf{x}`$ is also multiplied by a secret sign. If the sign were left out, the matrix would be a mere rotation, one that the tests could undo. A block's four tests look at $`\mathbf{x}`$ along four shifts. If those shifts lined up with one column of the matrix, then taken together they would read a single entry, which is distinctly non-Gaussian. In the game of the rejection theorem below, it is the adversary who chooses the shifts. In that game, without the sign, a block of four accepted attempts has a divergence of $`2^{-18}`$, but the theorem allows $`2^{-58}`$ before its root. An adversary can then distinguish real responses from simulated ones after about $`2^{26}`$ blocks.<sup>[measured](../../code/calc/security/attacks-moulin-no-last-sign.py)</sup> With the sign in place, every direction draws evenly on all the entries, as the randomized Hadamard transform of [Ailon and Chazelle, 2006](https://doi.org/10.1145/1132516.1132597) does.

Computing one coordinate involves $`14 + 7 + 1 = 22`$ squares and two multiplications, the first inside the entry and the second for the final sign. The standard deviation of a coordinate of $`\mathbf{x}`$ is $`\sigma_x \approx 687{,}000`$.

Random number generation already uses this recipe. Mixing by a Hadamard matrix followed by sign flips appears in [Rader, 1969](https://archive.org/details/DTIC_AD0695042), and [Thomas, 2013](https://cas.ee.ic.ac.uk/people/dt10/research/thomas-13-table-hadamard-rng.pdf) first matches moments up to order 8. We depart from both on two points: our entry needs few multiplications, and we give a proof of the bound below.

Figure 1 puts the construction next to a simple sum of an equal number of signs, 21.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/moulin-mix-dark.svg">
  <img src="../../figures/moulin-mix.svg" width="640" alt="Distance from a Gaussian by degree of the Hermite expansion. A plain sum of 21 signs is off by 2 to the minus 6 at degree 4, and by 2 to the minus 19 after mixing. Matched weights clear degrees 4 to 8, the Hadamard mix clears the higher degrees, and together they bring every degree under 2 to the minus 47.">
</picture>

**Figure 1.** Distance from a Gaussian at each degree of the Hermite expansion, shown for a simple sum of 21 signs and for the matched entries, each before and after the Hadamard mix. All values are exact rational computations for a single coordinate, with 11,264 entries in the mix.<sup>[computed](../../code/calc/moulin/hermite.py)</sup>

## Modulus switching on additive shares

The computation is carried out modulo $`P`$, a prime that must leave room for $`\theta`$ and for the MACs on shares. ML-DSA works modulo $`q`$.

Party $`i`$ holds a share $`\mathbf{x}^{(i)}`$ modulo $`P`$, and modulo $`P`$ the shares sum to $`\mathbf{x}`$. Reducing them directly modulo $`q`$ does not work, because as integers their sum is $`\mathbf{x}`$ plus an unknown multiple of $`P`$.

Multiplying by $`q/P`$ would map that multiple of $`P`$ onto a multiple of $`q`$, but it would also squeeze $`\mathbf{x}`$ down to nothing. The fix is to multiply the shares first by a large $`\Lambda`$. $`\Lambda`$ is set so that the net effect of the two steps is to divide $`\mathbf{x}`$ by a small number $`2g`$. The quotient $`\mathbf{x}/2g`$ is the part of the nonce that the test examines.

The condition for this is $`P = 2gq\Lambda + 1`$. Our choice is the 44-bit prime $`P = 240 \cdot 2^{13} q + 1`$, which has this form for each *scale* $`g`$ in use, with $`\Lambda = 240 \cdot 2^{12}/g`$.

We use $`[a]_P`$ for the residue of $`a`$ in $`[0, P)`$, and $`\bar{\mathbf{y}} = (\mathbf{y}, \mathbf{y}')`$ for the pair made of both parts of the nonce, whose widths must differ. Party $`i`$ multiplies its share by $`\Lambda`$ and reduces the product modulo $`P`$ to its residue. It multiplies that residue by $`q`$ and adds its *dither* $`\mathbf{e}^{(i)}`$, a secret Gaussian belonging to that party, whose purpose the next section explains. The last step divides by $`P`$ and rounds:

```math
\bar{\mathbf{y}}^{(i)} = \left\lfloor \frac{q\ [\Lambda \mathbf{x}^{(i)}]_P + \mathbf{e}^{(i)}}{P} \right\rceil \bmod q .
```

The sum of the values $`[\Lambda\mathbf{x}^{(i)}]_P`$ is $`\Lambda\mathbf{x} + P\mathbf{j}`$ for some unknown integer vector $`\mathbf{j}`$. Multiplying by $`q/P`$ maps $`P\mathbf{j}`$ to $`q\mathbf{j}`$, which is zero modulo $`q`$, and $`q\Lambda/P`$ agrees with $`1/2g`$ up to a factor $`1 - 1/P`$. Modulo $`q`$ the sum of the $`\bar{\mathbf{y}}^{(i)}`$ is therefore $`\mathbf{x}/2g`$ apart from two error terms: the dithers divided by $`P`$, and each party's rounding error, which is at most one half.<sup>[Lean](../../lean/Moulin/Correct/Main.lean#L5 "Moulin.lift_sums")</sup>

A small example: $`q = 5`$, $`g = 1`$, $`\Lambda = 3`$ and $`P = 31`$, and no dither. Give $`x = 4`$ the shares 20 and 15 modulo 31. Times 3 modulo 31 these become 29 and 14. Times $`5/31`$ they become 4.68 and 2.26, which round to 5 and 2. Their sum, 7, is 2 modulo 5, in agreement with $`x/2g = 2`$.

The technique is FHE's modulus switching, transplanted to additive shares. In the case of two parties and a value that scales to almost an integer, scaling and rounding locally is exact with high probability ([Dodis et al., 2016](https://eprint.iacr.org/2016/272), Lemma 3.2; [Boyle, Kohl and Scholl, 2019](https://eprint.iacr.org/2019/129), section 3.1). Because a nonce can afford small errors, the method here works for any number of parties.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/moulin-lift-dark.svg">
  <img src="../../figures/moulin-lift.svg" width="640" alt="Shares modulo P sum to the value plus an unknown multiple of P. Scaling by q over P maps the ruler of length P onto the ruler of length q, so each multiple of P lands on a multiple of q and vanishes. Each party adds a dither and rounds.">
</picture>

**Figure 2.** Multiplying by $`q/P`$ maps the unknown multiple of $`P`$ (in the picture $`2P`$) onto a multiple of $`q`$.

The two parts of the nonce are scaled differently, with $`g = 5`$ for $`\mathbf{y}`$ and $`g = 20`$ for $`\mathbf{y}'`$. This way one distribution of $`\mathbf{x}`$ produces both widths. A dither comes from every signer, and the variance of the sum is that of the tested part plus those of the dithers. Table 1 shows the total for 17 signers in its last row.

| | $`\mathbf{y}`$ | $`\mathbf{y}'`$ |
|-|-|-|
| scale $`g`$ | 5 | 20 |
| deviation of the tested part $`\mathbf{x}/2g`$ | near 68,700 | near 17,200 |
| deviation that one dither adds | 11,432 | 1,810 |
| deviation of the sum with 17 dithers | 83,000 | 18,700 |

**Table 1.** Scales and deviations with up to 40 signers.<sup>[computed](../../code/calc/moulin/params.py)</sup>

## A Rényi-divergence bound for the approximate nonce

Because the dither serves two purposes, the proof divides the dither of one honest party into two Gaussian parts.

- One part [makes <b>w</b> nearly uniform given <b>x</b>](open-commitment.md#the-commitments-of-rejected-attempts). Here $`\mathbf{w}`$ is the commitment from which the challenge is hashed, which means the challenge is chosen with no knowledge of the tested value.
- The other part, $`\pmb{\epsilon}`$, with variance $`\sigma_x^2/160`$ in the units of $`\mathbf{x}`$, smooths out the fine structure that a sum of signs leaves in $`\mathbf{x}`$.

For the small errors that remain, the kind of bound matters. Statistical distance cannot absorb them over $`2^{60}`$ attempts, because distances accumulate and our test, even in the best case, is exact only to within a relative $`2^{-41}`$ per attempt.<sup>[proof, Lemma 6](../../proofs/moulin-signing.md#5-the-commitment-and-the-test-games-3-and-4)</sup> A [Rényi divergence](../ground/proof-recipe.md) can absorb them, because in search games like forgery it is enough for probabilities to remain close in ratio ([Bai et al., 2018](https://eprint.iacr.org/2015/483); [Prest, 2017](https://eprint.iacr.org/2017/480); for imperfect rejection, [Devevey et al., 2022](https://eprint.iacr.org/2022/1249)).

**The rejection theorem.** The theorem compares a real game with a simulated one. From the single-scalar test it takes the log-ratio $`\theta`$ for the shift $`\pmb{\nu}`$ that the key adds to $`\mathbf{x}`$, a bound $`B`$ on the length of this shift in units of $`\sigma_x`$, and a public rate $`p_0`$. In every attempt, a computationally unbounded adversary picks, without seeing $`\mathbf{x}`$, a test and a shift $`\pmb{\nu}`$ whose length is at most $`B\sigma_x`$. The real game accepts with probability close to $`p_0 e^{\theta}`$ and afterwards releases $`\mathbf{x} + \pmb{\nu} + \pmb{\epsilon}`$; the simulated one accepts with probability $`p_0`$ and afterwards releases $`\mathbf{x} + \pmb{\epsilon}`$. On rejection, nothing further is revealed. After at most $`2^{60}`$ attempts, every event $`\mathcal{E}`$ satisfies

```math
\Pr\nolimits_{\text{real}}[\mathcal{E}] \le 1.0021 \Pr\nolimits_{\text{simulated}}[\mathcal{E}]^{511/512} + 2^{-139}.
```

Its assumptions are uniform signs, an exactly normal $`\pmb{\epsilon}`$, and tests as accurate as [the window test](one-scalar-test.md#security). Within a block the four attempts share their entries, which makes them dependent, and the theorem handles them jointly. $`B`$ may be set separately for each block, subject to $`B \le 0.06273`$, which lets a single application of the theorem cover the parameters for up to 40 signers as well as those for up to 128.<sup>[Lean](../../lean/Moulin/Statement/Rejection.lean#L118 "Moulin.Rejection.Claim"), [proof](../../proofs/moulin-rejection.md)</sup>

**Security loss.** Forgery is one such event $`\mathcal{E}`$. The exponent $`511/512`$ loses 0.002 bits per bit of advantage, turning $`2^{-128}`$ into $`2^{-127.7}`$. The additive $`2^{-139}`$ is a statistical term of another kind and does not decrease along with the lattice terms. Per block it comes to $`2^{-199}`$, and because each of the $`2^{60}`$ attempts may use a different block, $`2^{60} \cdot 2^{-199} = 2^{-139}`$.

## Key generation from opened cubes

Applied to cubes, the same technique generates the key. Because 3 divides $`P - 1`$, a nonzero cube $`a^3`$ has three cube roots. Opening the cube and dividing $`[a]`$ by a public root produces a uniform secret cube root of unity. [Cascudo and Schnyder, 2021](https://eprint.iacr.org/2020/183) (section 4) do the analogous step for the $`r`$-th power with $`r`$ an odd prime.

On the three roots of unity, any function is a polynomial of degree two. Hence a trit, a uniform value in $`\lbrace -1, 0, 1\rbrace`$, is a linear function of $`[a]`$ and $`[a^2]`$. From two trits $`j_0, j_1`$ one gets $`j_0 + 3j_1`$, uniform on $`[-4, 4]`$ as in FIPS 204.<sup>[Lean](../../lean/Moulin/Gadgets/Main.lean#L7 "Moulin.key_standard")</sup> Consequently, prior to a key test and a range test on the opened public vector, both of which come at no cost to the reduction, the public key is a sample of the MLWE instance underlying ML-DSA-65.<sup>[proof](../../proofs/moulin-signing.md#2-the-theorem)</sup>

Squares yield one bit per multiplication and an approximate Gaussian, while cubes yield one trit per two multiplications and an exact distribution.

## A lower bound on the number of signs

Each attempt uses 22 signs on each of its 2,816 coordinates, for a nonce total of $`22 \cdot 2{,}816 = 61{,}952`$ signs. Against a dishonest majority, in which all but one signer may be corrupt and no helpers take part, this places Moulin at megabytes per signature.<sup>[computed](../../code/calc/moulin/costs.py)</sup>

The sum of the nonce's hidden part and one honest dither has to be close to Gaussian. If the dither is viewed as a channel adding Gaussian noise to the hidden part, the hidden part requires at least the capacity of this channel, in bits per coordinate:

```math
\tfrac12\log_2\left(1 + \sigma_{\text{hidden}}^2/\sigma_{\text{dither}}^2\right)
```

For the widths in Table 1 this comes to roughly 3 bits.<sup>[computed](../../code/calc/bounds/squares-moulin.py)</sup> As each opened square hides one bit, under key-independent simulation [the squares must supply this capacity](../walls/opened-squares.md) in every signature. This amounts to 2.95 signs per coordinate, or 2.86 with the parameters for up to 128 signers. The bound is valid under Moulin's test for nonces that are bounded as Moulin's are and are fixed before their tests by independent batches of at most 32 attempts, over $`2^{59}`$ passes in at most $`2^{60}`$ attempts. It binds security proofs that cover the zero key and one unit key in each polynomial (a key whose only nonzero coefficient is a $`\pm 1`$ there), and that lose up to 10 nats with a simulator at shift zero or up to 0.68 nats with any key-independent simulator.<sup>[proof](../../proofs/lower-bounds/squares-moulin.md#4-the-real-test-and-a-whole-dither)</sup>

We spend 22 signs per coordinate on every attempt. With 17 signers a fraction 0.57 of attempts sign, which brings a signature to 39 signs per coordinate. This leaves at most a factor of 13.2 to gain at these widths. If rejected attempts use up their signs as well, so that no two attempts share signs, the factor becomes 7.5. With the zero key, whether an attempt is accepted does not depend on the nonce. In that case a rejection reveals nothing, an acceptance reveals no more than the signs of that attempt, and every attempt needs the full count.<sup>[proof](../../proofs/lower-bounds/squares-moulin.md#4-the-real-test-and-a-whole-dither)</sup>

The figure of 22 comes from a block of four attempts mixing only 11,264 entries, which forces each entry to match the low moments already. With larger blocks, more entries are mixed and fewer signs are needed.

- [A distribution that shares signs along lines](signs-on-lines.md) uses 8.4 signs and two multiplications per coordinate, with blocks of 238 attempts, but requires a public coin that no party can bias by retrying.
- An honest majority can afford [a wider dither](signs-on-lines.md#honest-majority), and then 5.7 signs are enough, in blocks of 240.
- Without a coin and in blocks of 32, a majority can [draw the two parts apart](moulin-lighter-layer.md#replacing-signs-with-noise), from 9 and 14 signs under much wider dithers, giving 11.7 on average. With [more weights](../../specs/moulin-lighter-layer.md#appendix-full-weights) the figure is 10.7, and for this version only the rejection theorem is proved.<sup>[Lean](../../machine/quorum-65/lean/Model/Lighter/Block.lean "Lighter.block65, block87, block44")</sup>
- It is not known whether any distribution with four to six signs per coordinate in small blocks exists.

In the limit of a vanishing hidden part, the nonce consists entirely of the dithers, and the design reduces to local rejection, as used in [Rime](../test-split/rime.md).

## Limitations

- **Single-use nonces.** An attempt is used for a single message and a single challenge, after which it is erased, because two responses on one nonce reveal $`\mathbf{s}_1`$. An attempt that is listed twice or left unspent exposes the key in the same way.<sup>measured: [online](../../code/calc/security/attacks-moulin-unaided-online.py), [leaks](../../code/calc/security/attacks-signer-leaks.py)</sup>
- **Dithers accumulate.** When all but one party are corrupt, any party may be the honest one, and for this reason each party adds a full dither. Summed, the dithers widen $`\mathbf{z}`$ and consume more of the hints that a signature may carry. In simulations with ideal nonces, a Moulin attempt against a dishonest majority succeeds with probability 0.58 at 3 signers, 0.57 at 17, 0.50 at 67 and 0.35 at 128.<sup>[computed](../../code/calc/moulin/rates_long.py)</sup>
- **Unchecked dithers.** A corrupt party may replace its dither with any vector. Since this happens before it sees $`\mathbf{w}`$, the party can spoil an attempt but learns nothing. If one fixed vector replaces its dither, none of 16 attempts signs, no party aborts, and no refused response is opened.<sup>[measured](../../code/calc/security/attacks-moulin-unaided-cover.py)</sup> To identify the cheater, one of two additional mechanisms is needed: an audit by cut and choose ([honest majority](moulin-majority-identify.md), [dishonest majority](moulin-unaided-identify.md)), or [a dither fixed by a later coin](moulin-unaided-named.md#forcing-the-dither), so that the party cannot choose it (a sketch).
- **Random-oracle programming.** The proof around the theorem programs a random oracle. For models, Lean extends it to quantum random-oracle queries. Moulin against a dishonest majority requires more than this, as its preprocessing is a multiparty computation. The extension covering the pairwise shared keys and two pads, and the channels, coin tosses and reference string inside the preprocessing, is a paper argument, like the extension to adaptive corruption.<sup>[proof](../../proofs/adaptive-quantum-moulin-unaided.md)</sup>

## Nonce generation in other designs

- [Graupel](graupel-seed.md) derives a nonce of the same kind from an encrypted seed. Each party evaluates one generator under FHE so that only a joint coin has to be sent, and this relies on further assumptions.
- [Moulin with an honest majority](moulin-majority.md) draws the same signs on Shamir shares. At 17 of 25, a sign there costs 1.78 field elements of 44 bits, roughly ten bytes.<sup>[computed](../../code/calc/moulin/majority-costs.py)</sup> The honest parties jointly supply the variance of one dither, rather than each adding a full one.
- [Gyre](../test-opened/wrapped-response.md) uses a nonce that is uniform modulo $`q`$. Sharing such a nonce costs nothing, and Gyre spends its effort on bit decompositions instead.

Serac, Frazil and Yedoma operate on seeds, in which setting a gate on shared bits costs one bit.

- [Serac](serac.md#sampling-the-shared-nonce) hides $`\mathbf{w}`$ and requires only 1,280 coordinates. Each is drawn from a table; six bits are then lifted by squares to a ring modulo $`2^{17}`$, and the modulus is switched as described above. This costs each of $`2f + 1`$ parties 186 bits per coordinate, where $`f`$ is the number of corrupt parties.<sup>[estimated](../../proofs/serac.md#6-rows-and-costs)</sup> Serac keeps an untested nonce for a later attempt, under fresh noise.
- [Frazil](frazil.md#generating-the-nonce) opens $`\mathbf{w}`$. It draws all 2,816 coordinates by the same method, from two tables, at an average of 150 bits each.<sup>[estimated](../../proofs/frazil.md#6-rows-and-costs)</sup>
- [Yedoma](yedoma.md#design) requires the uniform nonce of the standard, and derives the nonce's bits from a uniform residue with its top three bits opened.

[The comparison of preprocessing mechanisms](preprocessing-ladder.md) places these approaches next to one another.

For the part of the dither that makes $`\mathbf{w}`$ nearly uniform, we rely on the result of [Gentry, Peikert and Vaikuntanathan, 2008](https://eprint.iacr.org/2007/432) (Lemma 5.2) that the syndrome of a wide Gaussian is nearly uniform.

## Files

[Specification](../../specs/moulin-signing.md) (sections 3.1 and 4), [proof](../../proofs/moulin-signing.md), Lean ([the nonce](../../lean/Moulin/Statement/Nonce.lean), [the lift](../../lean/Moulin/Statement/Lift.lean), [rejection](../../lean/Moulin/Statement/Rejection.lean)), [code](../../code/moulin/core).
