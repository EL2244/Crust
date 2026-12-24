# Glaze with a centred commitment row

Described here is a variant of [Glaze](glaze.md) that uses an offset, computed from a lattice basis reduced once per key, to move one row of the commitment away from the edges of its rounding intervals. The hints this row no longer needs are spent on the other rows. This allows the hint-consuming part of the nonce to be wider and lowers the number of attempts. Verifiers run unmodified ML-DSA-65, or ML-DSA-87 at the security level of ML-DSA-65. The change requires no additional assumption and no additional round.

## Hints and the width of the nonce

Glaze's cost is measured in attempts, where an attempt is one nonce combined with one challenge. The response equals the nonce plus a shift contributed by the secret key, and to hide that shift the nonce has to be wide enough. Because the number of attempts grows exponentially in the ratio of the shift to the nonce's width, widening the nonce lowers the number of attempts.

ML-DSA hashes the high bits of its commitment. With $`\gamma_2 = (q-1)/32`$, as on ML-DSA-65 and ML-DSA-87, the integers modulo $`q`$ split into 16 rounding intervals of width $`2\gamma_2`$. A coefficient's high bits identify the interval containing it. The verifier does not see the commitment and instead recomputes an approximation of it from the signature. When a recomputed coefficient falls into the neighbouring interval, a hint in the signature moves it back. The format allows up to 55 hints (75 on ML-DSA-87), and one is consumed by each coefficient that the error pushes across an edge of its interval.

In Glaze the commitment is $`\mathbf{w} = \mathbf{A}\mathbf{y} + \mathbf{y}'`$, with the nonce split into two parts. The verifier can recompute $`\mathbf{A}\mathbf{y}`$ but not $`\mathbf{y}'`$. It also lacks $`c\mathbf{t}_0`$, the challenge times the low bits of the public key, which are not included in the public key. Together these two terms form the error. Widening $`\mathbf{y}'`$ hides the key better but pushes more coefficients across edges, which is why the hint budget limits how wide $`\mathbf{y}'`$ can be.

Glaze already mitigates this effect by choosing an offset from a public list of 4,096 short vectors $`\mathbf{u}`$. Every party takes the $`\mathbf{u}`$ for which $`\mathbf{w} + \mathbf{A}\mathbf{u}`$ has the fewest coefficients close to an edge and hashes the high bits of that sum. The coordinator adds $`\mathbf{u}`$ to the response. Picking from a list is limited to finding a favourable draw. In the variant described here, the best offset for one part of the commitment is solved for directly.

## Centring one row as a close-vector problem

The commitment is a column of six polynomials (eight on ML-DSA-87), referred to below as its rows. Consider an offset $`u`$ on the first polynomial of $`\mathbf{y}`$. The response can accommodate about 40,000 on each of its 256 coefficients. This changes row 0 of the commitment from $`\mathbf{w}_0`$ to $`\mathbf{w}_0 + \mathbf{A}_{00}u`$, with $`\mathbf{A}_{00}`$ denoting the top left entry of $`\mathbf{A}`$. The goal is a short $`u`$ placing all 256 coefficients of row 0 close to the centres of their rounding intervals.

The centres are the multiples of $`2\gamma_2`$, and $`q = 16 \cdot 2\gamma_2 + 1`$. Consequently, multiplication by 16 maps the $`k`$-th centre to $`-k`$ modulo $`q`$, which is small. Up to that small term, $`16x \bmod q`$ is 16 times the distance of $`x`$ from the centre of its interval.

It follows that $`u`$ centres row 0 when $`16(\mathbf{w}_0 + \mathbf{A}_{00}u)`$ is short modulo $`q`$ and $`u`$ itself is short. The two conditions amount to a close-vector problem in a 512-dimensional lattice, with 256 coordinates per condition, in which the task is to find a lattice point near a target determined by $`\mathbf{w}_0`$.

Since the lattice depends only on $`\mathbf{A}_{00}`$, it is fixed for a given key and public. [A preprocessing program](../../code/glaze/centred/README.md) reduces its basis a single time using BKZ with block size 20 and stores the reduced basis in a public file of integer tables. Whenever a new commitment is made, each party applies the same integer program to the file. That program is Babai's nearest-plane algorithm, which rounds the target against the reduced basis. From the lattice point it outputs, $`u`$ is obtained. The program is restricted to integers so that honest parties working from a sound file do not round differently. The effect of a hostile file is covered later.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/glaze-centred-row-dark.svg">
  <img src="../../figures/glaze-centred-row.svg" width="640" alt="The 256 coefficients of row 0, by their place between the two edges of their interval. As opened they are spread evenly. After the offset all but about a dozen lie near the centre.">
</picture>

**Figure 1.** Where the 256 coefficients of row 0 sit between the two edges of their rounding interval, before and after the offset. The data are from the first attempt made by the public test described below on a genuine file, for ML-DSA-87 with 17 signers ([the reference program](../../specs/reference/glaze_centred.py)). Each band extends inward from an edge by two standard deviations of the noise. Roughly a dozen positions remain uniform. Vectors of length $`q`$ lie in the lattice, among them $`q`$ times a unit vector. For every such vector left in the basis by the reduction, roughly one position remains uniform.

## Widths and offsets for the remaining rows

After centring, row 0 needs [around one hint](../../proofs/glaze-centred.md#6-measurements), even when its noise is twice as wide. The nonce in Glaze already uses two widths: one for $`\mathbf{y}`$ and one for $`\mathbf{y}'`$. A centred row brings a third width, reserved for row 0 of $`\mathbf{y}'`$ and approximately double that of the other rows. The remaining rows absorb the hints that row 0 no longer needs, and this widens them too.

As before, the remaining rows are handled by selecting among 4,096 offsets, which are assembled from two parts:

- Eight shifts on a second polynomial of $`\mathbf{y}`$. These move all the rows, which is why row 0 is re-centred after each of them.
- 512 rotations of one short lattice vector, which is also kept in the file. The rotations are the vector's products with $`\pm X^e`$ and are as short as the vector. Each rotation changes the other rows but hardly moves row 0 inside its intervals.

The 4,096 come from pairing each of the eight shifts with each of the 512 rotations. By [an estimate from the shape of reduced bases](fewer-attempts.md#centring-one-row-of-the-commitment), centring a second row is out of reach.

## Security for an arbitrary file

Security holds even for a bad file. [The theorem](../../proofs/glaze-centred.md#3-theorem) keeps Glaze's model of static corruption and classical queries. The argument allows the adversary to author the file, and any string of the correct length decodes into some tables.

The proof of Glaze holds only if offset selection has four properties: a public rule, distinct hash inputs, nonzero probability for each allowed challenge, and hash inputs never queried before. The first three hold for any contents of the tables. The fourth holds for any fixed file, and even if row 0 of the honest commitment is revealed. With the offset confined to at most 4,096 values and the other rows still uniform, the hash input cannot be guessed.

The verifier applies its bounds to the finished signature with the offset in it, so a file affects only how often signatures pass them.

The crucial point is the time at which the file is fixed. Glaze prepares nonces prior to signing, collecting them in a pool generated by an MPC run among the signers. A joint coin drawn in that run settles the scores with which corrupt parties enter Glaze's joint test, and Glaze's simulator draws the challenge before that coin. That means the rule which selects the challenge, and with it the file, must be fixed by that point.

The file is known by its hash, which feeds both the seed of the coin and the specification of the MPC run. Key generation does not use the hash, so a file can be created late, lost and replaced with no effect on the key.

## Parameter sets

The binding on the widths is stricter than on the file. Each choice of widths needs dedicated constants for the joint test and a dedicated key check. That check gives each party a ring element $`\kappa`$ for the choice, and $`\kappa`$ shapes both the score and the nonce of that party. A parameter set is a choice of widths and the constants that go with it.

A Glaze key comes either from a dealer, who forms and checks these values, or from key generation without a dealer. Dealt or generated, the key carries a list of parameter sets from one checked table, and the list is fixed before the key is created.

Two floating-point programs can round differently, which is why the key check is one integer program. A shared integer program means an honest party never fails a check that the deal passed. A failure of that kind would be a verdict on its secret, something no simulator is able to compute.

## Public test of the file

A poor file is slow, though not unsafe. Because of this, every party runs a public test of the file, once per parameter set and again when its build changes. The test runs 4,096 attempts with noise drawn from the file's hash, and it accepts the file if a sufficient number of them satisfy the verifier's bounds. A hostile preprocessor might hunt for a poor file that happens to pass. The most such a search can win it is [a small rise in the number of attempts](../../proofs/glaze-centred.md#6-measurements).

The test also protects against disagreement between builds. With hostile tables, the nearest-plane program can be driven into overflow, and in that regime two builds of the program may compute different offsets. In that case two honest parties would choose different challenges, and each would reject the other's proofs. To handle this, the test hashes its 4,096 challenges into the file's identifier. If two builds disagree on a noticeable share of attempts, they are very likely to derive different identifiers for the same file. The two separate before the MPC that makes a pool has handed out any coins, without any party being blamed.

A rarer disagreement can slip through the test. To cover that case, a party also names, in the message carrying its proof, the challenge it used. As a result, such builds lose one block of their pool, and again no party is blamed.

## Costs and gains

By [a cost model](../../code/calc/variants/glaze_centred_costs.py), the gain shows up in bytes sent, which track the number of attempts, and it becomes larger as the group grows. Bytes received drop much less, because the bulk of them is the other signers' proofs.

On the cost side are a file built once per key, one public test per parameter set, and attempts that are slightly slower.

Glaze's exponential growth is left unchanged by the centred row. With ML-DSA-65 at 17 of 25, a signer sends more, by the same model, than in [unaided Moulin](moulin-unaided.md), even with the centred row.

If $`N \gt T`$ and the key is dealt, signing is limited to the signer sets listed at the deal, because the dealer prepares values for each set that may sign. Glaze's [five-round key generation](../../proofs/glaze-keygen.md#6-rules-and-limits) for $`N \gt T`$ can be run for listed sets or for all sets. Within it, from $`T = 13`$ on, a lone party can widen the key without being noticed, to the point where honest sets rarely if ever sign. No run of it may be cloned or replayed. With $`T - c`$ such runs, $`c \gt N - T`$ corrupt parties plant a key known to them, so $`T - 1`$ of them get by with one.

## Implementation rules

Any violation of these rules fails silently. Signatures keep verifying while the key leaks or a forgery becomes possible.

- One parameter set per key check. The $`\kappa`$ a party receives is correct only for a single choice of widths. A pool might draw nonces at other widths yet shape them with that $`\kappa`$. Its signatures still verify, but its released responses reveal to $`T-1`$ signers the direction of the remaining signer's secret at each root of the ring. This is why values tested at a different row of the parameter-set table are refused. A parameter set not in the table could disable the joint test.
- The third width in all three places. The third width appears in three places in the nonce. A build that omits any one of them signs normally, yet its releases reveal the same directions to $`T-1`$ signers. [The specification](../../specs/glaze-centred.md) names the test that catches such builds (section 8), and a build must pass it before it takes a key.
- The file fixed before $`\mathbf{w}`$ is opened. If the coordinator identifies the file after it has seen $`\mathbf{w}`$, it can choose one complete polynomial of the offset. Using that freedom, it searches challenges on the approved message and on a new message until the two lists collide, and the collision produces a forgery. Hence a pool holds on to the file it started with, and an attempt sticks to its single challenge.
- Dealt shares unchanged. A share altered in transit or in storage can expose the key. For that reason shares travel and rest in secret, under a tag whose key the adversary lacks, nobody else writes the store, and every load checks a digest.

## Related work

Following [Rime](../test-split/rime-shorter.md), we use a reduced basis.

The file that always decodes, which a run specification outside key generation identifies by its hash and which a public test checks, comes from [Moulin in blocks](../../proofs/block-sessions.md#5-the-signing-layer). The safety of any file is argued as it was for the joined scalar test. [Selection from a list of offsets is credited separately](open-commitment.md#public-offsets). [*TALUS*](../../references.md#talus), a published scheme, also aims to keep the coefficients of the commitment clear of the edges of their intervals before the challenge is drawn.

None of the lattice tools is new.

- Rounding. Nearest plane was introduced in [[Babai 1986](../../references.md#babai86)]. Rounding with respect to a basis computed once appears in [[Gallant, Lambert, Vanstone 2001](../../references.md#glv01), section 4]. Schnorr's sampling is nearest plane after random moves, and we cite it as restated in [[Buchmann, Ludwig 2005](https://eprint.iacr.org/2005/072), section 3.1].
- Reduction. The preprocessing program runs the reductions of [[Lenstra, Lenstra, Lovász 1982](https://doi.org/10.1007/BF01457454)], [[Schnorr, Euchner 1994](https://doi.org/10.1007/BF01581144)] and [[Seysen 1993](https://doi.org/10.1007/BF01202355)]. In structure it matches BLASter [[Ducas, Pulles, Stevens 2025](https://eprint.iacr.org/2025/774), sections 2.2, 3 and 4.2], with segments in alternate passes and Seysen's step over the full basis. BLASter attributes the segments to Neumaier and Stehlé, and parallelism and the use of Seysen's step to Kirchner, Espitau and Fouque. In a reduced $`q`$-ary basis there are three zones [[Ducas, Espitau, Postlethwaite 2023](https://eprint.iacr.org/2023/1125), section 3.1, after Howgrave-Graham 2007]. The places that stay uniform in Figure 1 are due to one of them, the zone holding the vectors of length $`q`$ that remain in the basis.
- An analogue. In radio precoding, a reduced basis selects an offset to which a receiver working modulo a lattice is blind (Windpassinger, Fischer and Huber, 2004, restated in [[Liu, Ling, Wu 2013](https://arxiv.org/abs/1304.7095), section II-C]).
