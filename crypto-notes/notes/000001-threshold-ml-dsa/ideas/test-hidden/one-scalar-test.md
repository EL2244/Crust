# The single-scalar rejection test

A group can run ML-DSA's rejection step on secret-shared values with one six-byte message from each party, sent after the message is known. The sections below show how. It uses results from [what the verifier leaves free](../ground/mldsa.md) and [opening the whole commitment](open-commitment.md).

An ML-DSA signer withholds $`\mathbf{z}`$ unless a test on secret values passes. After a failure it begins another *attempt*, and an attempt pairs one nonce with one challenge. The standard signer, FIPS 204 as published, checks the 1,280 coefficients of $`\mathbf{z}`$ against one bound and the low parts of the 1,536 coefficients of $`\mathbf{w} - c\mathbf{s}_2`$ against another. That is 2,816 tests, and when the secrets are shared [each is a secure comparison](exact-tests.md). (After $`\mathbf{t}_0`$ is published, the test on $`c\mathbf{t}_0`$ involves no secret values. The number of hints is public as soon as $`\mathbf{z}`$ is, and we test it at that point. A signer whose proof receives its signatures from a standard signer [must test it before](../walls/rung-one-costs.md#statistical-closeness-to-the-standard-signer).)

The verifier cannot observe how the nonce was sampled, and that permits a Gaussian nonce. Gaussian rejection is decided by a single scalar $`\theta`$, which is linear in values that can be prepared before the message is known. The biased coin it sets is tossed by opening one masked scalar. This test is the basis of [Graupel](graupel.md), [Serac](serac.md), [Frazil](frazil.md) and all forms of [Moulin](moulin-unaided.md).

## Gaussian rejection as a function of one scalar

Begin with one coordinate. The nonce $`y`$ comes from a Gaussian with deviation $`\sigma`$, the secret shift is $`\nu`$, and $`z = y + \nu`$ is the response. The density of the response is proportional to $`e^{-(z-\nu)^2/2\sigma^2}`$, while the target is the density with the shift removed, $`e^{-z^2/2\sigma^2}`$. The ratio between them is $`e^{\theta}`$, where $`\theta = -(2y\nu + \nu^2)/2\sigma^2`$. A signer that accepts with probability proportional to $`e^{\theta}`$ releases $`z`$ with the unshifted distribution, for any value of $`\nu`$. The step is that of [Lyubashevsky, 2012](https://eprint.iacr.org/2011/537).

Across many coordinates the exponents sum. A second part of the nonce, $`\mathbf{y}'`$, masks $`c\mathbf{s}_2`$ so that the whole commitment $`\mathbf{w}`$ can be opened. Denote the deviations of the two parts by $`\sigma_1`$ and $`\sigma_2`$. The *log-ratio* is then

```math
\theta = -\frac{2\langle \mathbf{y}, c\mathbf{s}_1\rangle + \lVert c\mathbf{s}_1\rVert^2}{2\sigma_1^2} - \frac{2\langle \mathbf{y}', c\mathbf{s}_2\rangle + \lVert c\mathbf{s}_2\rVert^2}{2\sigma_2^2}.
```

$`B`$ is a bound on the length of the shift, expressed in deviations of the nonce, and $`\theta`$ is then approximately normal with deviation $`B`$ or less. For groups of 40 signers or fewer, the FIPS 204 verifier, left unchanged, accepts nonces wide enough to make $`B`$ equal 0.052. Even over $`2^{60}`$ attempts, $`\theta`$ hardly ever passes $`9B`$, equal to 0.47, and below that value $`e^{\theta}`$ is under about 1.6. The test can then accept with probability slightly over half of $`e^{\theta}`$ while keeping that probability below 1. It lets through 0.59 of attempts, about three times the pass rate of the standard tests.<sup>[computed](../../code/calc/moulin/params.py)</sup> The check on the number of hints turns away a few more attempts, bringing the rate to 0.57 at 17 signers.<sup>[computed](../../code/calc/moulin/rates_long.py)</sup> In larger groups, noise contributed by the signers accounts for part of the width the verifier allows. Table 1 shows the parameters for such groups.

| | up to 40 signers | up to 128 signers |
|-|-|-|
| bound $`B`$ on the shift | 0.052 | 0.063 |
| $`9B`$, which $`\theta`$ hardly passes | 0.47 | 0.56 |
| $`e^{\theta}`$ stays under about | 1.6 | 1.76 |
| share of attempts that pass our test | 0.59 | 0.53 |

**Table 1.** The two parameter sets. Each pass rate is about three times that of the standard tests.<sup>[computed](../../code/calc/moulin/params.py)</sup>

## Linearity in the shares after the challenge

The nonce, the key and the challenge enter the inner products in $`\theta`$. The goal is to gather both secrets on one side and $`c`$ on the other. The conjugate of a polynomial is written $`a^\ast = a(X^{-1})`$. On coefficient vectors, multiplication by $`s^\ast`$ is the transpose of multiplication by $`s`$, and with this, $`s`$ can be moved across each inner product:

```math
\langle y, cs\rangle = \langle c, ys^\ast\rangle, \qquad \lVert cs\rVert^2 = \langle cc^\ast, ss^\ast\rangle .
```

Here $`s_i`$ runs over the eleven polynomials of the key and $`y_i`$ over those of the nonce, and the sums weight the first five terms by $`1/\sigma_1^2`$ and the other six by $`1/\sigma_2^2`$. Two secret polynomials result. The polynomial $`u`$ is the weighted sum of the $`y_i s_i^\ast`$, and $`\Gamma`$, the weighted sum of the $`s_i s_i^\ast`$, is the autocorrelation of the key. Neither depends on the message, so the nonlinear work is done before the message is available: $`u`$ once per attempt, and $`\Gamma`$ once per key, kept with the key. When $`c`$ is known,

```math
-\theta = \langle c, u\rangle + \frac12 \langle cc^\ast, \Gamma\rangle .
```

The right-hand side is linear in shared values, and its coefficients are public: a local sum gives each party its share of $`\theta`$.

## Bounding the shift

Two lightweight tests enforce the bound $`B`$. The squared length of the shift, measured in deviations, equals $`\langle cc^\ast, \Gamma\rangle`$, which is a sum over the coefficients of two polynomials. The constant coefficient of $`cc^\ast`$, always $`\lVert c \rVert^2 = 49`$, multiplies the constant coefficient $`\Gamma_0`$. The non-constant coefficients of $`cc^\ast`$ multiply the non-constant $`\Gamma_j`$. This separation allows one test to read only the key, and the other only the challenge.

- During key generation, the *key test* checks in secret that $`\Gamma_0`$ and the sum of the non-constant $`\Gamma_j^2`$ stay below two caps. The test rejects about one key in a hundred.<sup>[computed](../../code/calc/moulin/keys.py)</sup>
- During signing, the *challenge filter* checks in public that the non-constant coefficients of $`cc^\ast`$ have a small sum of squares. A nonce has 16 candidate commitments ([as described for the opened commitment](open-commitment.md#public-offsets)): a challenge that fails is passed over for the next.

Via the Cauchy–Schwarz inequality, the two tests combine into a bound on $`\langle cc^\ast, \Gamma\rangle`$.<sup>[Lean](../../lean/Moulin/Statement/Verdict.lean#L62 "Moulin.Verdict.Claim")</sup>

Such tests at key generation have precedents. The Gaussian variant of Dilithium bounds the largest singular value of the key ([Ducas et al., 2017](https://cryptojedi.org/papers/dilithium-20170627.pdf), Table 2). [HAETAE](https://kpqc.cryptolab.co.kr/haetae) turns down keys that could give a large product with a challenge. [TALUS](https://arxiv.org/abs/2603.22109) (section 4) also filters before the message, by a test that reads neither key nor message: nonces pass it if their commitments lie clear of a rounding boundary.

[Rime](../test-split/rime.md), in which each signer runs this Gaussian test independently on its own share, applies the same pair of tests: a key check on each share and a filter on challenges. There a party knows its share and checks it in the clear. Here no party knows the key, so the key test runs in MPC and opens two bits.

## Acceptance with exponential noise

The notation $`[x]`$ marks a value held in shares. The parties hold $`[\theta]`$ and want a secret bit that equals 1 with probability proportional to $`e^{\theta}`$. Let $`E`$ be a secret with the exponential density $`e^{-x}`$, and look at $`\theta + E`$. At $`x`$ its density is $`e^{-(x - \theta)} = e^{\theta} e^{-x}`$. Integrating over any set $`W`$ that lies in the ranges of both $`E`$ and $`\theta + E`$ gives

```math
\Pr[\theta + E \in W] = e^{\theta} \Pr[E \in W].
```

The identity puts no condition on the shape of $`W`$, and the next step owes its low cost to that freedom. A public interval, the *window*, is chosen to fall inside both ranges unless $`\theta`$ is far out in its tails (Figure 1). All sets $`W`$ in what follows are subsets of the window.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/moulin-exponential-dark.svg">
  <img src="../../figures/moulin-exponential.svg" width="640" alt="The density of the exponential noise E and the density of theta plus E. Inside the window the second curve is the first one times e to the theta, at every point.">
</picture>

**Figure 1.** A shift of an exponential density is a rescaling. On any set in the window, the mass of $`\theta + E`$ is $`e^{\theta}`$ times that of $`E`$. The plot uses $`\theta = 0.4`$ and the window from the parameters for up to 40 signers.

Preprocessing can generate the noise $`E`$. The binary digits of a geometric variable are independent biased bits, as $`e^{-x}`$ splits into a product over the digits of $`x`$. Twelve such digits come from comparing shared random bits against public thresholds. Those digits put $`E`$ on a grid, and between grid points a sum of four uniform numbers smooths it. On $`[0.003, 4.65)`$, the $`E`$ obtained this way is exponential with a relative error under $`2^{-41}`$.<sup>[computed](../../code/calc/moulin/params.py)</sup>

[BLISS](https://eprint.iacr.org/2013/383) builds its Bernoulli sampler on the same identity for $`e^{-x}`$. [Dwork et al., 2006](https://doi.org/10.1007/11761679_29) (section 4.1) drew exponential noise in shared form from bits of this kind. Rejection against a fresh exponential variable is a textbook method ([Devroye, 1986](http://luc.devroye.org/chapter_nine.pdf), section IX.1.2), and the present use admits an arbitrary window. The fact that a score with exponential noise added exceeds a threshold with probability exponential in the score is also found in [Ding et al., 2021](https://arxiv.org/abs/2105.07260) (proof of Lemma 2).

## Computing the accept bit with one masked opening

All values are integers modulo a 44-bit prime $`P`$, read in fixed point with a scale at which $`P`$ corresponds to the real number 5.81. That range accommodates $`E`$ and $`\theta`$ of either sign. The parties take a uniform mask $`r`$ from preprocessing and open

```math
v = \theta + E + r \bmod P .
```

As $`r`$ is uniform and used only once, $`v`$ is uniform and carries no information. The hidden value $`\theta + E`$ equals $`v - r`$, and for a known $`v`$ its membership in the window is a matter of $`r`$. The protocol reads the top seven bits of $`r`$ and ignores the rest, because a secure comparison on all 44 bits would add rounds. The prime $`P`$ is slightly smaller than $`120 \cdot 2^{37}`$, so the seven bits locate $`r`$ in one of 120 *cells*. During preprocessing the parties share 120 indicator bits $`[\mathsf{cell}_j]`$, indexed by the cells. The bit of the cell that contains $`r`$ is 1, and the rest are 0.

The value $`v`$ is said to admit a cell if $`v - r'`$ is in the window for all $`r'`$ in that cell. The admitted cells can be listed from $`v`$ without any secret (Figure 2). The accept bit equals the sum

```math
[b] = \sum_{j \text{ admitted by } v} [\mathsf{cell}_j].
```

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/moulin-cells-dark.svg">
  <img src="../../figures/moulin-cells.svg" width="640" alt="The residues modulo P lie on a ring that is cut into cells. The public value v and the window fix an arc, and the cells wholly inside the arc are admitted. The secret mask r lies in one cell, and the accept bit is the sum of the shared indicator bits over the admitted cells.">
</picture>

**Figure 2.** The opened value $`v`$ settles which cells are admitted, and the shared indicator bits of those cells add up to the accept bit. The two cells cut by the ends of the window are left out. The drawing has only 24 cells (the protocol uses 120), and the window occupies its actual fraction of the ring.

After the message, rejection is a one-round exchange. Each party sends six bytes containing its 44-bit share of $`v`$, and the step involves no multiplication or comparison of secrets.

[Damgård et al., 2005](https://eprint.iacr.org/2005/140) (section 3 of the ePrint version) begin bit decomposition by opening a value under a mask with shared bits. The look-up table of [Keller et al., 2017](https://eprint.iacr.org/2017/378) (section 4.2) is a shared unit vector that reads a public table at a masked index. [Beskar](https://eprint.iacr.org/2026/3023) builds one masked table per coefficient for the standard tests. In [Yu, Lu, Kate and Maji, 2022](https://eprint.iacr.org/2022/1023) (section 2.1), the interval test also begins with coarse cells, in that case cells of the opened value, and always continues to finer levels in the cells cut by an end of the interval. In the present protocol one table is used throughout the attempt, and there is no need to read the low bits of the mask, because a cut cell leads to rejection.

## Security

For fixed $`v`$, the bit $`b`$ is 1 if $`r`$ is in an admitted cell and 0 otherwise. From $`\theta + E = v - r`$, the same condition says that $`\theta + E`$ falls in a run of whole cells. That run is a set $`W(v)`$ within the window, and no variable other than $`v`$ affects it. Define $`p_0(v)`$ as the mass of $`W(v)`$ under the fixed multiple of $`e^{-x}`$ that approximates the density of $`E`$. This quantity is public and does not exceed 0.61. For any $`\theta`$ between $`-16.8B`$ and $`9B`$ (the margins that the window leaves within the range of $`E`$), the probability that $`b = 1`$ is $`p_0(v)\ e^{\theta}`$ to within a factor $`1 \pm 2^{-41}`$.<sup>[Lean](../../lean/Moulin/Statement/Verdict.lean#L62 "Moulin.Verdict.Claim"), [proof](../../proofs/moulin-signing.md#5-the-commitment-and-the-test-games-3-and-4)</sup> The low bits of $`r`$ are ignored. This makes acceptance slightly lower at both ends of the window and has no effect on accuracy.

Under [the proof recipe](../ground/proof-recipe.md), a simulator is needed that signs without the key. The simulator picks $`v`$ uniformly and accepts with probability $`p_0(v)`$. If it accepts, it returns an unshifted nonce as the response. Simulated and real attempts differ in the tails of $`\theta`$ beyond these margins, in the factor $`1 \pm 2^{-41}`$, and in the nonce, which is only approximately Gaussian. [The rejection theorem](nonce-from-signs.md#a-rényi-divergence-bound-for-the-approximate-nonce) accounts for all three differences over $`2^{60}`$ attempts, in Rényi divergence. As a control, at one real shift a test that passes with chance $`1/2`$ whatever the nonce breaks its bound.<sup>[Lean](../../lean/Moulin/Witness/Unread.lean "Moulin.Witness.real_against_unread")</sup> The key enters that theorem only through the bound $`B`$, with the result that one proof applies to every key distribution that respects the bound.

## Cost

The work is tallied in Table 2. Here a random sign means a shared secret $`\pm 1`$, and a random bit is derived from such a sign. How the signs are produced is explained in [the page on nonce generation](nonce-from-signs.md).

| Part | When | Price |
|-|-|-|
| $`u`$ | ahead, each attempt | 2,816 products, one per coefficient of the nonce in the NTT domain |
| $`E`$, $`r`$ and its cells | ahead, each attempt | 764 random signs and 1,165 products of bits |
| $`\Gamma`$ and the key test | once per key | 1,408 products, and a few hundred for the test |
| $`v`$ and $`b`$ | after the message | one round, six bytes per party |

**Table 2.** The work for each part of the test, and when it is done.<sup>[computed](../../code/calc/moulin/counts.py)</sup>

The counts leave out the checks with which a protocol guards against cheating parties. Unaided Moulin spends 9,963 extra products on its MACs on $`v`$ and the cells, and one attempt there comprises four rounds.<sup>[computed](../../code/calc/moulin/counts.py)</sup> [Drawing the nonce](nonce-from-signs.md) accounts for most of the products in an attempt.

## Limitations

- The response may be opened on a true pass, never otherwise. A dishonest coordinator can report a false $`v`$ or assert that $`b = 1`$. In unaided Moulin, a false $`v`$ opens most refused responses once the rule that checks $`v`$ is taken out. Once the rule on the cells is taken out, the claim of a pass opens every refused response. When all the rules are in force, neither move opens any.<sup>[measured](../../code/calc/security/attacks-moulin-unaided-cover.py)</sup> How a design [ties the release to the verdict](../across/conditional-release.md) differs from design to design. Unaided Moulin makes the tie with [a mask built from MACs](cover.md), which vanishes on a true pass.
- The parties must generate the nonce together. With each party testing only its own piece (the short part of the nonce that it generated), [the pass rates would multiply](../walls/local-nonces.md).
- The tested value must not influence the challenge. Since $`\mathbf{w}`$ depends on the nonce, this point needs an argument. The argument comes from [a dither](open-commitment.md#the-commitments-of-rejected-attempts): noise that the test ignores.
- The signatures do not follow a standard signer's distribution. With their $`\mathbf{z}`$ Gaussian, the reduction programs the hash, as the security proof of ML-DSA does, and cannot query a standard signer.

## Comparison with other tests

Apart from TALUS, published MPC signers retain the standard tests, with the newest of them narrowing those tests. The MPC holds the nonce before the message, and $`c\mathbf{s}`$ then moves each coefficient by at most $`\beta = 196`$. [Beskar](https://eprint.iacr.org/2026/3023) and [Triptych](https://eprint.iacr.org/2026/3084) therefore run [an 8- or 9-bit test](exact-tests.md) on each coefficient instead of a full comparison. This shrinks each of the 2,816 tests while staying close to the standard distribution. [Yedoma](yedoma.md) also keeps the standard tests: before the message it sorts the few coefficients near a bound into 58 secret slots, and after the message the norm tests read only these. The single-scalar test replaces all 2,816 tests with one, and gives up the standard distribution.

[Gyre](../test-opened/wrapped-response.md) makes the opposite trade. It keeps uniform nonces and makes the standard tests public. That circuit takes about 137,000 products per attempt, and fewer than one attempt in five passes ([Gyre's cost](../test-opened/gyre.md#cost)). [Nilas](../test-skipped/short-lived-keys.md) keeps a Gaussian nonce, omits the test, and replaces the key before the leakage accumulates.

A [variant](../../specs/moulin-unaided-three-rounds.md) tests the cell of $`r`$ with two polynomials, one vanishing on single admitted cells and the other on admitted groups of eight cells. This saves a round in unaided Moulin. It also reveals which of the two polynomials accepted, an outcome that the rejection theorem permits.<sup>[proof](../../proofs/moulin-unaided-three-rounds.md)</sup>

Lyubashevsky's unimodal Gaussian rule, which the single-scalar test evaluates, is restated as Lemma 2.14 in [Lyubashevsky, Nguyen and Plançon, 2022](https://eprint.iacr.org/2022/284). A Gaussian test on shared values is in the masked BLISS of [Barthe et al., 2019](https://eprint.iacr.org/2019/511) (section 5.3), which guards one signer against probes, and multiplies and compares shares after the challenge. [The proof of the signing layer](../../proofs/moulin-signing.md) names the further sources.

[Windows on shares](../test-split/windows-on-shares.md) examines how far local tests reach when nobody knows the nonce. [Serac](serac.md) runs this test on the response alone, with the commitment hidden; there the shift is only 0.009 to 0.014 of the deviation of its noise, and the test passes nine times in ten.<sup>[computed](../../code/calc/variants/moulin_cores_table.py)</sup> [Frazil](frazil.md) opens the commitment again and runs the test on both parts of a nonce generated from small tables, where it passes [0.58](../../code/calc/variants/moulin_tables_constants.py) of attempts in its three-round form.

## Specification and code

[Specification](../../specs/moulin-signing.md) (sections 3.2, 5, 6 and 7), [proof](../../proofs/moulin-signing.md), Lean ([the test](../../lean/Moulin/Statement/Test.lean), [the verdict](../../lean/Moulin/Statement/Verdict.lean)), [code](../../code/moulin/core).
