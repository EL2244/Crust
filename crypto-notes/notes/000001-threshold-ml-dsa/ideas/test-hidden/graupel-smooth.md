# Smooth Graupel

Smooth Graupel is a variant of [Graupel](graupel.md) that replaces the step maps of [its nonce generator](graupel-seed.md) with smooth functions. As a result, in the argument sketched here, which takes a dealer, static corruption and classical queries and ends at ML-DSA-65's MLWE and SelfTargetMSIS problems, the security of the nonces rests on a single module-LWE instance, and the conditional release needs no separate assumption. In exchange, the scheme relies on approximate arithmetic under CKKS, whose required error bounds have not been proved, and Graupel remains the preferred design ([comparison](#comparison-with-graupel)).

In Graupel, each nonce is drawn under homomorphic encryption from a secret seed $`\mathbf{k}`$ that the parties hold only in encrypted form. Every nonce coefficient comes from inner products of public random vectors with the encrypted seed, passed through *step maps*. These are table look-ups with an output that jumps from one value to the next. Because of these discontinuities, Graupel's proof relies on LWE modulo 769 with bounded errors, applied 60 times.

Smooth Graupel retains this structure, but each encrypted value is a smooth function of the inner product, so that small input errors change the output only slightly. Smudging noise, which the parties already add to their decryption shares, masks changes of that magnitude. This lets the argument introduce an LWE error that the protocol never samples. Once that error is added, the inputs are uniform under a single use of module-LWE. The computation is carried out in CKKS, the homomorphic scheme for approximate arithmetic over complex numbers.

## Security of the generator

Throughout this section, one nonce coefficient is fixed. By a *phase* we mean an inner product with the seed, scaled to a fraction modulo 1:

```math
\varphi = (\langle\mathbf{a}, \mathbf{k}\rangle + a_0)/q_0 \bmod 1.
```

The vector $`\mathbf{a}`$ is public and random, $`q_0`$ denotes the modulus of the seed's LWE instance, and $`a_0`$ is a public random offset that makes the phases uniform regardless of the seed. The circuit computes a smooth function $`F`$ of the phase. The parties open $`F(\varphi) + \eta`$, with $`\eta`$ denoting the smudging noise.

The LWE assumption is about $`\varphi + e/q_0`$, where $`e`$ is a small error that the circuit never adds. Hence the argument has to compare $`F(\varphi) + \eta`$ with $`F(\varphi + e/q_0) + \eta`$. Near a discontinuity of a step map, the two differ by a full step, a gap that no noise conceals. With a smooth $`F`$, the difference is everywhere a small shift $`\epsilon`$, in units of the noise's standard deviation, and $`\epsilon`$ scales with $`1/q_0`$.

A known shift $`\epsilon`$ adds about $`\epsilon^2`$ of [Rényi divergence](../ground/proof-recipe.md) with each opening. Unlike such a shift, the error $`e`$ is hidden and averages to zero. Its effect on the mean appears only at second order in $`e/q_0`$, and that effect costs much less than its other effect does, which is to widen the noise slightly. The variance goes up by a factor of approximately $`1 + \epsilon^2`$. At order $`\alpha`$, two centred normals whose variances are in the ratio $`1 + \delta`$ have a divergence close to $`\alpha\delta^2/4`$. In sum, the cost is around $`\epsilon^4`$, the square of what a known shift costs. At a shift of a thousandth of a standard deviation, that is $`10^{-12}`$ or so, compared with $`10^{-6}`$ for a known shift. Paying less here permits a smaller modulus. Over $`2^{60}`$ openings at Rényi order 512, the total stays close to 1 for a known shift if $`512 \cdot 2^{60} \cdot \epsilon^2/2`$ does, which leads to $`\epsilon \approx 2^{-34}`$. For a hidden shift it does so if $`512 \cdot 2^{60} \cdot \epsilon^4`$ does, and that allows $`\epsilon \approx 2^{-17}`$. Because $`\epsilon`$ scales with $`1/q_0`$, the hidden case allows a $`q_0`$ about 17 bits shorter. This saving is substantial, given that LWE with a fixed error width gets easier as the modulus increases.

A sparse seed is necessary. Inside the circuit, a phase is held before it is reduced modulo 1, and the circuit's smooth functions are accurate only on a bounded range. Accordingly, roughly one in eight of the seed's 4,096 coefficients is $`\pm 1`$, and all others are 0. The dealer redraws a seed with more than 576 nonzero coefficients, so that every unreduced phase stays within that range. Phases that leave it spoil the test in rare attempts, and these leak the key over many attempts while honest runs still sign. With this seed, the generator's security is based on a single use of module-LWE over ML-DSA's ring, with a sparse secret and Gaussian errors. In [our ordering of assumptions](../ground/assumptions.md), this falls on rung 3, MLWE at another distribution. There is more doubt about sparse secrets than about dense ones. As all phases share one seed, the reduction does without a hybrid argument that would multiply the advantage.

## Nonce generation

Under CKKS the natural smooth function is the *phasor* $`e(\varphi) = \exp(2\pi i\varphi)`$, a point on the unit circle. CKKS bootstrapping, which refreshes a ciphertext, already evaluates it. Its periodicity makes the unknown integer part of the inner product drop out.

The nonce adapts Graupel's construction, using phasors where Graupel uses look-ups and signs:

1. Each entry is a sum of two products of a phasor with a polynomial in another phasor. The polynomials are chosen to make the low moments agree with those of a complex normal distribution.
2. Next, a [Hadamard mix](nonce-from-signs.md) applies a Hadamard transform to the full set of entries, after which each output is a signed sum of all of them.
3. Each mixed slot is then multiplied by a fresh phasor. The rotation this applies substitutes for Graupel's hidden signs.

The slots of a CKKS plaintext and its coefficients are related by an orthogonal map, so the coefficients of the result are nonces whose distribution is near normal.

No phase serves two uses, except that the mask in an attempt's test, described below, is read both as a value and through its phasors. Each attempt takes coefficients that no other attempt reads, since otherwise one nonce meets two challenges. The test reads exactly the coefficients that the response uses, in the same order. A test on a shifted nonce still signs, and it leaks the key over many attempts, as do entries of constant modulus and a mix that is not unitary.

## Rejection test

The rejection test is of the same type as [the single-scalar test](one-scalar-test.md). An attempt must pass with probability proportional to $`e^\theta`$, with $`\theta`$ computed from the attempt by Graupel's method. The circuit adds a noise $`E`$ equal to the squared modulus of a sum of many independent entries, each invariant under rotation. Each entry is a phasor times a sum of two polynomials in other phasors, chosen so that its low moments agree with those of a complex normal distribution, and the sum is scaled to mean square exactly 1. This makes $`E`$ nearly exponential. The central limit theorem alone does not suffice: with a sum of a few hundred plain phasors the chance of a pass departs from $`e^\theta`$ by enough to leak the key within $`2^{60}`$ attempts. Each attempt has an $`E`$ of its own. The test is made on the quantity

```math
h = (\theta + E)/5.5,
```

where dividing by 5.5 maps a period of 5.5 onto the circle of length 1. An attempt passes if $`h`$ lies in a fixed interval, called the *acceptance interval*. For an exponential variable, a shift by $`\theta`$ multiplies the probability of a window by $`e^\theta`$. In the second round the parties open $`v = h + r \bmod 1`$, in which a further phase $`r`$ acts as a mask. Each attempt has a mask of its own, since a shared one shows the difference of two values of $`h`$. A share covers only the coefficient that holds $`v`$, because the others hold products of nonce, key and challenge under no mask. The coordinator gathers the shares and reports a value $`v'`$, which equals $`v`$ unless the coordinator lies.

## Conditional release

A short *unlock string* masks each party's share of the response $`\mathbf{z}`$. On a pass with a true report the conditional release must reveal this string, and on a rejection it must never reveal it. The release computes a value that is close to zero on a true pass. Each coordinate of the release covers a few bits of the string and is a public multiple of that value times a multiplier, modulo 1. The bits are recovered when the value is close to zero, and when it is far from zero the coordinate is noise. [Graupel's conditional release](graupel-lock.md) takes the difference between $`v`$ and $`v'`$ as this value, and its multipliers are long-term secrets modulo 769, which requires an assumption of its own.

A smooth release could instead use fresh real multipliers, but done directly this leaks the key. The difference $`h + r - v'`$ is defined modulo 1, but in the ciphertext it comes with a hidden integer part that a real multiplier does not cancel. Releases then occur only in attempts where that integer part is zero, and each release is a linear equation in the seed with no modular reduction. Least squares applied to enough releases recovers the seed. Each attempt's nonce, $`E`$ and $`r`$ all follow from the seed, so $`\theta`$ can be read off each opened $`v`$, and least squares on enough such values recovers the signing key. In our simulation of this attack on the seed described here, with the public offset, we scored any input below $`2^{-16}`$ as a release. For each of three seeds, least squares recovered all 4,096 coefficients from 4,300 releases, and those releases needed 121,000 to 124,000 attempts.<sup>[measured](../../code/calc/variants/smooth_wrap.py)</sup>

The fix removes the wrap before the multiplication. Here $`\mathrm{saw}`$ is a trigonometric polynomial that equals its argument on most of a period and whose values all lie in $`[-0.8042, -0.1065]`$, an interval shorter than 1.<sup>[computed](../../code/calc/variants/smooth_wrap.py), at degree 64</sup> As a periodic function, it ignores the integer part. In the same simulation, releases computed through $`\mathrm{saw}`$ showed no dependence on the integer part, and the fit recovered none of the seed.<sup>[measured](../../code/calc/variants/smooth_wrap.py)</sup> The release takes as its input

```math
\delta = h + \mathrm{saw}(r - v').
```

No matter what the coordinator reports, $`\delta`$ lies between $`h - 0.8042`$ and $`h - 0.1065`$. The acceptance interval is chosen as this interval with its sign reversed, widened at each end by a small margin $`\tau`$. The possible cases for an attempt are:

- *A pass with a true report.* Here $`r - v' = -h`$ modulo 1, which puts $`\delta`$ close to zero over most of the acceptance interval, and the string is released.
- *A rejection.* Outside the acceptance interval, $`\lvert\delta\rvert \ge \tau`$ holds for every $`v'`$. The public multiple is large enough that each coordinate then has a standard deviation of more than two turns of the circle. All coordinates are then noise, and no part of the string is released.
- *A pass with a false report.* The release can succeed fully, partly, or not at all.

The three cases make it clear that the verdict does not depend on $`v'`$, and that one product deals with a rejection and a false report alike. A message counts as signed once the honest signers have sent their shares of the release on an attempt that passes, whatever the report. The third case may release the string, yet a simulator can reproduce anything that the release discloses about the key. By the memorylessness of the exponential distribution, where $`h`$ lies within the acceptance interval tells nothing about $`\theta`$ (save for the rare $`\theta`$ at which the exponential starts inside the interval), and a simulator can compute any false or partial release unaided. Fresh multipliers at each attempt make the release statistically secure and ensure that no secret state outlives an attempt. No attempt computes its release more than once, because releases of one rejected attempt at different reports $`v'`$ disclose the multipliers, then the string, and the string releases the rejected response. For the same reason no multiplier serves two coordinates or two attempts. The table fixes the largest signer set, and a party refuses a larger set and derives the positions of the release itself. Otherwise two releases on the same multipliers show the string of an honest signer on a rejected attempt.

If a fault occurs, the release still fails open. A $`\mathrm{saw}`$ that rises well above its interval, to within a few standard deviations of $`\theta/5.5`$ from 0, leaves no trace in honest runs. A false report, on the other hand, releases the string at an $`h`$ where the chance of a pass no longer tracks $`e^\theta`$. Averaging the released responses, after multiplying each by the adjoint $`c^*`$ of its challenge, then recovers the key. Zero or narrow multipliers cause all attempts to release the string. Other faults, too, have no effect on honest runs. A wrong factor on $`\theta`$, for instance, leaks the key over many attempts. Key switches whose digits are too long show the key under which the release is opened, and multipliers that share slots between attempts are predictable.

## Comparison with Graupel

The gain lies in the assumptions. The nonces depend on a single module-LWE instance rather than on LWE modulo 769 used 60 times, and the conditional release depends on none.

Even so, Graupel is preferred, since its evaluation is exact, with certified noise bounds, whereas Smooth Graupel's is approximate. The coordinator reads the release under the noise of one honest party, including on rejected attempts, and hence the errors of the approximate arithmetic must be much smaller than that noise. These errors have no proved bound, and meeting this condition is an open problem. Part of it can be met. CKKS divides and rounds after every product, and a *dithered division*, which rounds under a public random offset, makes the rounding errors behave as if they were independent. This needs an offset of its own for each coefficient of each division, from a stream that never restarts. Each party derives the offsets itself, and after the challenge it derives them from the challenge and the attempt's name alone, so that the coordinator cannot vary them. Separate bounds are needed for the errors of the public table (the encrypted keys the circuit uses), of constants and of key switches, and for some of these no bound exists.

Graupel also comes out ahead on the remaining differences. Circular security, an assumption beyond the lattice problems (4b in our ordering), is required for two key cycles instead of one. Because the ring and modulus are larger, the public table is larger than Graupel's. A block of preprocessed attempts is tied to a single signer set and is larger, which means a set must sign many times for the preprocessing to be worthwhile. Because the circuit is deep, the FHE keys are close to the limit their rings support. Graupel's dealerless key generation would transfer in a simpler form, since no row is rounded and the public offset leaves a single test on the seed, which checks its weight. The condition on errors must then also hold under the errors that corrupt parties add to rows, which they may aim at chosen slots, and this too is open.

## An open idea

If a majority is honest, the unlock strings might not be needed, as the parties could open the release on roughly 128 coordinates and read off the verdict from its magnitude. This would not extend to Graupel, since exact arithmetic has no notion of the size of a real number.

## Related work

[Deo et al., 2025](https://eprint.iacr.org/2024/665) treat a hash value as a ciphertext under the seed and bootstrap it, obtaining a rounding function. We retain their first step but evaluate a smooth function in its place, namely the exponential used in CKKS bootstrapping ([Cheon et al., 2018](https://eprint.iacr.org/2018/153), section 3.2; [Alexandru, Kim and Polyakov, 2024](https://eprint.iacr.org/2024/1623)). Dithered division is the randomized rounding of [Lyubashevsky, Peikert and Regev, 2013](https://eprint.iacr.org/2013/293), section 8.3.1, but with public coins, so that every party computes the same ciphertexts. Graupel's encrypted nonce comes from *THED* ([Park, Passelègue and Stehlé, 2026](https://eprint.iacr.org/2026/638)), a threshold scheme that draws nonces under CKKS from an assumed PRF, and Smooth Graupel sits even closer to THED's setting.
