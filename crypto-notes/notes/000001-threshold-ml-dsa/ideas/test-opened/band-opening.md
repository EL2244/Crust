# Band opening: wide masks opened only near the bounds

The material here builds on [the wrapped response](wrapped-response.md) and [the reduction](gyre-reduction.md). [Gyre](gyre.md) runs its rejection tests publicly, on opened values, which means they can use nothing beyond what the masks let through. Here an *attempt* means a single nonce paired with a single challenge. Gyre hides a rejected attempt behind two short masks. These hide only computationally, so Gyre's forgery bound includes an MLWE term for every attempt. With masks wide enough to hide statistically, no such term is needed. Band opening achieves this with one extra round per attempt.

The catch with wide masks is that an opened value is compatible with every true value the unopened mask might cover. A public test can pass the attempt only if all those values pass. Hardly any attempt would then pass. Most coefficients, however, lie well away from all the bounds in FIPS 204's tests, and for these the verdict is independent of the mask. Of the 2,816 coefficients, only around 85 sit close to a bound. Band opening reveals the masks of these coefficients and no others. They make up a thin *band* along the bounds, which is where the method's name comes from. The masks left unopened retain more entropy than is required to hide the remaining values.

The design that results, Majority Gyre with band opening, uses Gyre's honest-majority MPC. Its proof reduces to forgery against a single unmodified FIPS 204 signer, with no intermediate lattice problem.

| | |
|-|-|
| Setting | 17 of 25, tolerating $`f = 8`$ corrupt parties |
| Verifier and key | unmodified ML-DSA-65; key generation fixes band opening for the key's life |
| Core assumption | the ML-DSA-65 signer, with $`\mathbf{t}`$ public (the standards themselves) |
| MPC | [Gyre's](gyre.md); four linear openings and 155,759 multiplications per attempt |
| Rounds | after the message, 3 to reject and 4 to sign; 17.8 per signature |
| Bytes | 3.72 MB sent by a party per signature<sup>[measured, scaled](../../benchmarks/README.md#signing-17-of-25)</sup> |

The [security proof](../../proofs/band-opening.md) bounds forgery by forgery against the unmodified signer, for every hash function. [Lean](../../lean/Gyre/Band/Statement.lean) verifies that bound. For a fixed corrupt set, it also carries a bound of the same form through the MPC, down to a member's translated Rust and further to the internal functions of FIPS 204. The [code](../../code/gyre/src/band.rs) builds, and its byte counts are measured.

## The band

Gyre has two responses, described in [the wrapped response](wrapped-response.md). One is a uniform residue $`\xi`$ that carries the nonce in its top bits and pads $`8c\mathbf{s}_1`$. The other is $`\mathbf{x} = 16\mathbf{w} + \mathbf{u}`$ with secret digits $`\mathbf{u}`$, and it pads $`16c\mathbf{s}_2`$. Band opening adds the masks to these two responses after the challenge, rather than to the nonce:

```math
\psi = \xi + 8c\mathbf{s}_1 + 8\mathbf{m}, \qquad \psi' = \mathbf{x} - 16c\mathbf{s}_2 + 16\mathbf{m}',
```

Here $`\psi`$ has 1,280 coefficients, each carrying a 15-bit mask coefficient from $`\mathbf{m}`$. $`\psi'`$ has 1,536, each carrying a 13-bit mask coefficient from $`\mathbf{m}'`$. These account for all 2,816.

For a single coefficient of $`\psi`$, its *true value* is its value with the mask removed. Because the mask is added, the true value lies in a window below the opened value whose width is that of the mask. With the factor 8, this window covers $`1/32`$ of a coefficient's range. Each such coefficient falls into one of two cases:

- If every value in the window passes the test, the coefficient passes and its position within the window stays hidden.
- If the window straddles a bound, the verdict depends on the mask, and the coefficient belongs to the band.

A window can never fail entirely, since the failing zones are much narrower than a window.

$`\psi'`$ is also subject to a second kind of bound: the point where a hint begins. This point is public because $`c\mathbf{t}_0`$ is. Roughly 40 coefficients of $`\psi`$ are in the band, that is, one in 32 of its 1,280. Across $`\psi`$ and $`\psi'`$ combined the count is roughly 85.<sup>[computed](../../code/calc/gyre/band.py)</sup>

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/band-opening-dark.svg">
  <img src="../../figures/band-opening.svg" width="640" alt="An opened value leaves a window of possible true values. A window inside the passing range decides the test, and its mask stays shut. A window across the bound lies in the band, and its mask opens. Below, the masks hold 39,168 bits against 35,326 to hide, and a full band spends about 2,400.">
</picture>

**Figure 1.** Masks are opened only at those windows of possible true values that cross a bound. The spare entropy in the masks suffices for 120 such windows.

Each attempt performs four openings, all of them linear:

1. $`\mathbf{w}_1`$ is opened and hashed to give the challenge.
2. $`\psi`$ and $`\psi'`$ are opened, and every party computes the band. An attempt whose band has more than 120 members is aborted. This occurs roughly once per 10,000 attempts.<sup>[computed](../../code/calc/gyre/band.py)</sup>
3. The masks on the band are opened, making every verdict and every hint public. The attempt passes if no true value can have wrapped modulo $`q`$ and FIPS 204's tests pass on its nonce.
4. If everything passes, the remainder of $`\mathbf{m}`$ is opened, from which $`\mathbf{z}`$ follows.

A rejected attempt halts after step 3, exposing the first three openings.

## Hiding of rejected attempts

The opened values are related by $`\mathbf{w} = \mathbf{A}\mathbf{y}`$, where the unopened masks show up as $`\mathbf{A}\mathbf{m} - \mathbf{m}'`$, matching Gyre with short masks. If the masks are short, MLWE makes this vector pseudorandom. Wide masks can make it statistically close to uniform if enough of their entropy is never opened. The entropy count is given below.

- The vector is $`1536 \log_2 q = 35{,}326`$ bits long.
- The masks total $`15 \cdot 1280 + 13 \cdot 1536 = 39{,}168`$ bits, 3,842 more than the vector.
- Opening a mask gives up its 13 or 15 bits and about 6 more for its position, because the bound must range over every set of positions that could form the band.

Even a band filled to 120 positions leaves more than 1,300 bits.

In a ring, however, counting bits falls short. Modulo $`q`$, ML-DSA's ring decomposes into 256 components, and a short vector may be zero in some of them. The proof copes with this by expanding the distribution of $`\mathbf{A}\mathbf{m} - \mathbf{m}'`$ in the Fourier basis, as was done for [secret tests](../test-hidden/exact-tests.md), and summing over all bands of up to 120 positions. The outcome is a function $`\varepsilon_{\mathrm{b}}(\mathbf{A})`$ bounding the statistical distance between the first three openings and uniform values, for every key, message and hash function. Averaged over a uniform $`\mathbf{A}`$, it is below $`2^{-200}`$.<sup>[proof](../../proofs/band-opening.md#what-an-attempt-shows), [Lean](../../lean/Common/Regularity/Proof/WindowsTop.lean#L8 "Common.Regularity.Windows.meanEta")</sup>

By this bound, a reduction can answer a rejected attempt with uniform values that fail the test. For accepted attempts it copies Gyre's reduction, drawing masks around one signature from the unmodified signer.

The theorem is set in the game of [Gyre's reduction](gyre-reduction.md), where all of $`\mathbf{t}`$ is public and the signer is allowed at least six passes through its loop before it gives up. The MPC is idealised at first, computing the openings correctly, and is accounted for later. For all hash functions and all $`\mathsf{ExpandA}`$, an adversary that starts $`Q_s`$ attempts has

```math
\Pr[\text{forgery}] \le \mathsf{Adv}^{\mathsf{euf}}_{\text{ML-DSA-65}}(Q_s) + \mathbb{E}_\rho \min\left(1, Q_s\left(\varepsilon_{\mathrm{b}}(\mathbf{A}) + \tfrac{7}{4}\varepsilon(\mathbf{A})\right)\right) + Q_s 2^{-299}.
```

The first term is forgery against the unmodified ML-DSA-65 signer, with no other hard problem involved. $`Q_s`$ counts attempts, and the reduction never asks the signer twice for the same attempt, so $`2^{64}`$ signatures by the group can entail up to $`2^{66.4}`$ signing queries, beyond the usual cap of $`2^{64}`$. The middle term averages over $`\rho`$, the seed of $`\mathbf{A}`$. Within it, the $`\varepsilon_{\mathrm{b}}`$ part comes from what rejected attempts disclose. The other part, $`\varepsilon`$, has [mean below 2<sup>−395</sup>](../../proofs/exact-tests.md#2-results) over a uniform matrix. It and the last term, equal to $`Q_s 2^{-299}`$, both stem from the choice of when to query the signer, as with short masks.

The Lean proof of the bound writes the exact distance of the openings from uniform in the slot that $`\varepsilon_{\mathrm{b}}`$ fills in the statement above. A second theorem bounds the middle term averaged over a uniform matrix.<sup>[Lean](../../lean/Gyre/Band/Statement.lean#L155 "Gyre.Band.Unforgeable"), [Lean](../../lean/Gyre/Band/Statement.lean#L178 "Gyre.Band.Small")</sup> Since the first form would hold for any cap on the band, its substance is the size of that distance. A third theorem bounds the distance by the Fourier sum, a function of the matrix with no other input, which may replace the distance in each bound.<sup>[Lean](../../lean/Gyre/Band/Fourier.lean "Gyre.Band.fourier")</sup> Attempt by attempt, the middle term has mean at most $`2^{-199}`$, or $`2^{-135}`$ after $`2^{64}`$ attempts. For the $`\mathsf{ExpandA}`$ of the standard, a small mean over $`\rho`$ enters as a premise.<sup>[Lean](../../lean/Gyre/Band/Corollary.lean#L38 "Gyre.Band.UniformExpand"), [proof](../../proofs/band-opening.md#the-theorem)</sup>

Passing to the real MPC brings in new terms, as for short masks. They comprise a factor for the key generations that opened a seed, a term for every identity key and every ML-KEM link, and statistical terms for the MPC's hash function and for ML-KEM decryption failures. Lean proves this bound when the corrupt set is fixed, a committee's keys are kept in one record, queries are classical and seeds are freshly drawn.<sup>[Lean](../../lean/Gyre/Band/Links/Main.lean "Gyre.Band.Links.Main.unforgeable")</sup> Through a refinement proof, a bound of this form reaches the translated Rust of a member for fewer than $`2^{64}`$ party steps (close to $`2^{55}`$ signatures at 17 of 25; [the form with many records](../../lean/ties/Refine/Gyre/MainEach.lean "Refine.Gyre.Each.Main.standard") limits only the deliveries to each process). It comes with bigger hash-function terms and an added term for seeds. In that refinement a message counts as signed once as many honest parties as $`T`$ less the number of corrupt ones have approved it, in any batches. This is weaker than counting it only on echoes within one batch.<sup>[Lean](../../lean/ties/Refine/Gyre/Statement/Bound.lean#L19 "Refine.Gyre.WideUnforgeable")</sup> The step after that takes the bound down to the internal functions of FIPS 204 at the code's loop bounds, for $`2^{38}`$ more signatures. It adds terms for SHAKE256 under secret prefixes and premises about SHAKE.<sup>[Lean](../../lean/ties/Refine/Gyre/Main.lean)</sup> Those premises are about the sizes of three terms: the fraction of atypical keys, a mean over the matrices that ExpandA outputs, and the chance that ExpandA runs beyond its loop bound. For the challenge the verifier consumes at most 256 bytes, the code's limit. Searching for an input that exhausts those bytes appears as a term in the bound ([challenge bytes](../../lean/BOUNDS.md#s4)). These bounds treat the labels of cSHAKE256 as random functions. A separate claim, that the crate's hashes are cSHAKE256, assumes that under the four labels that draw values, each stream has $`2^{25}`$ values below $`q`$ ([stream premise](../../lean/BOUNDS.md#s20), [the hash's loop](../../lean/BOUNDS.md#s53)). The games on the code also decline any delivery or message of $`2^{62}`$ bytes or longer, and the game with one record declines such a purpose too ([one record](../../lean/BOUNDS.md#s6), [many records](../../lean/BOUNDS.md#s96)). Nothing in the code caps these, so the refusal is a premise of the model. The bound is limited to runs in which no delivery, message or purpose reaches that size. The bound also has a version for quantum queries to the MPC's hash function, ending at a signer with uniform draws.<sup>[Lean](../../lean/Gyre/Band/Keyed/Quantum/Main.lean)</sup> Lean deals with resharing over real links too, under [further premises](../../proofs/gyre-links.md#6-what-lean-covers).<sup>[Lean](../../lean/Gyre/Band/Records/Typed/Main.lean)</sup>

## Cost

Band opening removes the MLWE term and adds a few multiplications and one round to each attempt. The table sets it beside Gyre with short masks, on the same MPC at 17 of 25:

| | Gyre with band opening | Gyre with short masks |
|-|-|-|
| Core assumption | the ML-DSA-65 signer, with $`\mathbf{t}`$ public (the standards themselves) | the same, and ML-DSA-65's MLWE once per attempt (ML-DSA's lattice problems) |
| Multiplications per attempt ([band](../../specs/gyre.md#a9-band-opening), [short masks](../../specs/gyre.md#a5-preparing-an-attempt)) | 155,759 | 137,077 |
| Attempts that pass<sup>computed: [band](../../code/calc/gyre/band.py), [short masks](../../code/calc/gyre/circuit.py)</sup> | 0.193 | 0.185 |
| Rounds after the message | 3 to reject, 4 to sign; 17.8 per signature | 2 to reject, 3 to sign; 13.1 per signature |
| Statistical distance from a single signer's signatures<sup>computed: [band](../../code/calc/gyre/band.py), [short masks](../../code/calc/gyre/circuit.py)</sup> | 0.71 | 0.58 |
| Bytes a party sends for a signature, 17 of 25<sup>[measured, scaled](../../benchmarks/README.md#signing-17-of-25)</sup> | 3.72 MB | 3.41 MB |

The round counts take it that no party is faulty, that attempts run in sequence and that a spare batch of preprocessed attempts is waiting. The echo of the message is counted in a signature's rounds.<sup>[computed](../../code/calc/gyre/engine.py)</sup> The code sends 705 kB with each preprocessed attempt and 64 kB after the message. With short masks the figures are 621 kB and 60 kB. At these rates the bytes match the table, and for smaller batches the script's result is 0.01 MB higher.<sup>[measured](../../benchmarks/designs/gyre-band.md)</sup>

Step 3, the opening of the band, is the extra round. We see no way to determine the band before the message. Were $`\mathbf{y} + \mathbf{m}`$ opened before the message, $`\mathbf{m} - c\mathbf{s}_1`$ could be read from the signature without any other data. Its edges move with the key, and about $`2^{15}`$ signatures suffice to obtain all of $`\mathbf{s}_1`$.<sup>[measured](../../code/calc/variants/band_opening_key.py), [measured](../../code/calc/security/attacks-band-opening-ahead.py)</sup>

## Limits

- **Computing the band requires correct values.** Step 3 opens masks on rejected attempts, not only on accepted ones. Under Shamir sharing the $`f`$ corrupt shares plus one honest share open a value, so one honest party's release already opens a band. If this rule is broken, two attacks become possible.

  - *False responses send honest parties to different bands.* Because eleven bands of 120 between them cover all 1,280 coefficients of $`\mathbf{m}`$, opening them would expose the complete mask as well as the wraps modulo $`q`$ of rejected attempts. A simulation of this fault in the clear recovered $`\mathbf{z}`$ and the [low part](dealt-wrap.md), the low bits of $`\mathbf{w} - c\mathbf{s}_2`$, in all 200 attempts, 164 of them rejected. When only the correct band was opened, they were recovered in none of 200. In a run on eleven parties that exchange messages, the same happened in 2 runs of 2.<sup>[measured](../../code/calc/gyre/band_breach.py), [measured](../../code/calc/variants/band_opening_inputs.py)</sup> Linear programming on $`2^{20}`$ of these attempts then recovered the key.<sup>[measured](../../code/calc/variants/band_opening_key.py), [measured](../../code/calc/gyre/band_breach.py)</sup>
  - *All parties agree on one false band.* When step 4 runs after it, a response that the test ought to have rejected becomes public, in 2 runs of 2. A false $`\mathbf{D}`$ in [the rounding](wrapped-response.md#preprocessing) shows which side of an edge a value is on, in 2 of 2 as well. If the rules are followed, neither exposes anything.<sup>[measured](../../code/calc/variants/band_opening_inputs.py)</sup> Linear programming then extracts the key from $`2^{20}`$ attempts on a false band, or from $`2^{21}`$ under a false $`\mathbf{D}`$. With all the rules in force it extracts nothing.<sup>[measured](../../code/calc/variants/band_opening_key.py)</sup>

  Against both attacks, each party computes the band from checked values, $`\mathbf{D}`$ among them. It also enforces the cap of 120 locally, runs steps 3 and 4 once each, and starts step 4 only on its own verdict from checked values of the masks of step 3. All parties check Gyre's openings, so this needs no extra rounds. When $`T - 1`$ parties are corrupt, every release calls for a separate check, and the last of these checks is on everything that has been opened.<sup>[sketch](../../proofs/band-opening.md#what-an-engine-must-do)</sup> Each input and its check appear in [two tables](../../proofs/band-opening.md#what-an-engine-must-do).
- **Signatures are not distributed as in FIPS 204.** The nonce wraps modulo $`q`$, so responses never take the outer 511 values at either end. Of the signatures an unmodified signer produces, only 29% are inside the remaining range.<sup>[computed](../../code/calc/gyre/band.py)</sup> The reduction sets the rest aside, and [secret tests](../test-hidden/exact-tests.md) reach the exact distribution.
- **The bound reaches only an idealized signer.** Just as for Gyre, the signer of the game makes $`\mathbf{t}_0`$ public and draws its nonces uniformly at random, and no party is allowed to choose the seed $`\rho`$. For matrices generated by SHAKE128, the small size of the middle term is assumed.
- **A key cannot switch settings.** Even one attempt with short masks would bring back the MLWE term. The setting is therefore chosen at key generation and holds for the key's lifetime.

## Related work

[*Quorus 2.0*](https://eprint.iacr.org/2026/3044) reports a proof that rejected attempts admit a statistical simulation and constructs from this a signer with the standard distribution.

An idea for [a circuit with secret tests](../test-hidden/exact-tests.md) also opens the low part under a window and makes a secret comparison wherever the window touches a bound. The narrow test that it applies once the challenge is known builds on the same fact as band opening, that few coefficients are in doubt, and published forms of that test appear in [*Beskar*](https://eprint.iacr.org/2026/3023) and [*Triptych*](https://eprint.iacr.org/2026/3084). Band opening places windows on both responses, and in place of that circuit's secret comparison it spends spare entropy.

The regularity step says that the unopened masks render $`\mathbf{A}\mathbf{m} - \mathbf{m}'`$ close to uniform. A Gaussian forerunner of it appears in [Lyubashevsky, Peikert and Regev, 2013](https://eprint.iacr.org/2013/293) (Theorem 7.4).

Against $`T - 1`$ corrupt signers, band opening is also available in two settings that add outside help: [a dealt band](dealt-band.md), which works from the store of one honest offline dealer, and [a band on three helpers](stored-value-band.md), one of which is corrupt.

## Files

[Specification](../../specs/gyre.md#a9-band-opening) · [proof](../../proofs/band-opening.md) · [Lean statement](../../lean/Gyre/Band/Statement.lean) · [code](../../code/gyre/src/band.rs) · [a variant on cores](nunatak-plain-cores.md)
