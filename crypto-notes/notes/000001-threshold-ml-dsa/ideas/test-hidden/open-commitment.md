# Opening the ML-DSA commitment with a second nonce

The construction described here lets threshold signers publish the entire ML-DSA commitment while the verifier remains unmodified FIPS 204. Once the commitment is public, anyone can round it to its high bits, which means no rounding needs to be done in secret. To achieve this, a second short nonce $`\mathbf{y}'`$ is added, turning the commitment into $`\mathbf{A}\mathbf{y} + \mathbf{y}'`$. That noise hides the key, while the small error that $`\mathbf{y}'`$ introduces is absorbed by the hint, which the verifier already reads. The idea comes from Mithril; Rime, Moulin, Graupel and Nilas all start from it. The construction relies on [the freedom the verifier leaves](../ground/mldsa.md).

Under FIPS 204, a signer computes the commitment $`\mathbf{w} = \mathbf{A}\mathbf{y}`$, hashes its high bits $`\mathbf{w}_1`$ and keeps the low bits secret. When a group shares $`\mathbf{y}`$, it can sum shares of $`\mathbf{w}`$ because that step is linear. Because rounding is non-linear, obtaining the high bits in secret requires a bit decomposition of 1,536 shared values. Opening the full commitment is ruled out with the standard nonce. The reason, given in the next section, is that a published $`\mathbf{w}`$ combined with one signature exposes the key.<sup>[measured](../../code/calc/security/attacks-signer-leaks.py "a forgery from one signature and w, none from its high bits")</sup>

## Why the standard signer keeps the low bits secret

Whereas FROST's commitment $`g^{y}`$ hides $`y`$, its lattice analogue, the noise-free commitment $`\mathbf{A}\mathbf{y}`$, hides nothing. The matrix $`\mathbf{A}`$, with six rows and five columns, almost always has a left inverse, which lets Gaussian elimination recover $`\mathbf{y}`$ from $`\mathbf{A}\mathbf{y}`$. From the response $`\mathbf{z} = \mathbf{y} + c\mathbf{s}_1`$ one obtains $`c\mathbf{s}_1 = \mathbf{z} - \mathbf{y}`$.<sup>[measured](../../code/calc/security/attacks-signer-leaks.py "a forgery from one signature and A y")</sup> This is why Feldman commitments and FROST's share checks cannot be transplanted to the lattice setting.<sup>[measured](../../code/calc/security/attacks-share-check-uniform.py "s1 from the images of three shares by elimination, 3 of 3")</sup> Early versions of the MPC form of TALUS, a threshold ML-DSA by [Kao and Chang, 2026](https://arxiv.org/abs/2603.22109v5), were broken through commitments of this kind ([Niot, 2026](https://eprint.iacr.org/2026/1386)). The same step applies to [two profiles of Kao's scheme](../published/published-stock.md#testing-in-secret-on-summed-nonces) and to [ML-ADSA](../published/published-stock.md#skipping-the-test-with-a-capped-key-lifetime).

The standard signer's commitment is this same $`\mathbf{A}\mathbf{y}`$. Its sole protection is that the signer never reveals it in full. Recall that $`\mathbf{t} = \mathbf{A}\mathbf{s}_1 + \mathbf{s}_2`$. With a signature and $`\mathbf{t}`$ in hand, one can compute $`\mathbf{A}\mathbf{z} - c\mathbf{t} = \mathbf{w} - c\mathbf{s}_2`$. If $`\mathbf{w}`$ were known too, a single subtraction would produce $`c\mathbf{s}_2`$, meaning one signature would suffice to expose the key.<sup>[measured](../../code/calc/security/attacks-signer-leaks.py "a forgery from one signature and w")</sup> Because the high bits $`\mathbf{w}_1`$ are the only public part, the secret low bits of $`\mathbf{w}`$ mask $`c\mathbf{s}_2`$. For this mask, the rejection step is the standard test on $`\mathsf{LowBits}(\mathbf{w} - c\mathbf{s}_2)`$. This is the compression of [Bai and Galbraith, 2014](https://eprint.iacr.org/2013/838), which spares the signer from sending a second response.

## The second nonce

Starting again from the uncompressed scheme of [Lyubashevsky, 2012](https://eprint.iacr.org/2011/537), we modify the signer and nothing else. The signer samples a short $`\mathbf{y}'`$ in addition to $`\mathbf{y}`$ and sets

```math
\mathbf{w} = \mathbf{A}\mathbf{y} + \mathbf{y}', \qquad \mathbf{z} = \mathbf{y} + c\mathbf{s}_1, \qquad \mathbf{z}' = \mathbf{y}' + c\mathbf{s}_2 .
```

The response is now split into two parts. The signature includes $`\mathbf{z}`$, and $`\mathbf{z}'`$ is never transmitted. The rejection step acts on the stacked response $`\bar{\mathbf{z}} = (\mathbf{z}, \mathbf{z}')`$. From $`\mathbf{w}`$ and $`\mathbf{z}`$ one can compute $`\mathbf{z}' = \mathbf{w} - \mathbf{A}\mathbf{z} + c\mathbf{t}`$, and rejection has already ensured that this value does not depend on the key.

Verification stays as it was. The public key includes just the high part $`\mathbf{t}_1`$ of $`\mathbf{t} = 2^d\mathbf{t}_1 + \mathbf{t}_0`$, and the verifier computes

```math
\mathbf{A}\mathbf{z} - c\ 2^d\mathbf{t}_1 = \mathbf{w} - \mathbf{z}' + c\mathbf{t}_0 ,
```

a value that differs from $`\mathbf{w}`$ by the small gap $`c\mathbf{t}_0 - \mathbf{z}'`$. The verifier rounds it, with the help of the hint, to recover $`\mathbf{w}_1`$. If the gap leaves a coefficient inside the same rounding interval as $`\mathbf{w}`$, no hint is needed. If it pushes a coefficient into an adjacent interval, one hint bit moves it back to the right interval (Figure 1). Although the hint was designed for $`c\mathbf{t}_0`$ alone, it can correct any gap with these two properties:

- the gap's coefficients are all smaller than $`\gamma_2 = (q-1)/32`$, half an interval;
- the gap calls for at most $`\omega = 55`$ hint bits.<sup>[Lean](../../lean/Moulin/Correct/Main.lean#L10 "Moulin.hints_verify")</sup>

Because of this, $`\mathbf{w}_1`$, the challenge and the hint are all computed from public data, and the hint can be formed by an untrusted coordinator.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/moulin-gap-dark.svg">
  <img src="../../figures/moulin-gap.svg" width="640" alt="Two coefficients of w on a line cut into rounding intervals. The verifier's value lies a small gap away from w. For the first coefficient it stays in the interval of w and needs no hint. For the second it crosses an edge, and one hint bit carries it back.">
</picture>

Figure 1: The verifier's value is offset from $`\mathbf{w}`$ by a small gap. No hint is needed for a coefficient unless the gap crosses a rounding boundary there. The drawing exaggerates the gap by a factor of about five relative to a typical one.

## The hint budget

The spacing between rounding boundaries is $`2\gamma_2 = 523{,}776`$. If $`\mathbf{w}`$ is uniform, a shift of $`e`$ in a coefficient takes it across a boundary with probability $`\lvert e\rvert / 2\gamma_2`$. This puts the expected number of hints at $`1536 \cdot \mathbb{E}\lvert \text{gap}\rvert / 2\gamma_2`$. The term $`c\mathbf{t}_0`$ has a standard deviation of approximately 16,600, and if it were the whole gap it would use 39 of the 55 hints on average.<sup>[computed](../../code/calc/methods/budgets.py)</sup>

The rest of the budget limits the width of $`\mathbf{z}'`$. Rejection pushes in the opposite direction, since it prefers $`\mathbf{y}'`$ as wide as possible relative to $`c\mathbf{s}_2`$. The verifier tolerates [two noise budgets](../ground/mldsa.md), one covering $`\mathbf{z}`$ and one covering the gap, and in this design it is the gap's budget that binds. That budget determines the pass rate of any design that opens the commitment.

The same budget is the reason rejection cannot simply be omitted. Threshold Raccoon ([del Pino et al., 2024](https://eprint.iacr.org/2024/184)) has a verifier of its own and [floods](../test-skipped/flooding.md) the shift with noise under [a 49-bit modulus](../published/published-own-verifier.md). Under the ML-DSA verifier, the hints pass with chance 0.94 at a deviation of $`10^4`$ on $`\mathbf{z}'`$ and 0.56 at $`2^{14}`$, which is only 14 and 23 times the Euclidean norm of the shift $`c\mathbf{s}_2`$, about 708.<sup>[computed](../../code/calc/methods/budgets.py)</sup> Each response revealed without a test therefore leaks a little about the key,<sup>[measured](../../code/experiments/leak-demo/README.md "the key after 2^22.4 to 2^22.8 responses at 17 of 25")</sup> and [the leakage accumulates](../walls/leaks-and-counts.md).

## Public offsets

As $`\mathbf{w}`$ is public, the chance that an attempt stays within the hint budget can be raised without weakening security. A small public offset $`\mathbf{o}`$ added to $`\mathbf{y}`$ shifts $`\mathbf{z}`$ only by $`\mathbf{o}`$. On $`\mathbf{w}`$ the same offset acts as a shift by $`\mathbf{A}\mathbf{o}`$, a vector that behaves like a fresh random one. Each offset thereby puts the coefficients of $`\mathbf{w}`$ in new places within their intervals, and some offsets leave fewer coefficients near a boundary. Choosing a good offset is called steering.

Moulin has $`2^{13}`$ offsets at its disposal, each moving two coefficients of $`\mathbf{y}`$ by one. A public score orders the offsets by the distance they leave between the coefficients of $`\mathbf{w}`$ and the boundaries. All parties compute the same ranking. From the 16 best offsets each party forms, on its own, 16 candidates for $`\mathbf{w}_1`$. It hashes the candidates in order and uses the first one whose challenge passes the [challenge filter](one-scalar-test.md). The filter is a public test that works with a test on the key to ensure that $`c\mathbf{s}`$ is short.

With 17 signers and no offset, 34% of attempts stay within 55 hints. Steering raises the share within the limit to 96% (Figure 2).<sup>[computed](../../code/calc/moulin/rates.py)</sup> The proof holds for any score of this kind, as the ranking takes $`\mathbf{w}`$ and $`\mathbf{A}`$ as input but no challenge. [Rime](../test-split/rime.md) gets several candidates for $`\mathbf{w}_1`$ another way, by rounding up or down the few coefficients nearest a boundary.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/moulin-offsets-dark.svg">
  <img src="../../figures/moulin-offsets.svg" width="640" alt="The number of hints that an attempt needs. With no offset the mean is 58.7 and 34 percent of attempts stay within the limit of 55. With the best of 8,192 public offsets the mean is 44.9 and 96 percent stay within the limit.">
</picture>

Figure 2: Number of hints that an attempt needs with 17 signers in unaided Moulin, found by simulation. The best public offset lowers the mean from 58.7 to 44.9. Here $`\mathbf{z}'`$ has standard deviation 18,700, and together with the 16,600 of $`c\mathbf{t}_0`$ this gives a gap of standard deviation 25,000.

A public offset on the nonce, added after the commitments are opened, also appears in Pebble, where it binds the quorum and similar data to a signature ([Kondi et al., 2026](https://silencelaboratories.com/papers/pebble-normal-threshold-ml-dsa.pdf), section 5). An old technique is to choose a shift that keeps a point clear of rounding boundaries ([Birget, Hong and Memon, 2003](https://eprint.iacr.org/2003/168); [Hoza and Klivans, 2018](https://arxiv.org/abs/1611.00783)). Sending the best of several signals that carry the same data is another ([Bäuml, Fischer and Huber, 1996](https://doi.org/10.1049/el:19961384)).

TALUS also takes the distance from the boundaries into account, with another aim. Its boundary clearance leaves $`\mathbf{w}`$ secret and throws out any nonce whose low bits are within $`\beta`$ of a boundary ([Kao and Chang, 2026](https://arxiv.org/abs/2603.22109v5), section 4). About 32% of nonces pass. On those nonces $`c\mathbf{s}_2`$ cannot change the high bits, and TALUS does not run the secret test on the low bits. The downside is a leak. Each signature carries a noisy linear equation in $`\mathbf{s}_2`$, and to contain the leak TALUS caps the number of signatures per key (its section 8). Steering discards no nonce and leaves the test in place.

## The commitments of rejected attempts

Nothing about a rejected attempt leaves a standard signer. In the constructions here, $`\mathbf{w}`$ is opened before the test, so its distribution has to be the same whether the attempt passes or fails. Our designs ensure this statistically, through smoothing.

A discrete Gaussian whose width exceeds the smoothing parameter of a lattice is almost uniform modulo that lattice ([Gentry, Peikert and Vaikuntanathan, 2008](https://eprint.iacr.org/2007/432), Corollary 2.8 and Lemma 5.2). We apply this fact to the stacked nonce $`\bar{\mathbf{y}} = (\mathbf{y}, \mathbf{y}')`$ and to the lattice $`\lbrace \bar{\mathbf{y}} : [\mathbf{A} \mid \mathbf{I}]\bar{\mathbf{y}} = 0 \bmod q \rbrace`$, whose cosets correspond to the values of $`\mathbf{w}`$. If the nonce is wider than the smoothing parameter, all of $`\mathbf{w}`$ comes out nearly uniform, without any computational assumption. [Lyubashevsky, Peikert and Regev, 2013](https://eprint.iacr.org/2013/293) state this as their regularity lemma, and we need a version with concrete parameters. [Devevey et al., 2023](https://eprint.iacr.org/2023/245) argue statistically in the same manner for nonces with high entropy. In Rime the nonce of any one party already has this width for almost all matrices, and with such a matrix [a rejected attempt reveals a uniform vector and a coin](../test-split/rime.md).

Moulin and Graupel need a somewhat stronger property. Their rejection test inspects a jointly secret vector $`\mathbf{x}`$, computed in MPC or under FHE, and that vector must not influence the challenge. The challenge is derived from $`\mathbf{w}`$, and $`\mathbf{w}`$ from the nonce, which makes it necessary for $`\mathbf{w}`$ to be uniform even given $`\mathbf{x}`$. To this end a second term is added to the nonce.

The MPC computes modulo a prime different from $`q`$. Each party maps its share of $`\mathbf{x}`$ to a share modulo $`q`$ by [scaling and rounding](nonce-from-signs.md). Before it rounds, the party adds a dither, a Gaussian that it generates for itself and that is not an input to the test. This makes the nonce $`\bar{\mathbf{y}}`$ a sum of two terms: the scaled $`\mathbf{x}`$ and the dithers. In unaided Moulin, one honest dither suffices to smooth the lattice for nearly all matrices. This leaves $`\mathbf{w}`$ uniform given $`\mathbf{x}`$, up to a factor $`1 + 2^{-87}`$ that our sampler introduces in each attempt.<sup>[proof](../../proofs/moulin-signing.md#5-the-commitment-and-the-test-games-3-and-4), [Lean](../../lean/Moulin/Statement/Dither.lean#L80 "Moulin.Dither.Claim")</sup>

A computational argument is the other option. According to [del Pino and Niot, 2025](https://eprint.iacr.org/2025/872), Lemma 5, rejected commitments are indistinguishable from random under MLWE at two distributions, that of the nonce and that of an accepted response. These are two new instances of the problem. The first covers all commitments. The second covers the commitments of accepted attempts, for which $`\mathbf{w} = \mathbf{A}\mathbf{z} + \mathbf{z}' - c\mathbf{t}`$. If both kinds look uniform, the commitments of rejected attempts, which account for everything else, look uniform as well. Our designs replace these two instances with the lemma on the dither. [Kondi et al., 2026](https://silencelaboratories.com/papers/pebble-normal-threshold-ml-dsa.pdf) prove, for Gaussian nonces over ML-DSA's ring and at the widths they choose, that the Rényi divergence of order two of the commitment $`\mathbf{A}\mathbf{y} + \mathbf{y}'`$ from uniform is at most $`2e`$. A lower bound on the entropy of the commitment's high bits follows from this. For rejected attempts they turn to MLWE.

## Committing before opening

If $`\mathbf{w}`$ is open, a cheater can wait for the honest parts and choose its part last, thereby steering the challenge.<sup>[measured, scaled](../../code/calc/security/attacks-moulin-unaided-online.py "forgeries after about 2^(b/2 + 1.6) candidates on challenges of b = 16, 24 and 32 bits, so 2^114 at full size, when the coordinator picks the sum after it has seen the true one"), [measured](../../code/calc/security/attacks-rime-late-sum.py "the same forgery when the coordinator picks the sum after it has seen the true one")</sup> The countermeasure is to [commit and then open](../walls/rounds.md). Every part is fixed before any honest part is revealed; the multisignatures of [Bellare and Neven, 2006](https://doi.org/10.1145/1180405.1180453) use the same approach.

Unaided Moulin fixes the commitment during preprocessing with the input step of SPDZ ([Damgård et al., 2013](https://eprint.iacr.org/2012/642)). The parties hold shares of a random mask authenticated by a MAC. Each party rounds its part of $`\mathbf{w}`$ to 14 bits per coefficient, subtracts its share of the mask and opens the difference. At that point the commitment is fixed but remains hidden; once the message arrives, a single round opens the mask. [Quorus](https://eprint.iacr.org/2025/1163) similarly fixes its commitment beforehand, within honest-majority MPC.

In unaided Moulin a cheater may contribute any vector, but it has to do so without seeing the honest parts. Consequently it can make the attempt fail but learns nothing.<sup>[measured](../../code/calc/security/attacks-moulin-unaided-cover.py)</sup> The parts' rounding errors add to the gap at the verifier. At 128 parties this shrinks the room left for the rest of the gap from $`\gamma_2 = 261{,}888`$ to 228,350.<sup>[Lean](../../lean/Moulin/Correct/Main.lean#L11 "Moulin.honest_attempt")</sup>

Another countermeasure is a random coin that is not opened until after the message. In a [two-round form of Moulin](moulin-two-rounds.md#public-commitment-with-a-random-shift), $`\mathbf{w}`$ is opened before the message and is subsequently shifted by the coin. [Frazil](frazil.md) takes this further by not checking the commitment at all. A cheater may choose its part last; a false $`\mathbf{w}`$ merely makes a signature fail.<sup>[proof](../../proofs/frazil.md#5-the-theorem), [measured](../../code/experiments/attacks-frazil/tests/duties.rs "one cheater spoils batches and lists: no signature and no refusal")</sup>

## Simulating signatures

As in [the standard template](../ground/proof-recipe.md), the proof uses a simulator that signs without the key by programming the hash. For Moulin, the simulator begins by flipping a coin with public bias to decide whether the rejection test will pass. If the attempt is to pass, it draws hash values for the 16 steered candidates for $`\mathbf{w}_1`$; $`c`$ is fixed by the first candidate that passes the challenge filter. Next it draws the stacked response $`\bar{\mathbf{z}}`$, sets $`\mathbf{w} = \mathbf{A}\mathbf{z} + \mathbf{z}' - c\mathbf{t}`$ and programs the hash to output these values at the 16 candidates. If the attempt is to fail, it reveals a uniform $`\mathbf{w}`$ and leaves the hash as it is.<sup>[proof](../../proofs/moulin-signing.md#6-signing-without-the-key-games-5-to-7)</sup>

Because the simulator needs all of $`\mathbf{t}`$, $`\mathbf{t}_0`$ is public. The security proof of ML-DSA also treats it as public ([Kiltz, Lyubashevsky and Schaffner, 2018](https://eprint.iacr.org/2017/916), whose abort step was fixed by [Barbosa et al., 2023](https://eprint.iacr.org/2023/246) and by Devevey et al.). Once MLWE has made $`\mathbf{t}`$ uniform, a forgery still solves SelfTargetMSIS at the standard bound, because that step depends only on the verifier.

## Limitations

Although the signatures verify, their distribution is not that of a standard signer. The reduction programs the hash and finishes with a key-only forgery, a forgery made with no signing queries. It cannot forward queries to a standard signing oracle.

Strong unforgeability is limited to a counting form. As the adversary adds a part of its choosing to the commitment, a released attempt does not determine a unique signature string. In the counting form, the number of signatures the adversary holds on a message does not exceed the number of attempts that were released. The form also assumes MSIS. It holds in majority and packed Moulin at six or three rounds, in helped Moulin at four or six, and in [unaided Moulin](moulin-unaided.md) at four or three. In unaided Moulin the released attempts include rejected ones.<sup>[proof](../../proofs/moulin-strong.md)</sup>

The dithers or nonce pieces of all signers are added together in the gap. For that reason the pass rate declines as the signer set gets larger, unless an honest majority [shares one dither](moulin-majority.md#changing-the-modulus).

## Related approaches

A second technique also relieves the signers of rounding in secret. Schnorr signatures exploit the fact that a value uniform modulo $`q`$ hides any shift. The same fact makes it possible to [let the response wrap](../test-opened/wrapped-response.md) modulo $`q`$ and to extract the short response from it at the end. Both approaches open a value that the standard signer treats as secret. The second nonce masks it with short noise, and the wrapped response masks it with a uniform residue. [Gyre](../test-opened/wrapped-response.md) sticks with uniform nonces and computes the high bits in MPC. Its proof, in return, reduces to the standard signer and, for its masks, to MLWE.

Other designs hide $`\mathbf{w}`$. [Quorus](https://eprint.iacr.org/2025/1163) adds to $`\mathbf{w}`$ noise as small as the key, and this noise makes the high bits of rejected attempts pseudorandom. It rounds in secret all the same. [The capped window](../test-opened/capped-window.md) and [Serac](serac.md) both assume an honest majority that preprocesses on seeds. In both, a public window on the low part covers $`c\mathbf{s}_2`$ and lets three attempts in ten pass, leaving only $`c\mathbf{s}_1`$ to be capped or tested. [Yedoma](yedoma.md), also on seeds, rounds the standard's $`\mathbf{w}`$ in secret, adds no noise to it, and leaves the standard's tests unchanged.

Once $`\mathbf{w}`$ is open, the rejection test is the problem left to solve. It can be decided by [one scalar](one-scalar-test.md) or run by [each party on its own response](../test-split/rime.md). For a short-lived key it can be [omitted](../test-skipped/short-lived-keys.md). [More room](../walls/more-room.md) works out what a verifier with no limit on hints would allow.

## Credits

This page builds on Mithril's idea ([Celi et al., 2026](https://eprint.iacr.org/2026/013), section 3.1) of opening the whole commitment under the unmodified verifier. Earlier, Threshold Raccoon ([del Pino et al., 2024](https://eprint.iacr.org/2024/184)) and Finally! ([del Pino and Niot, 2025](https://eprint.iacr.org/2025/872)) opened commitments that carry noise on both parts of the key, using purpose-built verifiers. Mithril builds on Finally!.

## Files

[Specification](../../specs/moulin-signing.md) (sections 4.3, 6 and 7.3), [proof](../../proofs/moulin-signing.md), [Lean](../../lean/Moulin/Statement/Correct.lean), [code](../../code/moulin/core).
