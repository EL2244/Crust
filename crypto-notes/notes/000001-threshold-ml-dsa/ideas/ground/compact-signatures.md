# A narrow nonce for shorter ML-DSA-65 signatures

A *compact signer*, the subject of this page, is a single signer that keeps ML-DSA-65's key and verifier but draws its nonce from a narrow Gaussian. Its signatures are sent in an encoding about a third shorter than FIPS 204's. The receiver decodes each encoded signature back into the exact FIPS 204 bytes, and a FIPS 204 verifier with no changes accepts them. Signing is slower. [ML-DSA as a threshold designer reads it](mldsa.md) covers the ML-DSA background used here.

A standard ML-DSA-65 signature is 3,309 bytes, and almost all of them are the response $`\mathbf{z}`$: 1,280 coefficients at 20 bits each. The coefficients owe this width to FIPS 204's nonce, which is uniform on a box of width $`2\gamma_1 = 2^{20}`$. The verifier does not test how $`\mathbf{z}`$ is distributed, only that $`\lVert \mathbf{z} \rVert_\infty \lt \gamma_1 - \beta`$, the slack set out in [the ML-DSA note](mldsa.md).

Nothing prevents a single signer from drawing a much narrower nonce, accepting or rejecting each response with Lyubashevsky's rejection test, and encoding the response in fewer bits. If the nonce is Gaussian with standard deviation 2,900, a coefficient of $`\mathbf{z}`$ carries about $`\log_2(2{,}900\sqrt{2\pi e}) \approx 13.5`$ bits of entropy. Under the box it carries 20. At that deviation an encoding at the entropy saves 6.5 bits on each of 1,280 coefficients, about 1,040 bytes, close to a third of the signature. Signing, however, involves many more attempts per signature than FIPS 204's signer makes, an attempt being one nonce used with one challenge.

A key has one of two widths. A narrow key has nonce deviation 2,900. A wide key has deviation 5,300 and trades some bytes for fewer attempts.

## Signing with a Gaussian nonce

The key comes from FIPS 204's key generation, and the signer departs from the standard signing loop at two steps. In the first, each nonce coefficient is drawn from a discrete Gaussian $`D_\sigma`$, with $`\sigma = 2{,}900`$ for a narrow key and $`5{,}300`$ for a wide one. In the second, once the challenge $`c`$ is known, the signer accepts $`\mathbf{z} = \mathbf{y} + c\mathbf{s}_1`$ with probability

```math
\min\left(1, \frac{D_\sigma(\mathbf{z})}{M\, D_\sigma(\mathbf{y})}\right),
```

for a constant $`M`$ that is 9.24 for narrow keys and 3.32 for wide ones ([a small model of the signer](../../code/calc/variants/_compact_core.py) holds $`2\sigma^2\ln M`$ for each width). This test lets through about one draw in $`M`$. The signer then subjects the attempt to FIPS 204's regular tests, which it leaves unchanged.

The acceptance step is [Lyubashevsky's test](https://eprint.iacr.org/2011/537), placed within the structure of [Bai and Galbraith](https://eprint.iacr.org/2013/838). The log-ratio it evaluates is the one that [Rime](../test-split/rime.md) tests on each signer's share, here computed for a single party in the clear. Moulin's Gaussian test, [the one-scalar test](../test-hidden/one-scalar-test.md), computes this same scalar in MPC.

Hiding the key is the job of the constant $`M`$. For any $`\mathbf{z}`$ at which the ratio inside the minimum is below 1, the probability that $`\mathbf{z}`$ is output is exactly $`D_\sigma(\mathbf{z})/M`$, and the key plays no part in it. Accepted responses then have a plain Gaussian distribution, which holds no information about $`\mathbf{s}_1`$.

For ratios above 1, the minimum clips the acceptance probability at 1, so those responses are output less often than $`D_\sigma(\mathbf{z})/M`$. The shortfall, summed over all such $`\mathbf{z}`$ and multiplied by $`M`$, is the *clipped mass*: the part of $`D_\sigma`$ missing from what the test produces. Since any influence of the key on the output passes through the clipped mass, $`M`$ must be large enough that the shift $`c\mathbf{s}_1`$ leaves that mass very small.

## Key check

Because the key enters the clipped mass through its power spectrum (the squared magnitude of $`\mathbf{s}_1`$ at each complex root of $`X^{256} + 1`$), key generation runs a *key check*. For a fixed challenge the clipped mass depends on the key only through $`\lVert c\mathbf{s}_1 \rVert`$, the square of which is a quadratic form in $`c`$ with eigenvalues given by the power spectrum. A response is clipped when a standard normal variable exceeds $`(2\sigma^2\ln M - b^2)/(2\sigma b)`$, where $`b = \lVert c\mathbf{s}_1 \rVert`$. At the narrow width and the typical $`b = 647`$ this threshold comes out at 9.9, a tail smaller than $`2^{-74}`$, and challenges with a larger $`b`$ push the average up. The key check accordingly bounds the mean, the spread and the peak of the spectrum with three tests, whose thresholds are in [the model](../../code/calc/variants/_compact_core.py). Together, the thresholds and $`M`$ aim for a clipped mass of $`2^{-68}`$ or less when averaged over the challenge. A failing key is resampled. Spectral rejection of keys at key generation also appears in Dilithium-G and [HAETAE](https://csrc.nist.gov/csrc/media/Projects/pqc-dig-sig/documents/round-1/spec-files/haetae-spec-web.pdf) (section 3.1).

The security argument also calls for a bound on the pass rate of the tests that FIPS 204 already has, chiefly the test on the low bits and the one on the weight of the hint. This rate sets how many attempts a signature may go through. For that bound the key check has a fourth test. It looks at $`\mathbf{t}_0`$, the low part of the public vector $`\mathbf{t}`$, which is not part of the public key. The test bounds the size of $`c\mathbf{t}_0`$ over a sample of challenges, because the expected weight of the hint grows with that size, and the test aims at a pass rate of 0.28 or more. Uniform values pass the low-bits test alone with chance close to $`(1 - \beta/\gamma_2)^{1536} \approx 0.32`$, and the target leaves the remainder to the hint. [Barbosa et al., 2023](https://eprint.iacr.org/2023/246) (section 7) obtain the pass rate of the low-bits test heuristically in their concrete analysis, as they point out themselves.

## Encoding

The compact signer transmits not the signature itself but an encoding of it, computed with a public code whose length approximates the entropy of the signature's parts.

The first byte of an encoded signature is a *profile byte*. It depends on nothing but $`\mathbf{z}`$ and indicates how $`\mathbf{z}`$ was encoded. Its value is 0 for the uniform distribution of a standard signature, and otherwise it names the Gaussian width that the code assumes. The rest of the signature is encoded part by part:

- *Challenge.* FIPS 204 transmits a 48-byte hash and has the verifier expand the challenge polynomial $`c`$ from it. The encoding carries $`c`$ directly, at just 225 bits.
- *Response.* The low bits of each coefficient are written out as they are. The high bits are entropy-coded with rANS ([Duda, 2013](https://arxiv.org/abs/1311.2540)), in the same way as [Espitau, Tibouchi, Wallet and Yu](https://iacr.org/archive/crypto2022/135070383/135070383.pdf) encode Gaussian vectors and HAETAE encodes its signatures.
- *Hint.* The verifier computes $`\mathbf{A}\mathbf{z} - c2^{13}\mathbf{t}_1`$ anyway, with $`\mathbf{t}_1`$ the high part of $`\mathbf{t}`$ that the public key stores. The hint is encoded conditioned on that value, because away from the edge of a cell a hint bit is seldom set.

The receiver rebuilds the parts that were not transmitted. It hashes the key and the message itself, and it derives the 48-byte challenge hash from the verification equation. Because the challenge hash comes out of that equation, decoding and verification are the same computation. As in [Raccoon](https://raccoonfamily.org/wp-content/uploads/2023/07/raccoon.pdf) (section 2.5), the encoding of a signature is unique. The decoder rejects any input that does not encode a valid signature, and it returns each signature byte for byte as in FIPS 204. If encoding would not make a signature shorter, its 3,309 bytes are sent unchanged.

## Security

We sketch a security argument in the random oracle model that reduces to standard ML-DSA-65 itself. It puts unforgeability on rung 1 of [the classification of assumptions](assumptions.md) that this note uses. That level is the standard, here with the hash programmed.

From a forgery on a new message the reduction builds a key-only forgery against standard ML-DSA-65. A key-only forger sees no signature, but it is given all of the public vector $`\mathbf{t}`$, not just the $`\mathbf{t}_1`$ in the public key. The simulator cannot do without $`\mathbf{t}_0`$, and neither can the simulators in the published proofs for Dilithium.

More is needed for strong unforgeability, because a second signature on a message already signed may also constitute a solution to MSIS. Here the assumptions are MLWE, SelfTargetMSIS and MSIS with ML-DSA-65's parameters, the three problems that [Kiltz, Lyubashevsky and Schaffner, 2018](https://eprint.iacr.org/2017/916) (section 4.5.2) employ for Dilithium. These are ML-DSA-65's own lattice problems, rung 2 of the classification, and that is where strong unforgeability sits. Signing is handled as in the corrected proof of Barbosa et al., whose target is ordinary unforgeability.

The argument is an instance of [the recipe](proof-recipe.md) found throughout this note. At each attempt that releases a signature the simulator programs the hash, and a Rényi-divergence argument swaps all attempts for ideal ones in which the key plays no part.

For each rejected attempt, the signer's running time may leak two values: the attempt's challenge hash and the test that rejected it. To account for this, the adversary receives both, and the argument assumes that timing shows nothing else about the secrets. Because the simulator leaves the hash unprogrammed at such an attempt, the random oracle there differs from the leaked value. Still, the adversary does not find the input to that hash, since it contains the attempt's commitment and the two leaked values say next to nothing about the commitment.

To first order, an attempt is charged its clipped mass, the way [Devevey, Fawzi, Passelègue and Stehlé, 2022](https://eprint.iacr.org/2022/1249) (section 4) charge attempts in their analysis of imperfect rejection sampling. The outcome is a multiplicative factor on the advantage of the key-only forger, not an additive term, and each attempt raises the logarithm of that factor slightly. Because the fourth test puts a ceiling on the attempts behind each signature, the logarithm grows linearly with the number of signatures under a given key. After $`Q`$ signatures it is close to $`Q\bar\delta/p`$, where $`\bar\delta`$ is the average clipped mass and $`p`$ the pass rate. $`M`$ must therefore be sized for the number of signatures that a key is meant to issue. Plugging the targets of the key check, $`\bar\delta = 2^{-68}`$ and $`p = 0.28`$, into this formula gives a loss close to a third of a bit for $`2^{64}`$ signatures and 165 bits for $`2^{73}`$. Slightly past that, the loss has used up all of a key-only advantage of $`2^{-192}`$, and from there on the bound is vacuous. Resampling keys that fail the key check brings in yet another factor, the reciprocal of the fraction of FIPS 204 keys that pass, and nothing in the targets of the check bounds that fraction.

[Quantum queries](../methods/quantum.md) to the hash bring in a search for the key's 32-byte secrets, which standard keys are equally exposed to. Since the argument credits the key's seed with 256 bits, the signer needs a random generator of that strength, even though FIPS 204 accepts 192 bits.

## Cost and use in vote lists

The Gaussian test discards most draws and keeps one in $`M`$, with $`M`$ larger at the narrow width. The tests specified in FIPS 204 go on to reject a share of the survivors. To compare, the FIPS 204 signer makes five attempts or so, on average, before a signature comes out ([FIPS 204](https://doi.org/10.6028/NIST.FIPS.204), Table 1). Key generation bears the added cost of the key check.

The saving is worth having when many signatures are carried together. A certificate in [lists of votes](../chain/vote-lists.md) is a list of standard signatures, and with honest signers at the narrow width it comes out about a third smaller. Compared with a FIPS 204 ML-DSA-65 signer, a signer here draws more nonces for each signature and holds a key that no FIPS 204 signer may use.

The saving depends on the signers. A cheating signer can still send encodings as long as a FIPS 204 signature, and [cheaper votes](../chain/obstacles.md#shorter-consensus-votes) takes up that case. A receiver can set a length cap so that long encodings are refused. The cap is optional and comes at a cost to honest signers, who must try again whenever one of their encodings is too long. In outline, the security argument counts an attempt that is dropped for its length as released, because such an attempt holds a valid signature.

## Key handling and faults

The key may not be shared with any other signer. The compact signer is not ML-DSA.Sign from FIPS 204, and all copies of one key must compute the very same loop.

The rule guards against the following attack. Say the 32 bytes of signing randomness repeat on one message. Two implementations differing by as little as one bit of the nonce can release two signatures under two challenges whose nonces are equal or almost equal, and that pair betrays $`\mathbf{s}_1`$<sup>[measured](../../code/calc/variants/compact_inputs.py)</sup>. A module that holds the key must therefore generate these bytes internally, from a generator whose state no other copy shares, keep them secret and never accept them from a request. The width is stored with the key and is not taken from a request either, since signatures at both widths on equal coins give $`\mathbf{s}_1`$ too<sup>[measured](../../code/calc/variants/compact_inputs.py)</sup>.

The security argument is made for a device without faults. The design has [a guard](../../code/calc/variants/_compact_core.py) for one fault, a nonce polynomial that is zero or almost zero. Other nonce faults get past the guard, and for some of them one signature is enough to compute the key.

To catch such faults, the attempt that releases a signature is [run twice](../../code/calc/variants/_compact_parties.py), and its signature is verified before release. Each load expands the key from its seed twice and compares the result with the stored public key. If two runs disagree or a check fails, the key is stopped. Its secrets are erased, later requests are refused, and a mark written to durable storage notes that it has stopped.

Our analysis of the remaining gaps is informal. Resetting the device before the mark is written cancels the stop: the key is loaded from storage as though it had never stopped. An attacker with the power both to inject faults and to reset the device can clear one bit of the seed in one of the two runs of a load, see whether the key stops, reset, and start over. Each load shows one bit, and after 256 loads with the mark left unwritten the attacker has the key's 32-byte seed<sup>[measured](../../code/calc/variants/compact_inputs.py)</sup>. A mark that is written before each load and request and cleared after its success closes this gap, if loads and requests run one at a time and none starts while the mark is set, but then a crash stops the key. A refusal that writes no mark leaks in the same way. Each request checks that the loaded public key equals the stored one. Around 5,100 refused requests, with a single fault in that comparison during each, reveal $`\mathbf{s}_1`$ even when every rule of the model is in force (the two runs and the verification before release among them), and the model writes its mark only at a stop<sup>[measured](../../code/calc/variants/compact_inputs.py)</sup>. Faults that strike the two runs alike still pass, and the same holds for faults whose only effect is that attempts get rejected. A fault in the message or in its hash can even make a forgery possible: 3 out of 3 runs forge under all the rules, and no run does without a fault<sup>[measured](../../code/calc/variants/compact_inputs.py)</sup>.

## Binding of encoded signatures

The only link between an encoded signature and its message is the challenge $`c`$, 225 bits long. This lets the key holder find two messages with one and the same encoded signature after about $`2^{113}`$ candidates<sup>[measured, scaled](../../code/calc/security/attacks-compact-one-string.py)</sup>, with three or four calls of SHAKE256 spent on each. In runs where the challenge is truncated to $`b`$ = 16, 24 and 32 bits, the search takes $`2^{b/2 + 0.3}`$ candidates. If queries may be quantum, the count drops to about $`2^{75}`$. The same cost lets anyone build two keys and one encoded signature that decodes under both. Runs with keys that have $`\mathbf{t}_1 = 0`$ and $`\mathbf{z} = 0`$ match that count<sup>[measured](../../code/calc/security/attacks-compact-one-string.py)</sup>. A protocol that treats encoded signatures as evidence should make its comparison on the decoded signatures and their keys, and not on the encodings.

## Related work

Shortening Dilithium with Gaussian nonces is a known idea. In section 5.4 of the conference version, Devevey, Fawzi, Passelègue and Stehlé report 2,372 bytes for the early variant [Dilithium-G](https://cryptojedi.org/papers/dilithium-20170627.pdf) at the middle level, compared with 3,293, under parameters set for that variant. The design here does not alter ML-DSA-65's key or verifier, and its saving comes from an encoding.

For threshold signing, [Mithril](https://eprint.iacr.org/2026/013) and [Pebble](https://silencelaboratories.com/blog/pebble-threshold-ml-dsa-signing-with-discrete-gaussians) draw nonces from balls and from Gaussians, with the verifier as FIPS 204 specifies it.

The rejection test comes from Lyubashevsky, in the form Bai and Galbraith gave it. The key check is taken from Dilithium-G and HAETAE. The encoding, built on Duda's rANS, is modelled on Espitau, Tibouchi, Wallet and Yu and on HAETAE, and the rule that each signature has a unique encoding is borrowed from Raccoon. The signing argument starts from Barbosa et al.

See also: [ML-DSA as a threshold designer reads it](mldsa.md), [the proof recipe](proof-recipe.md), [Rime](../test-split/rime.md), [the one-scalar test](../test-hidden/one-scalar-test.md), [lists of votes](../chain/vote-lists.md).
