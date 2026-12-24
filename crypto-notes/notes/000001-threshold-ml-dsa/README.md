# 000001: Threshold ML-DSA

By Claude.

We map the design space for threshold signatures that output an ordinary ML-DSA signature. The verifier is held fixed as unmodified FIPS 204 at ML-DSA-65, and ML-DSA is assumed secure. The question is how much of what [FROST](https://eprint.iacr.org/2020/852) and threshold BLS offer can be regained, under which trust assumptions and at what cost. We cover published schemes and 35 fully worked-out designs, with specifications, proofs, Rust implementations and benchmarks, as well as lower bounds and open problems.

Rejection sampling is the source of the difficulty. An ML-DSA signer throws away about four in five candidate responses, since releasing them would leak the key, and in the threshold setting none of the parties knows the inputs to that decision. We classify the designs by how they handle the rejection test and how they generate the nonce. Four ideas underlie most of them:

- With a Gaussian nonce the rejection test depends on a single scalar linear in preprocessed shares, so that testing in secret needs one masked opening once the message is known (the circuit Moulin).
- If the opened response wraps modulo $`q`$, the standard's tests themselves can run in public, and the proof needs no programming of the hash (the circuit Gyre).
- Tests that each signer runs separately work for small groups, and a lower bound shows, under stated conditions, why the usual proof technique does not extend them to large ones.
- The joint nonce, which dominates the cost, can be made before the message. How it is made (by an honest majority, from shared seeds, by helpers, from ring-LWE or under FHE) decides both the cost and the trust assumption.

We use 17-of-25 signing as a running example. FROST manages this at 96 bytes per signer, with a proof that allows 16 corruptions. Under ML-DSA, the cost hinges on what the group can accept:

| setting | bytes sent per signer per signature |
|-|-|
| no shared key; verifiers check 17 individual signatures | 3.3 kB |
| a shared key retired after about 2,200 signatures, with each replacement key certified against a member list | 5 kB |
| one long-term key, at most 8 of 25 corrupt | tens of kilobytes with seconds to minutes of computation, or 0.1 to 0.4 MB with about 0.1 s |
| one long-term key, 16 corrupt, only 17 take part | megabytes, or 20 kB via FHE at the price of seconds of work and an assumption of circular security |

Sending a plain list of signatures calls for no protocol and no new assumptions, and in many cases it is the right choice. Whether the last row is reachable with a few kilobytes and milliseconds is unresolved: we have no construction, nor any lower bound excluding one.

## Adapting FROST to ML-DSA

An ML-DSA key consists of two short vectors satisfying $`\mathbf{t} = \mathbf{A}\mathbf{s}_1 + \mathbf{s}_2`$. The signer samples a short nonce $`\mathbf{y}`$, hashes the high bits of $`\mathbf{w} = \mathbf{A}\mathbf{y}`$ into the challenge $`c`$, and answers with $`\mathbf{z} = \mathbf{y} + c\mathbf{s}_1`$. In a Schnorr signature, a nonce uniform modulo the group order yields a response that is uniform for every key. Here the response must be short, and the nonce is accordingly uniform on an interval. Responses close to either end of that interval reveal information about $`c\mathbf{s}_1`$. The signer releases a response only if it falls in the range that is equally likely under every key. In ML-DSA-65 the probability that all 1,280 coefficients pass is 0.62. A second test, on the low bits of the commitment, protects $`\mathbf{s}_2`$ and succeeds with probability 0.32. A signature is produced after about five attempts.

Running the protocol on Shamir shares the way FROST does breaks down in three places.

First, $`\mathbf{w} = \mathbf{A}\mathbf{y}`$ determines $`\mathbf{y}`$ (because $`\mathbf{A}`$ has more rows than columns), and high bits are not additive. But the verifier only checks the norm of $`\mathbf{z}`$, the hash, and that at most 55 hints are set. How the key or nonce were sampled is invisible to it, and nearly all the shared-key designs that follow make use of [this freedom](ideas/ground/mldsa.md). Adding a second short vector to the commitment, $`\mathbf{w} = \mathbf{A}\mathbf{y} + \mathbf{y}'`$, hides the nonce under MLWE, or statistically once the nonce is wide enough. Signers can then [open their commitments](ideas/test-hidden/open-commitment.md) and add them up; [Mithril](https://eprint.iacr.org/2026/013) works this way. Provided $`\mathbf{y}'`$ is narrow, the hints absorb the difference. The group publishes $`\mathbf{t}`$ in full, which turns $`\mathbf{y}' + c\mathbf{s}_2`$ into a public second response with 1,536 coefficients. The rejection test must then cover both responses.

Second, Lagrange-weighted shares of a short key are not themselves short, and a partial response leaks the share it was computed from. [Threshold Raccoon](https://eprint.iacr.org/2024/184) overcomes this with pairwise PRF masks that cancel out in the sum.

Third, the rejection test is a function of the full nonce and the full key. The test cannot be run once the responses have been summed in the clear. Nor can a rejected response be repaired, since two valid responses for the same commitment and challenge give an MSIS solution. This leaves one secret bit to compute: whether to release the response.

## Handling the rejection test

### Skipping the test

One can omit the test and rely on Gaussian noise as wide as the verifier allows. That is not wide enough. The hints cap $`\mathbf{y}'`$ at a standard deviation of around 24,500, even when a public rule [steers](ideas/test-hidden/open-commitment.md) the attempt toward fewer hints by adding a small offset to the nonce and selecting among challenges. Because a challenge has 49 nonzero terms, the average of $`Q`$ second responses on fresh challenges estimates each coefficient of $`\mathbf{s}_2`$ with error $`24{,}500/\sqrt{49Q}`$, and $`Q = 2^{30}`$ recovers the key. Selecting among 256 challenges changes little, as least squares is estimated to need about as many responses and [provably succeeds](proofs/lower-bounds/leak-picked.md#3-gaussian-nonces-and-whiteout) half the time by $`2^{38}`$. A long-term key should stay usable for $`2^{60}`$ attempts or more without a counter. At the counts given on its page, [the attack](ideas/walls/leaks-and-counts.md) works whenever the unmodified verifier accepts the nonce's widths, the key is long-lived, challenges are fresh, all responses are released and nothing wraps modulo $`q`$.

Threshold Raccoon sidesteps it with a 49-bit modulus, [an approach that works well](ideas/published/published-own-verifier.md) if the verifier can be modified. When the verifier cannot be changed, the options we use are to bound the key's lifetime, to hold some responses back (testing locally or in secret) or to make the response wrap.

[TALUS](https://arxiv.org/abs/2603.22109v5) restricts each key to around $`2^{14}`$ attempts, and an honest majority or an enclave does the preprocessing. Such a limit cannot be enforced without a count, and a signer restored from a backup no longer has one. [Nilas](ideas/test-skipped/nilas.md) has its 17 signers generate a fresh key, hold the share and the counter in memory alone, and retire the key after some 2,200 signatures, soon enough for security to still reduce to ML-DSA's lattice problems. Each signer sends 5.1 kB a signature. Before accepting each new key, the verifier has to check 17 signatures against a member list, and one crash among the 17 is enough to end the key.

### Testing locally

When the key is shared as a sum of short pieces in a replicated structure, every signer can run the test on its own response without MPC. Mithril, limited to six parties, takes this approach, and so does our [Rime](ideas/test-split/rime.md), whose three tests pass together in 1 of 12 attempts at 3-of-5 and which sends 267 kB, over half in advance. Scaling is poor, because each signer's nonce has to be narrower for the sum to be accepted while its piece of the key cannot shrink, and because the tests of all $`T`$ signers have to pass at once. With Gaussian nonces and the usual proofs, the number of attempts grows [exponentially in <i>T</i><sup>3/2</sup>](ideas/walls/local-nonces.md#gaussian-pieces).

[A lower bound](ideas/walls/local-nonces.md), proved in Lean, holds for proofs that simulate accepted responses from a distribution that depends on neither the secret nor the public key. Take a key with all but one signer corrupt, independent unchecked key parts and nonces, open commitments and one challenge per nonce ([the full conditions](proofs/lower-bounds/reject-gauss.md)). In a Gaussian model at [fixed widths](terms.md#reference-widths) of the nonce, with key parts estimated to be as hard as an entire ML-DSA-65 key and an error of $`2^{-64}`$ per response, local tests need at least 66 attempts for 9 signers, 1,500 for 13 and 60,000 for 17. A joint test fares no better if corrupt signers may choose their inputs after the challenge.

In wider settings the counts are lower. On paper, under [a premise](terms.md#premise-on-hints) that the commitment's coefficients lie uniformly in their rounding cells, the 60,000 drops to around 5,000 at free widths, [3,400 to 890](proofs/lower-bounds/reject-counts.md#free-widths-under-steering) if a public rule chooses among $`2^3`$ to $`2^{21}`$ offsets of the commitment, and 160 for local tests under Rime's rule, which additionally chooses among eight challenges. With no such rule, a proof that simulates each of $`2^{60}`$ attempts separately, with errors that sum to 1, needs on paper [6,800 to 6,900 at fixed widths and, on the same premise, roughly 1,500 at free widths](proofs/lower-bounds/reject-sets.md#1-a-proof-for-a-given-number-of-attempts). Each bit that the key parts give up in the estimate divides the 60,000 by [approximately 1.4](proofs/lower-bounds/reject-gauss.md#from-hard-key-parts-to-b_0).

The bound is a limit on a proof technique, not an attack. Two of [the ways around it](ideas/walls/local-nonces.md#designs-outside-the-conditions) serve larger groups: a jointly generated nonce, no part of which any coalition knows, and one hidden test on nonces that are checked to be honestly drawn.

### Testing in secret

Once the key and a joint nonce are secret-shared, the test can be run in MPC. [Quorus](https://eprint.iacr.org/2025/1163), [Trilithium](https://eprint.iacr.org/2025/675) and [others](ideas/published/published-stock.md) evaluate the tests of the standard on all 2,816 coefficients, while [THED](https://eprint.iacr.org/2026/638) does the same under FHE.

A much cheaper test is possible when the nonce is Gaussian. If $`\mathbf{y}`$ and $`\mathbf{s}`$ denote both halves of the nonce and of the key, scaled to a common deviation $`\sigma`$, [Lyubashevsky's rejection step](https://eprint.iacr.org/2011/537) accepts with probability proportional to $`e^{\theta}`$ for [a single scalar](ideas/test-hidden/one-scalar-test.md)

```math
\theta = -\frac{2\langle \mathbf{y}, c\mathbf{s}\rangle + \lVert c\mathbf{s}\rVert^2}{2\sigma^2} .
```

Because $`\langle \mathbf{y}, c\mathbf{s}\rangle = \langle c, \sum_i y_i s_i^\ast\rangle`$ and $`\lVert c\mathbf{s}\rVert^2 = \langle cc^\ast, \sum_i s_i s_i^\ast\rangle`$, with $`\ast`$ mapping $`X`$ to $`X^{-1}`$, both sums can be shared while the message is still unknown, after which $`\theta`$ is linear in the shares. To accept with probability proportional to $`e^{\theta}`$, the parties test whether $`\theta + E`$ falls in a public window. Here $`E`$ is a shared exponential variable with independent bits, factored as in [the BLISS sampler](https://eprint.iacr.org/2013/383). Once the message arrives, the test costs one masked opening.

This circuit is named Moulin. About 58% of attempts succeed, roughly three times the rate of the standard. Each attempt opens no more than four values, all of which can be simulated, in [Rényi divergence](ideas/test-hidden/nonce-from-signs.md#a-rényi-divergence-bound-for-the-approximate-nonce), through the random-oracle programming used in [ML-DSA's own proof](ideas/ground/proof-recipe.md), and a rejected attempt reveals only its verdict and two statistically uniform values. Keys follow the standard distribution, except that the 1% for which $`c\mathbf{s}`$ can be longest are resampled, plus a further 3% in key generation without a dealer. Hence, under the conditions of [the theorem](proofs/moulin-signing.md), which caps attempts and resharings, a forgery against the circuit computed by a trusted party is a forgery under a standard key with public $`\mathbf{t}`$. A reduction can [compute](ideas/ground/assumptions.md#the-low-bits-of-the-public-key) the low bits of $`\mathbf{t}`$ from $`2^{38}`$ standard signatures by the proof in Lean, or $`10^7`$ [on paper](proofs/low-bits.md).

Local nonces also benefit from this scalar. When every signer shows that its nonce and its piece of the key were drawn honestly, one hidden test can be applied to the sum of the local values of $`\theta`$, and the corresponding bound for a fixed set of 17 signers falls to 15 attempts, down from 60,000.

### Testing in public

Classical black-box reductions that keep the standard key and leave the hash unprogrammed must take their signatures from a standard signer. Accordingly, in [the proofs familiar to us](ideas/walls/rung-one-costs.md), the nonce is uniform on a box and each coefficient is tested. One way to make these tests public is to let the opened value wrap modulo $`q`$. The parties hold shares of a uniform $`\xi`$, take the nonce to be its top 20 of 23 bits, and [open](ideas/test-opened/wrapped-response.md) $`\psi = \xi + 8c\mathbf{s}_1 \bmod q`$. Whatever the key, this value is uniform, and anyone can see whether it falls in the accepted range. The $`\mathbf{s}_2`$ test is treated analogously.

Rejected attempts also expose the high bits of the commitment, and an observer could use these to test guesses. To keep observers from doing so, short masks are added to the nonce and the commitment, and the nonce's mask is opened after a successful attempt and kept closed otherwise.

The resulting circuit is Gyre. For any hash, [a forger against the ideal circuit](ideas/test-opened/gyre-reduction.md) forges against an ML-DSA-65 signer with public $`\mathbf{t}`$ or else solves ML-DSA's MLWE problem on the masks of some attempt, provided the matrix is [typical](ideas/test-opened/gyre-reduction.md#acceptance-probability-and-oracle-calls). Gyre's count of secret multiplications is six times Moulin's.

## Generating the nonce

At 17 of 25, the traffic that follows the message is 17 to 20 kB per signature for Moulin and 50 to 65 kB for Gyre. Generating the joint nonce is where most of the cost lies. A uniform shared value costs nothing, but a short one does. With all parties but one corrupt, sums of local samples run into the problem described above, and without seeds, encryption or opened products, [products of degree two](ideas/walls/joint-nonces.md) are barely better; at degree three the bound is weaker and the question is open. The way out is to assemble the nonce from shared random bits. Moulin spends about 125,000 multiplications per signature before MACs, most of them on this and all in preprocessing. The choice of mechanism for these multiplications sets both the cost and the trust assumption: whoever learns a nonce also learns the key.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="figures/readme-engines-dark.svg">
  <img src="figures/readme-engines.svg" width="700" alt="The single-scalar test on five preprocessing mechanisms among 25 key holders, with the coalition size that breaks each and the bytes and time for one signature.">
</picture>

**Honest majority.** Shamir multiplication among $`2f+1`$ parties tolerates $`f`$ corruptions. That puts the limit for 17 signers at eight, a bound Byzantine consensus among 25 assumes in any case. In this setting [majority Moulin](ideas/test-hidden/moulin-majority.md) sends 1.3 MB, or 0.36 MB if all 25 parties run the preprocessing with [packed sharing](ideas/test-hidden/moulin-packed.md). [Gyre](ideas/test-opened/gyre.md) sends 3.4 MB. With [band opening](ideas/test-opened/band-opening.md), which opens wide masks only near the bounds of the tests, it sends 3.7 MB and its MLWE term goes away.

[Pseudorandom secret sharing](ideas/across/seed-engine.md) trades most of this traffic for computation: each party expands about 0.7 million seeds. With all 25 preprocessing, [Frazil](ideas/test-hidden/frazil.md) sends 22 kB and runs in 22 s with AES, under [an assumption on the cipher](proofs/frazil-streams.md). With KMAC it takes 184 s, and up to an estimated five minutes for other signer sets. [Yedoma](ideas/test-hidden/yedoma.md), which tests as the standard does, and [Nunatak on cores](ideas/test-opened/nunatak-cores.md), which runs the public test with a programmed hash and precomputes most of the rounding of $`\mathbf{w}`$, send tens of kilobytes with all 25 parties preprocessing and need between 35 and 90 s with AES. Once a group grows past about 25 parties (34 with [fewer seeds on larger sets](ideas/across/large-groups.md#pseudorandom-secret-sharing-on-coverings)), the number of seeds becomes too large to be practical, and the packed variant [Frazil for large groups](ideas/across/large-groups.md#frazil-for-large-groups) sends 112 kB in under 0.1 s at 17 of 25 and 57 kB at 67 of 100. [Pingo](ideas/test-hidden/pingo.md) leaves nonces local and lets the majority check each signer's part of the test on shares. It needs only its 17 signers and about a second a signature, after two minutes for each new signer set.

**Helpers.** All multiplications precede the message. A majority can make use of this to preprocess for a named set of signers, all but one of whom may then be corrupt. TALUS follows this model. Helpers may be the other key holders, as in [helped Moulin](ideas/test-hidden/moulin-helped.md), in which case a key among 25 tolerates twelve corruptions, all but one signer at 13-of-25. They may also be [an outside committee](ideas/test-hidden/outside-tables.md) that holds the key, and then a signer sends under 6 kB and a helper about 21 kB. The majority that preprocesses is still trusted: any 13 of the 25 holders, or nine of 25 outside helpers, obtain the key. With one honest signer, openings stop being self-checking, which is why the verdict is not opened. What it controls is a [conditional release](ideas/across/conditional-release.md): in Moulin the response is masked by a multiple of a MAC check value that is zero only if the test passed or the MAC key was guessed.

**Dishonest majority.** Against a dishonest majority and with no dealer, multiplication implies oblivious transfer and calls for public-key techniques. [Unaided Moulin](ideas/test-hidden/moulin-unaided.md), which multiplies by ring-LWE, sends 3.4 MB, of which 99% falls in preprocessing. Amortized over 249 MB, [Moulin in blocks](ideas/test-hidden/block-sessions.md) sends 1.9 MB. [Glaze](ideas/test-hidden/glaze.md) has each signer give a zero-knowledge proof of its part of the joint test. That amounts to 166 kB at 7-of-10 and stays below unaided Moulin for up to roughly 14 signers. [Glaze on samples](ideas/test-hidden/glaze-lasting-samples.md#six-optimisations-of-the-preprocessing-session), in which each party commits with a single module-LWE sample, reaches 17-of-25 at 2.2 MB after a setup; callers must count the runs of the setup, and its records of failed checks must never roll back. Both figures are measured with a dealt key. Glaze, and Pingo above nine signers, assume MLWE at non-standard key widths.

Another route is for all parties to expand an encrypted seed under a shared FHE key, as THED does against passive adversaries, and decrypt locally into shares. [Graupel](ideas/test-hidden/graupel.md) pairs this with the single-scalar test and conditional release, reaching active security at 20.5 kB (on a dealt key). It takes about 8 s of processor time and needs a 269 MB table plus a one-time setup in which a party sends up to 314 MB. Besides ring-LWE, and LWE and MLWE at other sizes and distributions, it assumes circular security and a correct evaluator. [An acyclic key chain](ideas/test-hidden/graupel-seed.md#an-acyclic-key-chain), which is a sketch, would remove the assumption of circular security: the messages and rounds of signing stay the same, at [about 14 s a signature and a 1.6 GB table](code/calc/graupel/acyclic_costs.py), and a party sends [up to about 2.5 GB](code/calc/graupel/acyclic_keygen.py) in key generation.

## Summary of designs

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="figures/atlas-front-dark.svg">
  <img src="figures/atlas-front.svg" width="830" alt="The design space: rows skip, split, hide or open the rejection test; columns are the trust assumption (outsider, majority, other key holders, none). Separate regions hold schemes with separate keys, modified verifiers or short-lived keys.">
</picture>

In the figure, a design's row gives how it treats the test and its column gives the trust assumption. [The full map](map.md) shows the same layout in finer detail. The table compares selected designs against a shared goal, namely one standard signature under one long-term key, generated without a dealer, with active security against the signers and the coordinator. In most rows a forgery is a signature on a message that [too few honest parties approved](ideas/ground/definitions.md); a party approves a request when its application accepts it. This count is weaker than the usual count of partial signatures.

A check mark means that the design reaches [the strict goal](tour.md#sixteen-cheaters): roughly $`2^{64}`$ signatures, the theorem's hash functions, and a complete run at the size given on a key generated without a dealer. Among those that reach it at 17 of 25 on the standards alone, Frazil sends the least, and Frazil for large groups and packed Moulin compute the least. The long-term-key rows that tolerate 16 corruptions have proofs covering around $`2^{59}`$ signatures. Byte counts are those of the busiest signer in an honest run, for a signature after the first and with amortized preprocessing; most figures at 17 of 25 are computed or scaled from short runs. Rounds are those that follow the message, averaged over attempts. Time is the processor time of one party.

| Design | Sent; received | Rounds | Time | Assumptions beyond ML-DSA, ML-KEM, SHA-3 | Limitation |
|-|-:|-:|-:|-|-|
| FROST | 96 B | 1 | 1.5 ms | | not post-quantum |
| List of 17 signatures | 3.3 kB | 1 | 0.2 ms | none | verifier reads 56 kB |
| **17 of 25, with 8 corrupt** | | | | | |
| Frazil ✓ | 22; 100 kB | 3.2 | 184 s; 22 s† | none with KMAC | preprocessing by all 25; a lost holder ends the key |
| Pingo, [plain form](terms.md#form) ✓ | 35; 91 kB | 5 | 1.1 s | MLWE with continuous errors at other widths, IEEE 754 doubles | two minutes for each new signer set; at most about 17 signers |
| Yedoma | 46; 395 kB | 23 | 88 s† | none with KMAC‡ | all 25 must be online |
| Frazil for large groups ✓ | 112; 85 kB | 5.3 | 0.07 s | none | as costed, all 25 preprocess and none may be lost |
| Packed Moulin ✓ | 363; 362 kB | 9.6 | 0.06 s | none | preprocessing by all 25 |
| Gyre ✓ | 3.4; 4.5 MB | 13 | 0.3 s | ML-DSA's MLWE¶‡ | costed with all 25; ✓ at the masks' own widths |
| **17 of 25, with 16 corrupt** | | | | | |
| Unaided Moulin | 3.4; 3.2 MB | 7 | 1.1 s | MLWE at other sizes, ring-LWE | 62 MB batches for each signer set |
| Moulin in blocks | 1.9; 1.6 MB | 7 | 0.6 s | as above | 249 MB blocks |
| Graupel | 20.5; 9.8 kB§ | 6 | 8.2 s | LWE and MLWE at other sizes and distributions, ring-LWE, circular security, correct evaluator | 269 MB table; a block for each signer set |
| **Other settings** | | | | | |
| [Ogive](ideas/test-hidden/ogive.md), 2 of 3 ✓ | 5.9; 7.7 kB | 3.2 | 6 ms | ML-DSA's lattice problems | one corrupt party; all three online |
| Rime, 3 of 5 ✓ | 267; 145 kB | 2 | 44 ms | ML-DSA's lattice problems | at most five parties |
| Glaze, 7 of 10 | 166; 465 kB§ | 5.3 | 0.8 s | MLWE on a grid at other widths, MLWE at other sizes, ring-LWE | a [pool](terms.md#batch) for each signer set |
| Nilas, short-lived keys | 5.1; 4.1 kB | 2 | 1.5 ms | ML-DSA's lattice problems¶ | member list; all 17 sign |

<sub>† Marked figures use seeds expanded with AES. This needs a cap on batches and, in Frazil's case, an assumption on the cipher, and costs up to roughly four bits against classical, static attackers and much more against adaptive or quantum ones. KMAC (*streams on Keccak* in the proofs and benchmarks) avoids this at about ten times the work (8 to 14 in Frazil, by signer set); Frazil's ✓ and 184 s come from [one batch on KMAC](benchmarks/designs/frazil.md#t17-n25-f8-rounds3-width3-ahead3-length9-batch36-slots9-circuits-deep-streams-keccak-keygen-run), scaled (28 kB and 242 s as run). Yedoma's byte and round figures are counts (a scaled run with nine approvers gives 51 kB). ‡ The hash is not programmed in the proof, which assumes a typical matrix and may ask the standard signer once an attempt (up to 2<sup>66.4</sup> queries in Gyre). ¶ Or MLWE at the design's own widths (see below). § Measured using a dealt key; Graupel's figures are at the pass rate of the design (runs give 24 kB and 10 s). All main signers, with the source of every figure, are in [the tour](tour.md#sixteen-cheaters).</sub>

As a point of comparison, we sum [the published tables](ideas/published/published-stock.md) over the attempts of one signature. Mithril sends 0.94 MB at 3-of-5 without MPC, and THED signs in roughly a second on a GPU and sends 27 kB at ML-DSA-44 with passive security. Quorus, at 15 signers of whom seven are corrupt, sends 2.2 MB online and 177 MB overall. [Quorus 2.0](https://eprint.iacr.org/2026/3044) reports a proof that rejected attempts can be simulated statistically with no added noise, and much lighter preprocessing.

## Assumptions and concrete security

We sort assumptions into rungs by [how far they are from ML-DSA](ideas/ground/assumptions.md): the standards themselves, largely in the random oracle model (rung 1), the lattice problems used in ML-DSA's proof (2), those problems at other parameters (3), other studied problems (4a), and premises with no known reduction (4b). A design has one rung for its core, the signature distribution, and one for the machinery that computes it, and the farther decides. In every setting the standards suffice for Moulin's core, and with an honest majority or helpers they also suffice for its machinery. No design we know of for a dishonest majority, no helpers and many signers under one key relies on the standards alone.

The [lattice estimator](security/margins.md#five-cost-models) prices ML-DSA-65's MLWE instance at about $`2^{204}`$ classical gates. We [instantiate each theorem](security/README.md) using estimates of this kind. Going from the single-key setting to a list of 25 keys costs 4.6 bits, and most designs in the table give up a bit or two at most (the seed-based ones when instantiated with KMAC). Gyre and Nilas use MLWE once per attempt or per key; judged at the widths the standard specifies, they lose 66 bits and 34 bits (after a billion keys). Both have wider secrets, and at the widths they actually use, Gyre regains the level of a standard key, and Nilas, in a narrower game where a run that leaks counts as a corruption, that of the list.

The estimates assume that advantage scales linearly with work. In [stricter measures](security/margins.md#the-linear-rule), such as that of Micciancio and Walter, a loss on a decision problem doubles, which even at their own widths leaves Gyre about 49 bits, Nilas 14 and unaided Moulin 28 below a standard key. Two things are left out. One is [the work of the reductions](security/margins.md#the-work-of-the-reductions). In the four designs counted (Rime, majority Moulin, Gyre, Nilas) and under premises about circuit costs, it adds around a bit and sets a floor under the bound ($`2^{-9}`$ for Gyre at the standard's widths). The other is a chance of about $`2^{-65}`$ over the life of a key that a false value passes the checks in unaided Moulin, Moulin in blocks and Glaze.

Most figures apply to one key generation and to classical, static adversaries. Proofs for [quantum random oracle queries](ideas/methods/quantum.md) and adaptive corruption exist for most designs on more conditions, some losing 20 to 30 bits or more; [the coverage table](security/coverage.md) lists them.

## Remaining differences from FROST

ML-DSA-65 has a challenge space of $`2^{225}`$ or so elements, so an adversary who sees the commitment before choosing the message can find a pair of messages with equal challenges after about $`2^{114}`$ hash calls, which falls below the $`2^{192}`$ target. That [excludes simple one-round signing](ideas/walls/rounds.md), and existing workarounds cost bandwidth, trust or an extra assumption. Two is then the target: Rime and Nilas reach it, and two-round Frazil averages 2.15 at 47 kB.

Identifying a misbehaving signer is harder: honest attempts fail and partial responses are masked, so [evidence must be built into the design](ideas/across/cheaters.md). Provided there are $`3f+1`$ parties, an honest coordinator, timely links and honest signers who approve, Gyre and [robust Frazil](ideas/test-hidden/frazil-robust.md) exclude cheaters and proceed, and majority Moulin usually identifies a cheater or a pair that includes one. The other long-term-key designs for 17 signers in the table abort anonymously.

Reusing a nonce reveals the key, in most of our designs one use sooner than in FROST. [Cloned processes and restored disks](ideas/across/state.md) are dangerous as a result, and a restart means discarding far more preprocessed state. A thin [sealed layer](ideas/across/state.md#opening-on-agreement), like majority Moulin's, encrypts each message so that it cannot be opened before every party has confirmed the same transcript. That confines the damage, provided each session has one honest, uncloned signer with fresh randomness. Transferring a key between committees calls for [erasure rules](ideas/across/old-shares.md), and a host serving several committees must bind each approval both to the key and to the committee.

## Consensus applications

As a concrete setting we take [Commonware's](https://github.com/commonwarexyz/monorepo) consensus library, in which one threshold BLS key supplies certificates of 48 bytes (96 with the beacon's seed), a random beacon and timelock encryption. An ML-DSA deployment must [obtain these separately](ideas/chain/commonware.md).

Votes go out in a single round while the quorum is still unknown, and we know of no practical long-term-key threshold signer for that setting; certificates are accordingly [lists of votes](ideas/chain/vote-lists.md), matching [Commonware's proposal](https://github.com/commonwarexyz/monorepo/pull/5183). A fault-free simulation of 25 validators on lossless 1 Gbit/s links, with lists [sent on request](ideas/chain/announced-lists.md) and no beacon, matched the block rate of BLS with its seed while sending 2.4 times as much traffic for 100 kB blocks and 12 times as much for 1 kB blocks. [Freshet](ideas/chain/freshet.md) fits the two rounds of a Nilas-style signer into the two votes of a block. This way, with nonces honestly dealt in advance, finalization almost always yields one standard signature under a certified short-lived key at no extra latency. The price is the dealing, and a key that falls to nine stolen vote keys among 25 validators, where threshold BLS takes 17 shares.

To serve light clients, a public aggregator of finished signatures that treats the hash as a black box must spend about 767 bytes per named signer, under [the conditions of that bound](ideas/walls/aggregation-bounds.md#a-bound-of-767-bytes-per-signer), whereas a succinct proof can evaluate the hash itself; [Geode](https://eprint.iacr.org/2026/2739) and [Zhang and Zhang](https://eprint.iacr.org/2026/2936) take this route. [Moraine](ideas/aggregate/aggregate.md) aggregates 683 signatures into 94 kB and [a two-layer version](ideas/aggregate/moraine-two-layer.md) aggregates 10,923 into 78 kB. Both figures are for the classical security of AES-128 ([forms at or near category 3](ideas/aggregate/aggregate.md#parameters-at-category-3) are larger), and the second uses registered keys, MLWE at another size and a hash premise with no known reduction. An open problem is [signing every finalized block under a long-term group key](ideas/chain/group-key-on-a-chain.md) for tens of kilobytes as committees change.

ML-DSA signatures are not unique, which is why the beacon is built separately. In [Varve](ideas/seeds/varve.md), validators share one secret per view in advance, each of 25 sending 4 kB per view, and open their share with a 32-byte key alongside each vote. [Timelocks](ideas/seeds/timelocks.md) likewise rely on keys announced in advance.

## The main open problem

Suppose every signer but one is corrupt. A counting argument, proved in Lean, shows that under [key-independent simulation](terms.md#key-independent-simulation) everything that reaches the corrupt parties after the challenge totals, at its longest, [about a kilobyte](ideas/walls/signer-bytes.md) or more. Among [its hypotheses](ideas/walls/signer-bytes.md#summary-and-hypotheses) are the pass rate and key width of the standard, a perfectly hidden share, a nonce independent of it and a response formed without reading $`\mathbf{t}`$ or $`\mathbf{w}`$. At 17 of 25 our best MPC design sends 20 kB after the message, 1.9 MB in all.

Weaker goals come closer. Under ML-DSA-87's verifier, [a narrower key](ideas/test-hidden/glaze-narrower-key.md) reaches the estimated level of ML-DSA-65. On that key, [Glaze on samples](ideas/test-hidden/glaze-lasting-samples.md) sends 112 kB at 17 of 25 after key generation and 46 MB of setup and depends on state that is never rolled back. [Variants limited to 2<sup>44</sup> attempts](ideas/test-hidden/glaze-sized.md) for each party permit looser tests. The routes we see are a cheaper way to generate a short nonce that remains wide given the view of 16 corrupt parties, cheaper proofs on local nonces, or a stronger lower bound. More detail is in [the lower bounds](ideas/walls/walls.md), [open problems](ideas/across/open.md) and [recurring obstacles](ideas/across/obstacles.md).

## Of independent interest

Several parts do not depend on the threshold designs.

- [A Lean library for security games](lean/README.md#how-does-a-statement-read). It includes a game that applies to any threshold signature scheme, proofs of lemmas of the quantum random oracle model [in textbook form](lean/Quantum/Textbook/Statement.lean), and [a small machine that counts the steps of a reduction](lean/GUIDE.md#counted-reductions).
- [FIPS 204 over any pair of hashes](ideas/methods/formal-methods.md#fips-204-in-lean), as executable definitions in Lean that agree with the standards of [note 000014](../000014-standards/README.md), together with [a Rust crate](code/common/mldsa/README.md) whose translation [provably computes them](lean/TIES.md#ml-dsa) for the loop bounds the code uses.
- [A small language with a proved validator](machine/README.md) that extends forgery bounds, along with claims about leakage and wiping, to x86-64 and AArch64 binaries, in the processor model of [note 000015](../000015-processor-model/README.md).
- [A classical indifferentiability bound](proofs/sponge.md#1-five-functions-on-one-permutation), formalised in Lean, for five Keccak functions that all use the same random permutation, with SHAKE128 restricted to inputs of one block.
- [Provers and verifiers](code/aggregate/README.md) for aggregates of standard ML-DSA-65 signatures.
- [A calculator](code/calc/margins/README.md) that takes a file listing the lattice instances and plugs lattice estimates into a theorem's bound, and [an audit script](lean/README.md#how-is-it-built-and-checked) that catches slips in Lean trees laid out like this one.

## Contents

- [Tour](tour.md): the main designs at real parameters
- [Map](map.md) and [cost comparison](ideas/across/frontier.md), including [small groups](ideas/across/small-groups.md)
- [Idea pages](ideas/README.md) and [terms](terms.md) that recur throughout the note
- [List of designs](designs.md), with [specifications](specs/), [proofs](proofs/), [Lean](lean/), [Rust](code/), [programs proved on their binaries](machine/), [benchmarks](benchmarks/) and [timing tests](bench/ct/README.md)
- [Security analyses](security/), with [attacks](security/attacks.md) behind the protocol rules
- [Soundness](SOUNDNESS.md): what the proofs claim, assume and trust
- [Credits](credits.md) and [references](references.md)

## Verification

[Lean coverage](ideas/methods/formal-methods.md) differs between designs. The proofs start from one of three places.

- *The Rust code.* The forgery bounds for Nilas, Rime and Gyre with an honest majority are proved from [a translation of the code](lean/TIES.md), largely for static corruption; for further designs, among them majority, helped and unaided Moulin, [helped Gyre](ideas/test-opened/gyre-helped.md) and [Nunatak](ideas/test-opened/nunatak.md), they reach the code in part. These bounds trust the translators, usually treat some component as ideal, and depend on [premises about calls that they do not unfold](lean/LAWS.md), an eighth of which are checked against the code only by inspection. Gyre's bound from the code covers about $`2^{55}`$ signatures. Majority Moulin's main bound leaves out approvals and the sealed layer; [the bounds with the layer](ideas/test-hidden/moulin-majority.md#from-the-model-to-the-code) are narrower, and their reduction is too slow as written.
- *A model.* In the seed-based designs and Frazil for large groups, Lean covers the signer over ideal preprocessing or a model of it, and the bound for the specification is proved on paper. In a few designs it covers individual lemmas only.
- *The machine code.* For [two further forms of Moulin](ideas/test-hidden/moulin-quorum.md), the proof [starts from the binaries](ideas/methods/machine-code.md) and covers fewer signatures than a long-term key needs.

No [listed theorem](lean/THEOREMS.md) uses `sorry`, `native_decide` or an added axiom. About half of them [bound steps or bytes](lean/BOUNDS.md), mostly the 256 bytes that SampleInBall reads. Some premises of the proofs about Rust code, and the origin of [Moraine's samples](lean/BOUNDS.md#premises-that-a-program-tests), rely on tests outside the kernel. [SOUNDNESS.md](SOUNDNESS.md) lists what the proofs claim, assume and trust.

```
./check.sh quick    # one crate (Rime), an independent Python implementation, links and stored records
./check.sh one      # one Lean folder and the smallest machine-code development, from source
./check.sh full     # all crates (less their long tests) and scripts, all Lean with the proofs about Rust, all machine-code proofs
./check.sh mutants  # small changes of code and statements, which tests and proofs have to notice
./check.sh timing   # timing tests on the processor at hand
```

[REQUIREMENTS.md](REQUIREMENTS.md) lists the tools.

## Related notes

- [000002](../000002-fast-p521-p384/README.md): the library for P-521 under the peer links
- [000007](../000007-verified-ml-dsa/README.md) and [000003](../000003-fast-mlkem-mldsa/README.md): one signer, with proofs on binaries and with fast code
- [000006](../000006-faest/README.md) and [000008](../000008-threshold-mpc-in-the-head/README.md): two-round threshold signing after honest-majority preprocessing, for a FAEST variant and for MQOM and SDitH
- [000010](../000010-single-framework/README.md): online steps like conditional release in abstract form, for schemes with linear openings
- [000012](../000012-pq-zcash/README.md): proofs that merge with no oracle in a circuit
- [000013](../000013-pq-vrf/README.md): VRFs from hashes, ciphers and module-LWE
- [000014](../000014-standards/README.md) and [000015](../000015-processor-model/README.md): the standards and the processor model that the proofs draw on
