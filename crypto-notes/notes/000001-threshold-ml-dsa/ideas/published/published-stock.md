# Published threshold signers for the stock ML-DSA verifier

The stock verifier is the unmodified verifier of FIPS 204, and thirteen published threshold schemes produce signatures that it accepts. They are surveyed here, with background in the [tour](../../tour.md). A threshold ML-DSA signer must compute one secret bit in every *attempt* (one nonce used with one challenge): may the response be released? Schemes fall into groups according to how they handle this rejection test:

- every signer runs the test on its share (testing locally);
- the test is carried out inside a joint computation, either MPC or fully homomorphic encryption (FHE) (testing in secret);
- no test is run, and the key's lifetime is capped;
- the test is run in public.

ML-ADSA, a draft published on the web, appears in the discussion of the capped schemes but has no row in the table at the end; nor has Duolithium, which follows Trilithium's approach.

For a few signers, local testing costs little, but no published parameters reach past about six parties. Testing in secret scales. Most of the cost of MPC, hundreds of megabytes, comes before the message. FHE keeps traffic small in THED, whose security is proved against passive adversaries. Without the test, the number of signatures a key can make is capped. None of the thirteen tests in public.

Each design is placed on two rungs of the ladder in the [map](../../map.md): one for the distribution of its signatures, one for the mechanism that computes them. The rungs are:

- rung 1: the standards themselves;
- rung 2: the lattice problems of ML-DSA-65;
- rung 3: MLWE under different distributions or sizes;
- rung 4a: some other problem that has been studied;
- rung 4b: no reduction known.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/prior-stock-costs-dark.svg">
  <img src="../../figures/prior-stock-costs.svg" width="640" alt="Bytes that one party sends for one signature, against the number of signers. Mithril, with all parties signing, climbs from 46 kB at 2 of 2 to megabytes at 6 of 6. Quorus and Beskar send 0.2 to 1 GB at 15 to 31 signers and Triptych at 16 to 64, of which a few megabytes follow the message, or 57 in SHIELD. THED stays near 27 kB.">
</picture>

**Figure 1.** Bytes sent by one party for one signature, plotted over the number of signers, for the schemes discussed below. Every line includes all signing traffic, with two exceptions: TALUS's line counts only its response, and Triptych's does not include the shared bits supplied by a dealer. Blue stems descend to the portion sent after the message. Orange stems climb from $`T`$ of $`T`$ to $`T`$ of $`N`$. Quorus is plotted at the count from its paper, to which Beskar's authors add the test's preprocessing. All numbers are for ML-DSA-65 except where noted.

## Testing locally

[Mithril](https://eprint.iacr.org/2026/013) splits the key into short pieces that sum to it, with a piece attached to every set of $`T-1`$ parties and given to every party outside that set, so any $`T`$ signers collectively hold all the pieces, while any $`T-1`$ are missing the piece of their set. Mithril needs no MPC. This way of sharing is taken from [del Pino et al., 2025](../../references.md#depnp25), a paper since withdrawn and superseded by [Hermine](../../references.md#hermine).

Every signer draws from a Euclidean ball a nonce covering both parts of the key, $`\mathbf{s}_1`$ and $`\mathbf{s}_2`$, and commits to its $`\mathbf{w}^{(i)}`$. It [opens the commitment in full](../test-hidden/open-commitment.md) before the outcome of the attempt is known, and sends its response only when its test passes. A rejected attempt has by then opened its commitment, and a simulator that lacks the key must reproduce that commitment. The paper [Finally!](https://eprint.iacr.org/2025/872) is the source of rejection by each party on pieces of this sort, and it proves this commitment pseudorandom under MLWE.

All $`T`$ tests have to pass in one and the same attempt. In addition, the more pieces a signer holds, the larger its part of the key. Mithril's answer is to run $`K`$ attempts in parallel, each of 7,616 bytes, and we refer to such a batch as a *run*. The parameters aim at a one-half chance of success for a run. Under ML-DSA-65, $`K`$ takes the values 5 at 2 of 3, 62 at 3 of 5 and 1,200 at 5 of 6 (Figure 10 of the ePrint version), and no parameters are given beyond $`N = 6`$.

The growth is not a quirk of Mithril. A proof is key-free if it draws each accepted response from one distribution that depends neither on the signer's key part nor on the public vector $`\mathbf{t}`$, and Mithril's proof is one. Our [lower bound on local nonces](../walls/local-nonces.md) imposes this kind of growth on key-free proofs for local tests on unchecked inputs, and [its form for any distribution](../../proofs/lower-bounds/any-law.md) includes nonces drawn from balls. The counts it gives, though, are computed for Gaussian key parts and an error of $`2^{-64}`$, and they say nothing of Mithril's bounded parts and $`2^{50}`$ queries.

Mithril's aborts do not point to a cheater. The bound that Mithril places on the norm of $`c\mathbf{s}`$ is checked by experiment. The authors contend that an error in the bound would do no more than reduce the number of signatures allowed (section 3.4 of the ePrint version, 3.5 of the USENIX version).

[Pebble](https://silencelaboratories.com/papers/pebble-normal-threshold-ml-dsa.pdf) runs Mithril's protocol but draws nonces from a discrete Gaussian, for at most three parties. Its authors say this does away with several heuristic steps in Mithril's analysis, at a cost of up to 35% more traffic for a 99% chance of signing. Our mean cost is derived from Pebble's pass rates, measured on parameters that still use Mithril's experimental bound on the norm of $`c\mathbf{s}`$. For ML-DSA-65 at 2 of 3 the mean is 124 kB for each signature, and Mithril's is 76 kB. Pebble sizes its parameters for about $`2^{62}`$ signing queries, and Mithril for $`2^{50}`$.<sup>[computed](../../benchmarks/published.md#pebble)</sup>

One more step can be added to Pebble's proof. A stock public key carries only the high part $`\mathbf{t}_1`$ of $`\mathbf{t}`$, and the low bits $`\mathbf{t}_0`$ are dropped. Every party in Pebble holds $`\mathbf{t}_0`$, and in the last hybrid of Pebble's Lemma 23 the challenger supplies all of $`\mathbf{t}`$. As we read it, that makes the proof end in a forgery under the stock verifier, with $`\mathbf{t}`$ given. Ending there is sound. Other proofs in which $`\mathbf{t}`$ is given out:

- the proof of Dilithium ([round 3 specification](https://pq-crystals.org/dilithium/data/dilithium-specification-round3-20210208.pdf), Appendix B);
- [our proof for Gyre](../test-opened/gyre-reduction.md);
- Lemma 17 in Pebble's paper, which reduces to MLWE and SelfTargetMSIS a key-only forgery in which all of $`\mathbf{t}`$ is given.

Mithril's proof, which Pebble follows, already contains the remaining step (Theorem G.1 of the ePrint version). There the challenger supplies only $`\mathbf{t}_1`$, and the low bits are freshly sampled. We read the same step as taking Pebble to the game with only $`\mathbf{t}_1`$, and its bound has the same two MLWE terms.

[ML-DSaaS](../../references.md#ml-dsaas) offers Mithril as a service, publishing commitments in advance and spending [one online round](../test-split/one-round.md) on each attempt. Someone who knows a commitment early could search for a message with a challenge that suits them. As a countermeasure, the client asking for a signature puts a fresh salt into the hash. The search is stopped if the client, or a relay, is honest.

[Rime](../test-split/rime.md), our design, is built like Mithril and supports a few signers on rung 2.

## Testing in secret with an honest majority

Inside MPC, SHAKE is the costliest part of ML-DSA. To keep it out of the computation, every MPC signer on this page apart from SHIELD, which the next section covers, opens $`\mathbf{w}_1`$ in each attempt and does the hashing in the clear. Even for a rejected attempt, $`\mathbf{w}_1`$ becomes visible, and that never happens in the standard.

[Quorus](https://eprint.iacr.org/2025/1163) answers this by adding a small noise term, $`\mathbf{w} = \mathbf{A}\mathbf{y} + \mathbf{e}_w`$, so that $`\mathbf{w}`$ is pseudorandom under MLWE and the opened $`\mathbf{w}_1`$ gives nothing away. When the message arrives, the parties compute on secret-shared bits. Each of the 2,816 coefficients that ML-DSA-65's two tests bound is compared with its bound, and the outcomes are combined into a bit that stays hidden. If the attempt passes, $`\mathbf{z}`$ is opened.

[Quorus 2.0](https://eprint.iacr.org/2026/3044) states that no noise is needed: transcripts of rejected attempts can be simulated statistically, so its signatures have [the exact distribution of the standard](../test-hidden/exact-tests.md). By its authors' account, it needs no assumption that ML-DSA does not already make, and in large groups its preprocessing is lighter than Quorus's by more than a factor of ten. We place its distribution on rung 2 on the strength of these reports.

One can go further. A signer that runs all of the standard's tests in secret, the count of hints (the check that the hint has few ones) included, can be [reduced all the way to the standard's signer](../test-hidden/exact-tests.md), which is on rung 1. Proofs of that reduction exist for one ideal attempt and, starting from real messages, for our [Yedoma](../test-hidden/yedoma.md). Our placement leaves open whether the Quorus 2.0 paper takes this step.

[Beskar](https://eprint.iacr.org/2026/3023) cuts down the number of rounds. When $`\mathbf{y}`$ has been fixed, the test on a coefficient turns on one small unknown: the matching coefficient of $`c\mathbf{s}`$, which can be any of the 393 values from $`-196`$ to 196. The parties exploit this by building a table for each coefficient offline. In a masked order, each table lists a shared verdict for every value, and the lookup happens online. A pass is signalled by a verdict of 0.

After the lookup comes a conditional release of the response. The parties send their shares of $`\mathbf{z}`$ under encryption and open the encryption key with a random combination of all verdicts added to it. That combination vanishes only if every test passed. Designs of ours use the same [conditional release](../across/conditional-release.md). Three rounds make up an attempt.

In both Quorus and Beskar, the bulk of the cost falls before the message. When 15 or 16 parties take part, one attempt means 34 to 69 MB of preprocessing for a party, and at most 1.5 MB online.

The two papers draw the line around Quorus's preprocessing in different places. The Quorus paper gives 34.4 MB, for the nonce and the rounding of $`\mathbf{w}`$. With the preprocessing of the test included, Beskar's authors get 58.8 MB (Beskar, Table 8).

Using Beskar's count and about five attempts to a signature, a party sends 301 MB for a Quorus signature and 352 MB for a Beskar one.<sup>[computed](../../benchmarks/published.md#quorus)</sup> The preprocessing costs in both papers are estimates. Quorus leaves the preprocessing unimplemented, and we read the Beskar paper as doing the same.

Our [majority Moulin](../test-hidden/moulin-majority.md) is built for the same honest-majority model. Instead of the 2,816 coefficient tests it evaluates [a single-scalar test](../test-hidden/one-scalar-test.md), and it adopts [a cheaper nonce](../test-hidden/nonce-from-signs.md). [Frazil](../test-hidden/frazil.md) performs the single-scalar test on pseudorandom seeds. With a threshold of 17 among 25 parties, 8 of them corrupt, and all 25 taking part in the preprocessing, a party sends 22 kB per signature beyond a setup of 21 MB.<sup>[measured, scaled](../../proofs/frazil.md#6-rows-and-costs)</sup> In the measured run the streams come from AES. For static corruption and classical queries, [a theorem](../../proofs/frazil-streams.md#1-the-theorems) covers Frazil on these streams. Its hypotheses are that callers cap the batches they join and that a premise about short fixed tests of the cipher holds. The theorem's quantum bounds are stated for KMAC, or for whitened AES treated as an ideal cipher. Using KMAC raises the work by an [estimated](../../code/calc/variants/frazil_signer_sets.py) factor of eight to fourteen, varying with the set that signs.

## Testing in secret when all parties sign

If all parties but one may be corrupt, values are secret-shared additively, with a MAC under a secret key attached to each share. A false opening is then caught.

The baseline is [SHIELD](../../references.md#shield). It evaluates the complete FIPS 204 signing algorithm, SHAKE included, as a circuit under SPDZ and authenticated garbling. Because nothing except the test verdicts is opened before acceptance, SHIELD's signer is the standard FIPS 204 signer, on rung 1. An accepted attempt needs 23 rounds and roughly 11 MB in the online phase (Table 7), preceded by minutes of garbling by the servers (Table 10). In its measurements a dealer supplies the correlated randomness.

[Trilithium](https://eprint.iacr.org/2025/675) is a protocol for two signers plus a helper that distributes correlated randomness. [Duolithium](../../benchmarks/published.md#duolithium) follows the same approach, with 413 kB per signer. Trilithium keeps the signer unmodified and relies on a rounding assumption to cover rejected attempts. We place that assumption on rung 4a. According to Trilithium's authors, the known reductions to MLWE do not really reach this assumption at ML-DSA's parameters, and they justify it by the entropy remaining in the nonce.

[Triptych](https://eprint.iacr.org/2026/3084) generates the nonce with Boolean MPC. The only circuits it garbles in advance are the short comparisons still needed once $`\mathbf{y}`$ is fixed. The evaluator of a garbled circuit learns a single random label per output wire, namely the one encoding the actual value. Triptych uses the acceptance label as the key that decrypts the shares of $`\mathbf{z}`$. Each attempt needs four rounds. Triptych is benchmarked with up to 64 parties, and Table 1 below lists the bytes sent.

As we read them, SHIELD, Trilithium and Triptych bind the shares and their MACs to a single fixed set of parties, which means all $`N`$ must sign. The case of $`T`$ of $`N`$ is handled by [Unaided Moulin](../test-hidden/moulin-unaided.md).

## Testing in secret under fully homomorphic encryption

The [universal thresholdizer](../walls/generic.md) is a generic construction that shows feasibility by running the entire signer under FHE in a single round. For any signature scheme, [Agrawal, Stehlé and Yadav, 2022](https://eprint.iacr.org/2022/634) prove variants of it secure against adaptive corruption in two settings (Theorems 5.1 and 6.1, for $`N`$ of $`N`$; section 7.5 states the extension to $`T`$ of $`N`$):

- all corruptions made at a single chosen time, in the random oracle model;
- corruptions at any time, with randomness dealt for every signature.

[THED](https://eprint.iacr.org/2026/638) is a practical version of this approach for ML-DSA. It derives eight nonces from a PRF whose key is only ever held encrypted, so the nonces are computed under FHE. The challenge is the only value hashed in the clear. The two tests, and the selection of the first attempt that passes, are carried out under encryption. Apart from two decryptions, all of the work is public computation that a server can perform.

At ML-DSA-44 this computation runs in 1.24 s on one GPU, and 198 ms of that has to come after the challenge. A run succeeds with probability 0.87 (section 5 of the conference version; the ePrint abstract gives 1.343 s). Our [Graupel](../test-hidden/graupel.md) starts from THED's encrypted nonce. It shares the encrypted seed and performs most of the test outside the ciphertexts.

THED's security proof covers passive corruption. As with any threshold FHE scheme, active adversaries pose two threats, and chapter 5 of [Passelègue's habilitation](https://perso.ens-lyon.fr/alain.passelegue/publications/hdr.pdf) describes both:

- a corrupt party may submit an incorrect partial decryption;
- a server evaluating on behalf of all parties may distribute any ciphertext it chooses.

Of the two, the server is easier to deal with. Signers may perform the evaluation themselves, as THED's base protocol does, or the server may supply a proof that it evaluated correctly. The literature offers three countermeasures to incorrect partial decryptions, and we have no cost for any of them inside an ML-DSA signer:

- proofs of correct partial decryption, mentioned by THED's authors and estimated at between 1.2 and 2.2 MiB each ([Hwang and Seo, 2026](https://eprint.iacr.org/2026/3042), Table 4);
- [robust decryption](../../references.md#zama-nexus), which needs fewer than a third of the parties corrupt in small groups, or, in large groups and for TFHE only, fewer than a quarter;
- decryption inside an MPC protocol that removes the noise by rounding.

A further pitfall is also known. When threshold FHE uses a named set of decryptors, shares that include their Lagrange coefficient but no mask [leak when two sets decrypt one ciphertext](published-own-verifier.md). [Colin de Verdière, Passelègue and Stehlé, 2026](https://eprint.iacr.org/2026/031) demonstrate the leak on two earlier schemes and propose a masked variant as the fix. [Passelègue's habilitation](https://perso.ens-lyon.fr/alain.passelegue/publications/hdr.pdf) points to that masked variant in its account of THED (section 4.2).

## Testing in secret on summed nonces

[Kao, 2026](https://arxiv.org/abs/2601.20917v6) drops neither test and runs both in an enclave or in MPC. It has one limitation in common with the capped signers covered further down. Over its range, a sum of short uniform pieces is not uniform, so accepted responses leak a little despite the test. Theorem 3 of TALUS proves this in general for sums built this way.

Kao's stated bound begins at 96 bits for one hash query, and the paper calls that initial value an artifact of its proof. Each signing query takes 0.0066 bits off the bound when there are up to 17 signers (Theorem 2). As we read the proof, the loss is worked out for the sum of all pieces, and nowhere does that calculation condition on the corrupt signers' pieces. For the entropy of a nonce share, the proof of Theorem 2 invokes Kao's Theorem 3, which does condition on them. According to the proof, the tail term of the bound is below $`10^{-30}`$ for up to 17 signers and depends on how many signers there are. That figure appears in Table 12 for 17 signers. For four signers the table has a value below $`10^{-10}`$.

As specified in version 6, two of the three profiles make the [noise-free commitment](../test-hidden/open-commitment.md#why-the-standard-signer-keeps-the-low-bits-secret) $`\mathbf{w} = \mathbf{A}\mathbf{y}`$ visible to parties that may be corrupt.

- In P2, each signer broadcasts its part of $`\mathbf{w}`$ behind pairwise masks (section 3.6 and Appendix M.1). The masks cancel out, so the broadcasts add up to $`\mathbf{w}`$. Anyone reading them, the paper's adversary included (section 4.1), can form that sum and solve for $`\mathbf{y}`$. One finished signature is then all they need to compute $`\mathbf{s}_1 = c^{-1}(\mathbf{z} - \mathbf{y})`$, which [suffices to sign](../../proofs/lower-bounds/leak.md#any-nonces).<sup>[measured on a model](../../code/calc/published/p2_check.py)</sup> The paper writes down this solution for one signer's part (Remarks 11 and 15). Its proof treats each broadcast as uniform (Lemma 2) but does not treat their sum.
- In P3+, the first computing party is sent $`\mathbf{w}`$ as well as the public $`\mathbf{z}`$ (Definition 13), and by the same steps it obtains the key. The paper's model trusts the combiner for privacy (section 4.1). Yet Appendix P.5 makes this same party the combiner, and Theorems 6 and 8 allow it to be corrupt.
- In P1, no party outside the enclave sees $`\mathbf{w}`$.

[Niot, 2026](https://eprint.iacr.org/2026/1386) made the same point about early versions of TALUS. In its fifth version, TALUS acknowledges the danger (Proposition 2) and limits the opening to the high bits, which carry no mask.

## Skipping the test with a capped key lifetime

[TALUS](https://arxiv.org/abs/2603.22109v5) has the online structure most similar to FROST's. No secret test follows the message. TALUS instead accepts a small leak from each signature and retires the key before the leaks mount up.

A committee with at least $`2T-1`$ members adds uniform nonce pieces together and evaluates $`\mathbf{w}_1`$ by MPC. It uses a nonce only when its low bits are clear of every rounding boundary, so that signatures come out correct. When the message arrives, the signers open $`\mathbf{w}_1`$ and send their shares of $`\mathbf{z}`$. Our [helped Moulin](../test-hidden/moulin-helped.md) works in this same model, where a committee prepares the nonces, but it does not give up the secret test.

### The second rejection test

Omitting a test opens one leak. The second test in the standard, on the low bits of $`\mathbf{w} - c\mathbf{s}_2`$, does more than ensure that signatures are correct. The key splits as $`\mathbf{t} = \mathbf{t}_1 2^d + \mathbf{t}_0`$ into a public high part and a dropped low part, and the rounding step is $`2\gamma_2`$. Anyone holding a signature can compute the left side of

```math
\mathbf{A}\mathbf{z} - c\mathbf{t}_1 2^d - 2\gamma_2\mathbf{w}_1 = \mathsf{LowBits}(\mathbf{w}) + c(\mathbf{t}_0 - \mathbf{s}_2) .
```

An attempt passes the test only when $`\mathsf{LowBits}(\mathbf{w}) - c\mathbf{s}_2`$ is in a range that all keys reach equally often. When the test is applied, the left side equals $`c\mathbf{t}_0`$ plus a low part whose distribution is unaffected by the key.

With the test gone, a noisy equation in $`\mathbf{t}_0 - \mathbf{s}_2 = \mathbf{A}\mathbf{s}_1 - \mathbf{t}_1 2^d`$ can be read from each signature, and enough of these equations determine the key whether or not $`\mathbf{t}_0`$ is hidden. [Niot, 2026](https://eprint.iacr.org/2026/1386) exhibited this leak in early versions of TALUS, with a heuristic estimate of about $`1.9 \times 10^9`$ signatures at ML-DSA-65 (Niot's Table 1).

### Other attacks and the cap on attempts

TALUS has two forms. In one the committee runs MPC, and in the other trusted hardware, an enclave, does the committee's job. Two further published attacks influenced the design:

- Niot also recovered shares from their images under $`\mathbf{A}`$, to which no noise had been added.
- The attack of [Jo, 2026](https://eprint.iacr.org/2026/1668) has two signer sets that overlap only in corrupt members [open one nonce](../across/state.md) under two challenges.

Both attacks hit the MPC form as it then stood, and neither hit the enclave form. The authors of TALUS acknowledge both.

TALUS's fifth version answers by binding each nonce to one signer set and by retiring a key after about $`2^{14}`$ signatures anywhere in the deployment, rejected sessions included (sections 7.3, 8.3 and 8.4). The cap thus counts attempts, in our terms, and we give it in attempts throughout. The cap is modelled, and it is set by the cost of the best attack that the authors found.

The fifth version draws careful lines between proved, modelled and conjectured statements. At ML-DSA-65, with three members on the committee, the proof certifies:

- against an onlooker, 118 bits;
- against the coordinator, about 21 bits;
- against a corrupt member of the committee, who subtracts its own nonce piece, about 5 bits.

The conjectured levels are higher. The authors are unaware of any attack on the coordinator's view. For a corrupt minority they conjecture 64 bits, or about 43 bits in a committee of five, and know of no forgery below that level (TALUS, Appendix D).

The enclave form signs in one round, and against $`T-1`$ signers the proof certifies nothing about it. By the authors' account, from about seven to nine signers onwards such signers recover the key before the cap of $`2^{14}`$ attempts is used up. The authors offer this form for contrast only (section 6, Appendix D). With a Gaussian nonce, our [Whiteout](../test-skipped/flooding.md), which is built like threshold Raccoon, faces the same kind of cap.

### ML-ADSA

As given in its section 5.1, the web draft [ML-ADSA](../../references.md#ml-adsa) (version 1.0, on ML-DSA-87) also runs no secret test. Every signer signs under a sum of one-time keys certified by the signers' long-term keys. Each signer publishes $`\mathbf{t}_i`$ and $`\mathbf{w}_i = \mathbf{A}\mathbf{y}_i`$, followed by $`\mathbf{z}_i`$.

Since the commitments contain no noise, an observer can take the step that Niot applied to TALUS and solve for $`\mathbf{y}_i`$. From this the observer learns both secret parts of each one-time key and can sign under their sum.<sup>[measured on a model](../../code/calc/published/adsa_check.py)</sup> A local test on $`\mathbf{z}_i`$, like the one in the draft's Construction A, leaves this step untouched, because all the step needs is a published pair $`(\mathbf{w}_i, \mathbf{z}_i)`$. A key is bound to a label chosen beforehand, for example a consensus slot, rather than to a message (section 4). As we read the draft, it follows that a conflicting message signed in this manner is valid.

If the PRF is secure, the seed, the long-term key and any unused keys remain hidden. The draft asserts unforgeability (Theorem 1) and notes that external cryptanalysis is pending (section 1.5). [Nilas](../test-skipped/nilas.md) is structured the same way, except that the commitments it opens contain [a second nonce](../test-hidden/open-commitment.md#the-second-nonce).

## Comparison

In the table, a *dealer* generates the key a single time, a *helper* deals randomness per attempt, and an *enclave* denotes trusted hardware. "On paper" indicates that the measured code relies on a dealer that the protocol does not need.

Unless a cell says otherwise, rounds and bytes are averages per signature, with failed attempts run one after another and with preprocessing included. Hence some round counts are fractional. A THED run uses two rounds and succeeds with probability 0.87. Mithril's parameters aim at success in half of the runs, so we count two runs, as its authors do. Running attempts in parallel cuts rounds and adds bytes. A signature needs roughly 5 attempts at ML-DSA-65 and roughly 3 in Kao's scheme.

The last column gives each scheme's two rungs, for the signature distribution and for the mechanism respectively.

| Test | Scheme | Signers; corrupt | Also trusted | Rounds after the message | Bytes a party sends | Rungs |
|-|-|-|-|-|-|-|
| local | [Mithril](../../benchmarks/published.md#mithril) | $`T`$ of $`N \le 6`$; $`T-1`$ | nobody | 4, in two runs | 76 kB at 2 of 3, 944 kB at 3 of 5 | 3, 1 |
| local | [Pebble](../../benchmarks/published.md#pebble) | $`T`$ of $`N \le 3`$; $`T-1`$ | a dealer in the proof | 6.49 | 124 kB at 2 of 3 | 3, 1 |
| local | [ML-DSaaS](../../benchmarks/published.md#ml-dsaas) | as Mithril | a client or a relay | 2 | as Mithril | 3, 1 |
| secret | [Quorus](../../benchmarks/published.md#quorus) | $`2f+1`$ of any $`N`$; $`f`$ | nobody | 149 (29 per attempt); with 8 attempts in parallel, 35 at 4.2 MB online, or 19 at 14.5 MB among 15 | 177 MB at 15 (our sum from its tables over 5.09 attempts; 301 MB with Beskar's count of its preprocessing), of which 2.2 MB online | 3, 1 |
| secret | [Quorus 2.0](../../benchmarks/published.md#quorus-2) | under half corrupt | not known to us | 20.4 (4 per attempt) | known to us only as ratios to Quorus | 2, 1 |
| secret | [Beskar](../../benchmarks/published.md#beskar) | under half corrupt | nobody, on paper | 15.3 (3 per attempt) | 352 MB at 15 | 3, 1 |
| secret | [SHIELD](../../benchmarks/published.md#shield) | $`N`$ of $`N`$; $`N-1`$ | a dealer; a helper in its build | 117 (23 per attempt) | 57.2 MB online at 5 | 1, 2 |
| secret | [Trilithium](../../benchmarks/published.md#trilithium) | 2 of 2; 1 | a helper | 71.4 (14 per attempt) | 653 kB, and 380 MB from the helper | 4a, 1 |
| secret | [Triptych](../../benchmarks/published.md#triptych) | $`N`$ of $`N`$; $`N-1`$ | nobody, on paper | 20.4 (4 per attempt) | 249 MB at 16, dealt bits aside, of which 2.52 MB online | 3, 4a |
| secret | [thresholdizer](../../benchmarks/published.md#bgg18) | $`T`$ of $`N`$; $`T-1`$ | a dealer | 1 | generic, no published figure | 1, 3 |
| secret | [THED](../../benchmarks/published.md#thed) | $`T`$ of $`N`$; $`T-1`$, passive | a dealer, removable | 2.3 (2 per run) | 27.1 kB, at ML-DSA-44 | 3, 4b |
| secret | [Kao](../../benchmarks/published.md#kao) | $`T`$ of $`N`$; $`T-1`$ | a dealer and an enclave | 9.6 (3 per attempt) | 63.8 kB at 3 of 5 | 2, 1 |
| skipped | [TALUS](../../benchmarks/published.md#talus) | $`T`$ of $`N \ge 2T-1`$; $`T-1`$ | nobody | 2 | 3,680 B for the response alone | 4b, 1 |

**Table 1.** Figures are for ML-DSA-65 unless stated otherwise. Counts of corrupt parties are for static corruption wherever we know the model. Each name links to its figures, cited or computed, with their sources. SHIELD and Triptych take their MPC backend as ideal. Built on oblivious transfer from MLWE, that backend is on rung 2. Triptych's bytes use silent oblivious transfer, which rests on LPN. Papers count messages in different ways.

Our rungs depart from the authors' account in three cases:

- Mithril reduces to the stock signer, to its MLWE and to two further MLWE instances, which its authors call almost statistically verified. The authors of Quorus count no new assumption, since their instances are also MLWE. We put both schemes on rung 3, as the instances are not those of ML-DSA.
- THED's authors argue that, given their PRF, security against passive parties is identical to Dilithium's. That PRF sits on rung 4b in our ranking; as we read the scheme, the FHE bootstrapping keys belong on the same rung. We rate the distribution on rung 3, matching Quorus.
- TALUS's authors reduce forgery by an onlooker to the problems of rung 2. Its cap on attempts depends on a modelled attack, to which we assign rung 4b.

## Settings that the published schemes do not cover

The tour is set at 17 of 25 with 8 corrupt parties. In that setting three published schemes work: the honest-majority MPC signers Quorus, Quorus 2.0 and Beskar. The other schemes do not get that far:

- Mithril's parameter sets end at six parties (and it prices 3 of 7 and 3 of 8 on ML-DSA-44).
- SHIELD and Triptych cannot sign with fewer than all 25 parties.
- THED's proof assumes a passive adversary.
- In MPC, TALUS gets a threshold of 17 only with 33 parties, and a threshold of 9 only with 17.
- Kao's P1 puts its trust in a dealer and an enclave.

In our reading, three settings on the map are reached by none of the thirteen schemes:

- $`T`$ of $`N`$ at tens of parties, $`T-1`$ of them cheating actively, and no trusted party;
- identifying cheaters after an attempt fails;
- a test carried out in public view.

Designs of this note address all three.

**Many signers and no trusted party.** For $`T`$ of $`N`$ with $`T-1`$ parties actively corrupt, the designs on offer are [unaided Moulin](../test-hidden/moulin-unaided.md), [Graupel](../test-hidden/graupel.md), and [Glaze](../test-hidden/glaze.md) with [its key generation](../../proofs/glaze-keygen.md).

Glaze's native parameter sets top out around 14 of 20, while two forms reach 17 of 25. For the ML-DSA-65 verifier, [Glaze on samples](../test-hidden/glaze-lasting-samples.md#six-optimisations-of-the-preprocessing-session) transmits 2.2 MB over 21 rounds for a first signature (run on a dealt key). For [the ML-DSA-87 verifier](../test-hidden/glaze-87.md), Glaze uses a narrower key that is structured as an ML-DSA-87 key and whose security is estimated to match ML-DSA-65.

Two more designs, both [short-lived variants](../test-hidden/glaze-sized.md), get to 17 of 25. Each is proved for $`2^{44}`$ attempts per party rather than for the standard's lifetime:

- [Glaze on a menu](../test-hidden/glaze-menu.md), which uses ML-DSA-65's verifier;
- [Rime with earned responses](../test-split/rime-earned.md), which uses ML-DSA-87's verifier and the narrower key. It is secure in a weaker sense: an announced attempt counts as signed.

**Identifying cheaters.** The target here is identifiable abort after the message, with a theorem behind it, no enclave and no generic proofs. For one profile Kao's paper claims identifiable abort, without formalizing it.

[Majority Moulin](../test-hidden/moulin-majority-identify.md) identifies cheaters, with a limit: its coordinator may learn only a pair of parties that includes a cheater, or a list of inconsistent shares.

[Robust Frazil](../test-hidden/frazil-robust.md) identifies cheaters too, in a group of $`3f + 1`$ parties on links whose delay is bounded. It is limited in two ways:

- a cheater who adds false noise is caught with some probability, but not for certain;
- in the version [for large groups](../across/large-robust.md), colluding cheaters can go unidentified.

[Tracked Moulin](../test-hidden/moulin-tracked.md) is an open problem for which a sketch exists. Under the sketch, an honest coordinator would, after a few spoiled attempts on average, either identify a cheater or find that a party is silent.

Cheaters can also be identified on local nonces, with proofs that are sent only after a session has failed and a public log with a clock as the witness of silence. Two sketched designs work this way:

- [Forced draws](../test-split/rime-forced.md) for Rime, in a form sized to $`2^{44}`$ attempts by each party;
- [their form on Glaze's samples](../test-hidden/glaze-lasting-forced.md), which has a dealer.

Each of them uses ML-DSA-87's verifier with a narrower key and is sketched for exact draws.

Assuming an honest coordinator and joins and approvals that all arrive in time, unidentified cheaters should cause only a bounded share of failures. On Glaze's samples this needs at most $`N - T`$ cheaters, eight at 17 of 25.

**A test in public view.** [Gyre](../test-opened/gyre.md) carries out the rejection test publicly.

## Threshold HAWK

HAWK is a lattice signature scheme separate from ML-DSA. Its signer samples once and restarts only with negligible probability, so it has no use for a secret bit per attempt. [Straznickas and Weis, 2026](https://eprint.iacr.org/2026/1593) reduce its key recovery to SVP in dimension $`n/2 + 1`$, for ring degree $`n`$. [Kettle](https://csrc.nist.gov/csrc/media/Projects/threshold-cryptography/documents/TCall-1/Kettle-PW03.pdf), a threshold HAWK, shows how far preprocessing goes in that setting. It works in the honest-majority setting with a dealt key. At 1,023 parties and for the unmodified HAWK verifier, preprocessing sends 36.6 MB, and the online phase that follows takes two rounds and 1.9 kB (section 4 of the Kettle paper).

Related pages: [published figures](../../benchmarks/published.md), [references](../../references.md), [schemes with a modified verifier](published-own-verifier.md), and the [frontier](../across/frontier.md), where the published schemes and our designs are compared.
