# Rime: threshold ML-DSA with local rejection

Rime is a threshold signing protocol for at most five parties. Its output is a single signature under a single long-term ML-DSA key, and the unmodified FIPS 204 verifier accepts that signature. Neither MPC nor homomorphic encryption is involved. Its unforgeability relies on ML-DSA's lattice problems. Commitments are constructed following [the open commitment](../test-hidden/open-commitment.md).

An ML-DSA signer has to throw away any response that would leak information about the key. It checks each candidate and restarts whenever the check fails. For a group, that check would need the joint nonce, which must stay hidden from every party. Rime divides the check among the signers. Every signer checks the part of the response it contributed, and the sum of the accepted parts is independent of the key. For this to work, every signer's key share has to be short, and all $`T`$ signers have to accept one and the same *attempt*, that is, a single nonce used with a single challenge. Meeting either condition gets exponentially harder with group size, which is why Rime stops at five signers. Among published designs, [Mithril](https://eprint.iacr.org/2026/013) is the closest to Rime. [The last section](#related-work) gives credit to earlier work and compares Mithril with Rime.

| | Rime |
|-|-|
| Setting | $`T`$ of $`N \le 5`$; $`T-1`$ corruptions, static or adaptive, and the coordinator |
| Verifier and key | unmodified ML-DSA-65 (or ML-DSA-87), one long-term key |
| Core assumptions | MLWE and SelfTargetMSIS at ML-DSA's parameters (ML-DSA's lattice problems), and MSIS for the strong notion; random oracles |
| Machinery | ML-KEM-1024 and ML-DSA-87 in key generation, KMAC as the PRF (the standards) |
| Rounds and bytes | 1 round before the message, 2 after; a signer sends 58 kB at 2 of 3 and 267 kB at 3 of 5.<sup>[measured](../../benchmarks/designs/rime.md#t3-n5-f2-set65)</sup> With [accept bits first](#cost), 21 and 70 kB in 3.4 rounds, under a weaker notion in which an attempt on an approved message counts as signed once all honest accept bits are set;<sup>[measured](../../benchmarks/designs/rime-flags.md#t3-n5-f2-set65)</sup> with fewer attempts in a two-round session, 18 and 79 kB in about as many rounds<sup>[computed](../../code/calc/rime/cells.py)</sup> |
| After a lie | abort; in [a variant](rime-cheaters.md) that masks less, an honest coordinator convicts or suspects cheaters |
| State | a secret 32-byte seed, public recovery data, sessions in memory, no counter in any step; the host (the machine or program, with its store and all processes on that store, that runs a party) counts runs of key generation and sessions and keeps the signer's records of used [approvals](../../terms.md#approval), the requests that its application accepted, on disk, in a store that must never roll back |

Unforgeability is proved twice, once in writing and once [in Lean](../../lean/Rime/Statement.lean). Both proofs include key generation and allow corruption that is static or adaptive. The Rust crate comes with benchmarks, and [a refinement proof](../../lean/ties/Refine/Rime/Statement.lean) connects it to the Lean model (more under [Security](#security)). In the Lean model, the ML-DSA-87 signer for the parties' [identity keys](../../terms.md#identity-key), the long-term keys that certify their other keys, can abort (the crate aborts after 1,000 passes), at which point that run is over. The bounds that end at this signer's own game have a term for how likely that is, and no theorem bounds that term ([the cap](../../lean/BOUNDS.md#s14)).

## Replicated key shares

Testing rejection locally needs short shares. A Shamir share is uniform modulo $`q`$, and it stays uniform after multiplication by its Lagrange coefficient. *Replicated sharing* reaches the same threshold with no coefficients at all.

For 2 of 3, the key is split as a sum of three short *pieces*, with party $`i`$ holding both pieces apart from the $`i`$-th. Two parties between them have all three pieces, while any single party is missing one. More generally, there is one piece $`\mathbf{s}_U`$ for each set $`U`$ of $`T-1`$ parties, and every party not in $`U`$ holds it. Consequently, any $`T-1`$ parties are missing precisely one piece, namely the piece indexed by their set.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/rime-pieces-dark.svg">
  <img src="../../figures/rime-pieces.svg" width="640" alt="Replicated pieces. At 2 of 3 each piece lies on an edge of a triangle and is held by the two parties at its ends, so a corrupt party misses the opposite piece. At 3 of 5 a table shows which party holds which of ten pieces, and two corrupt parties miss exactly one column.">
</picture>

*Figure 1. Every set of $`T-1`$ parties is missing exactly one piece.*

Each piece is distributed identically to a FIPS 204 secret key, which is also the case in Mithril. Attached to each piece is a public *image* $`\mathbf{t}_U = \mathbf{A}\mathbf{s}_{U,1} + \mathbf{s}_{U,2}`$. The public-key vector $`\mathbf{t} = \sum_U \mathbf{t}_U`$ is the sum of these images.

The proof centres on the *hidden piece*, meaning the piece that the corrupt parties do not have. The reduction provides the adversary with every other piece. It answers signing queries with no access to the hidden piece beyond its image. Next, it swaps that image for a uniformly random vector. Because that image is an ML-DSA public vector, this step amounts to ML-DSA's MLWE instance. With $`\mathbf{t}`$ now uniform, any forgery yields a solution to ML-DSA's SelfTargetMSIS instance.

## Local rejection sampling

For a signer set $`S`$, the pieces are split among the signers into shares $`\mathbf{s}^{(i)}`$ that add up to the key. Consequently, every share consists of pieces that its signer holds.

Signer $`i`$ samples a nonce $`\bar{\mathbf{y}}^{(i)}`$ from a Gaussian with density $`\varphi`$. The nonce consists of two parts, $`\mathbf{y}`$ and $`\mathbf{y}'`$; the bar marks their concatenation into a single vector. The commitment, covered below, uses the second part. Under a challenge $`c`$, the nonce is shifted by $`c\mathbf{s}^{(i)}`$. With $`M \gt 1`$ a public constant, the signer retains the result with probability

```math
\Pr[\text{accept}] = \min\left(1, \frac{\varphi(\bar{\mathbf{y}}^{(i)} + c\mathbf{s}^{(i)})}{M \varphi(\bar{\mathbf{y}}^{(i)})}\right).
```

The density the nonce was sampled from is cancelled by the denominator. As a result, up to a tiny error, an accepted value is distributed as a centred Gaussian regardless of the share, and the test succeeds with probability close to $`1/M`$. The constant $`M`$ governs the cost of the test, because a signer retains roughly one of every $`M`$ attempts.

The probability that all $`T`$ signers accept a given attempt is $`M^{-T}`$. For this reason a session runs $`K`$ attempts in parallel, in order that one of them may be accepted by every signer. In the 3-of-5 case $`M = 2.27`$, which means one attempt out of twelve clears all three tests. Roughly five-sixths of those attempts also fall within the verifier's bounds. Taking $`K = 75`$ attempts leaves one session in 256 without a signature.<sup>[computed](../../code/calc/rime/bytes.py)</sup>

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/rime-grid-dark.svg">
  <img src="../../figures/rime-grid.svg" width="640" alt="One signer's test keeps the part of its shifted nonce density that lies under a centred density divided by M. Below, three signers each accept or reject fourteen attempts, and the one attempt that all three accept gives the signature.">
</picture>

*Figure 2. The test of a single signer, and a session made up of many attempts. The shift is exaggerated roughly fivefold.*

$`M`$ is fixed by $`\nu`$, the length of the shift $`c\mathbf{s}^{(i)}`$ expressed in units of the nonce's standard deviation. In the test, the logarithm of the ratio between the two densities is normally distributed with standard deviation $`\nu`$, and $`\ln M`$ has to reach roughly 7.5 standard deviations into its tail. At 3 of 5, $`\nu`$ is usually 0.080 and never exceeds 0.108, giving $`\ln M = 7.5 \times 0.108`$.<sup>[computed](../../code/calc/rime/release_cost.py)</sup>

Larger $`T`$ means larger $`\nu`$. Because the $`T`$ nonces have to divide the verifier's width bound between them, each one must be narrower, and a given shift covers more standard deviations. A second factor that increases $`\nu`$ is the number of pieces in a share.

Three further mechanisms are required: to let rejected attempts be revealed, to steer the commitment and to mask the responses.

### Revealing rejected attempts

Because signers sum their commitments before anyone knows who will reject, the commitment of a rejected attempt becomes public, and it must leak nothing about the key. The commitment $`\mathbf{w} = \mathbf{A}\mathbf{y} + \mathbf{y}'`$ involves both parts of the nonce, following [the open commitment](../test-hidden/open-commitment.md). The set of nonces that produce a particular $`\mathbf{w}`$ is a coset of the lattice of solutions to $`\mathbf{A}\mathbf{y} + \mathbf{y}' = 0`$. A Gaussian whose width exceeds the smoothing parameter of a lattice puts equal mass on each coset of the lattice, and Rime samples its nonce from such a Gaussian. It follows that $`\mathbf{w}`$ is uniform, while conditioned on $`\mathbf{w}`$ the nonce remains Gaussian on its coset. Revealing a rejected attempt discloses a uniform vector and the test's outcome.

The result is statistical, a concrete version of the regularity lemma of [Lyubashevsky, Peikert and Regev](https://eprint.iacr.org/2013/293) (section 7, which cites a close form due to Stehlé and Steinfeld for power-of-two rings).<sup>[Lean](../../lean/Rime/Statement/Further.lean#L173 "Rime.Smoothing")</sup>

### Steering the commitment

The verifier recovers the high bits $`\mathbf{w}_1`$ of the commitment using *hints* that flag each coefficient pushed by noise over an edge of a HighBits cell. Hints are capped at 55 in any signature. In Rime this noise is a sum over $`T`$ signers, which means more hints.

All parties search a fixed list of 4,096 short offsets $`\mathbf{u}`$ for the one that places $`\mathbf{w} + \mathbf{A}\mathbf{u}`$ farthest from the edges. They can do this because $`\mathbf{w}`$ is public. The chosen offset becomes a public component of the nonce, and through it the response $`\mathbf{z}`$ moves by $`\mathbf{u}`$.

A second degree of freedom comes from the verifier, which checks nothing about the hints except that they lead to the hashed $`\mathbf{w}_1`$. For the three coefficients closest to an edge, either rounding is then accepted, and each choice changes $`\mathbf{w}_1`$ and with it the challenge. That gives eight candidate challenges, and a public rule determines which is used. At 3 of 5 this [steering](../test-hidden/open-commitment.md) takes the mean number of hints from 66 down to 48, clear of the limit of 55.<sup>[measured](../../code/calc/rime/hints.py)</sup>

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/rime-steering-dark.svg">
  <img src="../../figures/rime-steering.svg" width="640" alt="Top: coefficients of the commitment among the cells of high bits, before and after a public offset moves them away from the edges. Bottom: the number of hints that an attempt needs, for a standard signer, for Rime with steering and for Rime without it, against the limit of 55.">
</picture>

*Figure 3. Once a public offset has moved the commitment away from the edges, nine attempts out of ten respect the limit on hints (3 of 5, simulated).*

### Masked responses

Each piece is [divided equally](rime-shorter.md) among the signers that hold it. The longest share becomes shorter, and no new assumption is needed. At 2 of 3, parties 1 and 2 hold the piece missing from party 3, half each. Each response from them then includes $`c`$ times half a piece, which places the response on a grid with a fractional offset. Seen individually, one such response would determine the hidden piece modulo 2 in all 2,816 of its coefficients.<sup>[measured](../../code/calc/security/attacks-rime-bare-responses.py)</sup> Individual responses leak; their sum, holding the whole piece, does not.

Accordingly, signers share keys pairwise, and each pair derives from its key a uniform mask for every attempt. One of the two adds the mask to its response and its partner subtracts it. The input to this derivation is a hash of the session and of all its challenges. The masks cancel only if every honest signer has answered the same request, in which case the sum is all that is revealed.

The proof says nothing about faults or side channels. If, at 3 of 5, two parties are corrupt and two responses are revealed without masks, the hidden piece becomes known modulo 6. For ML-DSA-65 that determines a third of the coefficients and narrows each of the rest to two values, and what is left falls to lattice reduction ([estimated](../../code/calc/rime/unmasked.py)). For ML-DSA-87 it is enough to recover the key.<sup>[measured](../../code/calc/security/attacks-rime-bare-responses.py)</sup>

These are the masks of [threshold Raccoon](https://eprint.iacr.org/2024/184), in the version of [Espitau, Katsumata and Takemure](https://eprint.iacr.org/2024/496) and [Katsumata, Reichle and Takemure](https://eprint.iacr.org/2024/1033), who key them on the transcript. Moulin's [cover](../test-hidden/cover.md) is built the same way, as a mask on the response that cancels only if a hidden test passed.

## Signing protocol

The first of a session's three steps runs before the message is known.

1. Commit, before the message. Every signer rounds each coefficient of its commitments to one of 1,024 cells, a ten-bit index, and sends these bits masked with a one-time pad. The pad is derived from a 48-byte seed, and a hash of that seed, called its *digest*, accompanies the padded vector. The coordinator sums the padded vectors into a single *padded sum*.
2. Open. A signer tests that the signer set has $`T`$ parties and contains it, and that its own digest stands at its place in the list. If it approves the message, it uses a hash to bind it to the signer set, all digests and the padded sum, and afterwards opens its seed. Each step uses up the state that the step before it left, so a commitment opens once and is answered once.
3. Respond. With all seeds in hand, each signer tests every seed against the digest that it bound and aborts if one fails. It then strips the pads from the sum and derives the challenges locally, steering included. It tests every attempt and sends its accept bits, together with a masked response for every attempt that it accepts. For an attempt that all signers accepted, the coordinator adds the responses and the offset and computes the hint. It outputs the first signature that the verifier accepts, and if there is none it starts a new session on new commitments.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/rime-session-dark.svg">
  <img src="../../figures/rime-session.svg" width="640" alt="A session of Rime. Before the message each signer sends its rounded commitments under a pad. After it the coordinator sends one padded sum, signers open their pads, derive the challenges, test each attempt on their own share and send masked responses.">
</picture>

*Figure 4. A round that precedes the message and two that follow it, labelled with one signer's mean bytes at 3 of 5.*<sup>[computed](../../code/calc/rime/bytes.py)</sup>

The sum of the rounded values takes the place of $`\mathbf{w}`$; its rounding error joins the noise that the hints absorb. As with the aggregator of [MuSig2](https://eprint.iacr.org/2020/1261), a signer reads a single vector rather than the $`T-1`$ vectors of the other signers. The specification calls step 2 *Reveal*. In the Reveal request of [Table 2 of the specification](../../specs/rime.md#8-a-signing-session) that vector comes to 1,920<i>K</i> bytes, whereas hash commitments would need 1,920<i>K</i>(<i>T</i> − 1). Summing values under pads that are opened later is the technique used in [secure aggregation](https://eprint.iacr.org/2017/281).

In addition, the pad keeps each challenge input $`\mu \Vert \mathbf{w}_1`$ unpredictable up to the moment the last honest signer opens its seed. A dishonest coordinator may send a false sum, but that sum and all the other pads are fixed before the last honest commitment is revealed. Consequently the opened value equals this uniform commitment plus an offset chosen without knowledge of it. This lets the reduction program the hash without rewinding, for any number of concurrent sessions.

## Error of the rejection test

Wherever the ratio of densities in the test is at most 1, the test is exact. Deep in the tail the ratio exceeds 1 and is clipped by the minimum, which leaves the accepted values without that part of the centred Gaussian. The missing part, the *clipped mass*, is the test's main error. For the longest shift that the checks below admit, it is roughly $`2^{-49}`$ at 2 of 3 and $`2^{-51}`$ at 3 of 5.<sup>[computed](../../code/calc/rime/constants.py)</sup> Such an error is too large to be summed as a statistical distance over $`2^{64}K`$ attempts, i.e. $`2^{64}`$ sessions of $`K`$ attempts each.

Forgery, however, is a search problem, for which a bound on ratios of probabilities suffices, and the Rényi divergence provides one ([Bai et al., 2018](https://eprint.iacr.org/2015/483); [Prest, 2017](https://eprint.iacr.org/2017/480); for imperfect rejection, [Devevey et al., 2022](https://eprint.iacr.org/2022/1249)). If an event has probability $`\varepsilon`$ under ideal tests, its probability under the real ones is at most a factor times $`\varepsilon^{0.9996}`$. The proof uses the divergence at a high order, which brings the exponent this close to 1. Every step (an accept bit or a released response, for instance) carries a cost, and the logarithm of the factor is the sum of these costs over all steps.

Because the clipped mass rises steeply with $`\nu`$, the length of the shift $`c\mathbf{s}^{(i)}`$, two checks bound $`\nu`$. Its square $`\nu^2`$ is the inner product of the autocorrelation of the share with that of the challenge, the latter being $`cc^\ast`$ for $`c^\ast = c(X^{-1})`$. The two checks correspond to these two autocorrelations:

- A public *filter* admits a challenge $`c`$ only when $`cc^\ast`$ is small away from the centre. Among the eight candidates produced by steering, one almost always passes. An attempt where none passes has no challenge, and no signer accepts or answers it.
- A secret *key check*, applied to each share at key generation, bounds the moment generating function of $`\nu^2`$ over random challenges. One or two keys per hundred fail it.<sup>[measured](../../code/calc/rime/keys.py)</sup>

Between them the checks bound $`\nu`$ at every admitted challenge, and the key check additionally bounds the tail of $`\nu`$. Rejecting keys could skew their distribution. The proof, however, makes passing the check part of the adversary's winning condition, so the MLWE instance is left unchanged. [Dilithium-G](https://cryptojedi.org/papers/dilithium-20170627.pdf) and [HAETAE](https://kpqc.cryptolab.co.kr/haetae) test their keys with the same aim, and [Pebble](https://silencelaboratories.com/papers/pebble-normal-threshold-ml-dsa.pdf), a published threshold ML-DSA with Gaussian nonces, includes a test of this kind for shares (section 6.1).

Accept bits and released responses both reveal information about the test, at different costs. An accept bit is a coin whose bias differs from the ideal by the clipped mass, and its cost grows quadratically in that difference. That cost is small enough that accept bits can be charged at the worst challenge.

Releasing a response is much more expensive. In the clipped region responses occur too rarely, and at the high order used in the proof this costs in proportion to the mass itself. At the worst challenge the cost is too high for the test's constant $`M`$ (Figure 5). Responses are released, however, only on challenge inputs that were fresh when the last honest signer opened its seed, and no party can bias these. Releases are accordingly charged in the proof at the mean over challenges rather than at the worst case.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/rime-renyi-dark.svg">
  <img src="../../figures/rime-renyi.svg" width="640" alt="Bits of security lost over 2^64 sessions against the length of the shift, on a logarithmic scale. Real shifts cluster where the loss is negligible. The worst admissible shift would cost 454,000 bits. The proved mean over challenges costs 0.6 bit.">
</picture>

*Figure 5. Loss over $`2^{64}`$ sessions at 3 of 5, supposing every release were charged at a single length of the shift. With this $`M`$ the worst case yields no bound, while the proved mean costs 0.6 bit.*<sup>[computed](../../code/calc/rime/release_cost.py)</sup> For the same loss, a proof that accounted for the worst case would need 129 attempts rather than 75 with this key check ($`M = 2.71`$, 425 kB compared with 267), and 117 with a check that bounds only the worst challenge. If the filter's bound were also lowered from 2,048 to 1,250, it would need 106, and the simulator of [Lemma 11](../../proofs/rime.md#66-games-10-to-12-take-the-hidden-piece-out-of-signing) would need a loop of 5,907 trials in place of 2,330.<sup>[computed](../../code/calc/rime/release_worst_case.py)</sup>

## Security

A forgery is a signature that the honest parties did not give the forger. The notions disagree about what has been given:

- *Weak unforgeability* regards a message as signed as soon as one honest party has opened a session on it.
- *Released unforgeability*, the stronger notion, regards a challenge input as given only after all honest signers have accepted and answered its attempt.
- In the *strong* form of the released notion, two different signatures on one challenge input also make a forgery.

[The definitions](../../specs/definitions.md#forgery), which read the [levels](../../terms.md#level) of [Bellare, Tessaro and Zhu](https://eprint.iacr.org/2022/833) for several rounds, assign the first two notions level 0 at approval and level 4 at release, toward one commitment (in the two-round form). If corruption is static, the weak bound also covers every message on which no session was opened by all of its honest signers, which is level 4 at approval.<sup>[proof](../../proofs/levels.md#rime)</sup>

Because anyone can force key generation to start over, the adversary may choose among $`Q_g`$ runs of [key generation](rime-keys.md). Lean proves the following for the released notion at ML-DSA-65, with $`T-1`$ static corruptions and $`2^{64}`$ sessions:

```math
\Pr[\text{forgery}] \le Q_g \left(1.51 \cdot \mathsf{Adv}_{\mathrm{MLWE}}^{0.9996} + 4.1 \cdot \mathsf{Adv}_{\mathrm{STMSIS}}^{0.9996}\right) + \text{rest},
```

where STMSIS abbreviates SelfTargetMSIS. The remainder gathers the machinery, collisions and guesses of 32-byte secrets (these dominate when all advantages are zero) and small statistical terms.<sup>[Lean](../../lean/Rime/Statement.lean#L178 "Rime.Numbers")</sup> The game in Lean operates on the bytes of the specification and includes key generation and classical hash queries. In it, $`Q_g`$ refers to the runs of one fixed honest party, or else the bound is summed over the honest parties. [The paper proof](../../proofs/rime.md) has the same factors and exponent. Its remainder is smaller, and only the machinery and collision terms differ.

These constants hold for all group sizes. The factor 1.51 (0.6 bit) is the Rényi factor for ideal rejection and exact samplers.

The factor 4.1 in addition absorbs a forgery at a programmed input that some honest signer never answered. The reduction can do nothing with a forgery at an input it programmed. Still, that signer's accept bit was never shown, and had it been a rejection, that input would not have been programmed. Flipping that bit loses a factor $`M/(M-1)`$, where $`M`$ is the constant of the test. That factor is largest at 2 of 2. Evaluated at 3 of 5, it would produce 2.7 rather than 4.1. Both coefficients equal 1.51 under the weak notion. The strong form additionally involves MSIS, and Lean proves this form only for an inner game of the proof.

[Section 7 of the proof](../../proofs/rime.md#7-what-lean-proves-and-quantum-adversaries) sets out the theorems and their limits. For implementers, two more points are relevant.

- Quantum queries. When hash queries are quantum, Lean proves the same chain of reductions in a nested form that lacks closed constants.<sup>[Lean](../../lean/Rime/Statement.lean#L222 "Rime.QuantumBound")</sup> A proof on paper leaves the hash calls of ML-DSA-87, ML-KEM and KMAC outside the oracles. It obtains closed terms carrying the same factors on the lattice problems.<sup>[proof](../../proofs/resets-lift-rime.md)</sup> It covers cloned signers as well, with the option of [bound sessions](../../terms.md#bound-sessions), which guard against cloned or reset signers and are described under [Limitations](#limitations). In the absence of clones, the factors on ML-KEM and the PRF also equal the classical ones.<sup>[proof](../../proofs/rime-quantum.md)</sup>
- The code. For the two-round form and accept bits first at ML-DSA-65 (parameter sets 1 and 2 in [Table 2](#parameter-sets-at-3-of-5)) and for the masked two-round form with [Gaussian pieces](../../specs/rime-variants.md), on its own MLWE instance, these bounds also hold, at twice the adversary's messages, for the [Rust crate](../../code/rime/) as translated into Lean by [Aeneas](../methods/formal-methods.md), with SHAKE still a random oracle and within [the limits of the refinement proof](../../lean/TIES.md). The same holds for Lean's adaptive bounds, with numbers for classical adversaries, for corruptions that hand over a party's seed and the bytes it has drawn.<sup>[Lean](../../lean/ties/Refine/Rime/Statement.lean#L18 "Rime.Tie.Claim")</sup>

The bound determines Rime's security margin. Evaluated with published estimators, under the usual heuristic that an attacker's advantage grows with its work, the bound at $`Q_g = 1`$ lies 0.6 bit below the security of one standard ML-DSA-65 key, or about 2 bits if the reduction's own work is counted.<sup>[estimated](../across/margins.md)</sup> Anyone can force restarts of key generation, and each doubling of $`Q_g`$ costs a bit.

The proof can also be written to end at a forgery against standard ML-DSA. Once the hidden piece's image has been replaced and $`\mathbf{t}`$ is uniform, a real ML-DSA public key is substituted at the cost of one more MLWE term. A forgery at an input that the reduction did not program is then a forgery against ML-DSA with no signing query.<sup>[Lean](../../lean/Rime/Statement.lean#L147 "Rime.endTerm")</sup> Mithril and Pebble end their proofs in this way.

Adaptive corruption costs a guess, as Mithril's authors note. The reduction guesses a set of $`T-1`$ parties that will contain all corrupt ones and runs them on real secrets, so that it can hand over their whole history without erasure. For the weak notion the factor is $`\binom{N}{T-1}`$, 3.3 bits at 3 of 5. For the released notion, a guess of the exact corrupt set costs 4.0 bits there. With no state reset or cloning, a finer proof on paper brings this to 3.3, [in the two-round form](../../proofs/adaptive-rime.md#3-the-released-notion-at-the-smaller-factor) and [with accept bits first](../../proofs/rime-carried.md#3-the-smaller-adaptive-factor). Lean [sums over the same guesses](../../lean/Rime/Statement/Further.lean#L106 "Rime.Adaptive"), and over the honest party whose runs of key generation $`Q_g`$ counts. For classical adversaries Lean gives this sum [with numbers](../../lean/Rime/AdaptiveNumbers/Main.lean "Rime.AdaptiveNumbers.Main.unforgeable"). While the images of the pieces are public, no classical straight-line reduction to a non-interactive problem avoids the guess if it keeps the matrix uniform.<sup>[proof](../../proofs/adaptive-rime.md#4-the-guess-is-forced-for-a-uniform-matrix)</sup>

## Cost

Most responses in a session are wasted, in that only an attempt that all signers accept becomes a signature. This waste is the motive for a second form, *accept bits first* ([details](rime-shorter.md#accept-bits-before-responses)). Signers begin by sending only their accept bits, and the coordinator follows by requesting at most four responses, at attempts that all signers accepted. A signer refuses a request for more than four responses, and refuses any second request. It responds only at attempts that it accepted itself, since responses to rejected attempts would reveal the key to $`T-1`$ corrupt signers.<sup>[measured, scaled](../../code/calc/security/attacks-rime-accept-bits.py)</sup> This form has one more round. Its sessions are smaller, fail more often and are run again after a failure, and its round counts are averages over these repeats. Under this form, an attempt is deemed signed as soon as the honest signers have all set their accept bits, a notion weaker than released unforgeability. Weak unforgeability, on messages that were not approved, keeps the bound of the two-round form. If attempts were instead counted by their released responses, the loss on SelfTargetMSIS at $`2^{64}`$ sessions would be 66 to 67 bits.<sup>[proof](../../proofs/rime-answered.md#1-wins-and-theorems)</sup>

Table 1 reports the bytes sent by one signer under both forms. Two more rows compare Rime with Mithril. One evaluates Rime at Mithril's parameter setting, and the other repeats Mithril's published figures.

| ML-DSA-65 | 2 of 2 | 2 of 3 | 3 of 3 | 3 of 5 | 4 of 4 | 5 of 5 |
|-|-|-|-|-|-|-|
| attempts $`K`$ in a session | 12 | 14 | 31 | 75 | 83 | 244 |
| sent, two rounds | 51 kB | 58 kB | 125 kB | 267 kB | 323 kB | 916 kB |
| sent, accept bits first | 19 kB | 21 kB | 35 kB | 71 kB | 78 kB | 208 kB |
| sent, two-round sessions with fewer attempts, in no more rounds | 17 kB | 18 kB | 39 kB | 79 kB | 97 kB | 270 kB |
| sent, at Mithril's setting | 27 kB | 26 kB | 34 kB | 53 kB | 57 kB | 142 kB |
| Mithril, from its tables | 46 kB | 76 kB | 137 kB | 944 kB | 396 kB | 1,188 kB |

Table 1. Bytes sent by one signer for one signature, on average. The row for accept bits first is computed under the weaker notion, in which an attempt is deemed signed once all honest accept bits are set.<sup>[computed](../../code/calc/rime/bytes.py); [fourth row](../../code/calc/rime/cells.py)</sup> [Measurements](../../benchmarks/designs/rime.md) of rows two and three at 2 of 3, 3 of 5 and 5 of 5 agree to within 2%, the variation over 900 signatures.

- The first four rows admit $`2^{64}`$ sessions. One two-round session of $`K`$ attempts in 256 fails.
- Under accept bits first, a session has between 5 and 89 attempts, and one session in 8 to 12 fails. That averages 3.2 to 3.4 rounds if the repeats use spare commitments prepared earlier, and 3.3 to 3.5 if each repeat first sends new ones. Our runs held no spare commitments and needed 3.4 to 3.5 rounds.<sup>[measured](../../benchmarks/designs/rime-flags.md)</sup>
- **Fewer attempts.** The two-round form can run smaller sessions too, via [an option](../../specs/rime.md#8-a-signing-session) under which the theorems hold.<sup>[proof](../../proofs/rime.md#4-the-theorems)</sup> In the fourth row the sessions have 3, 3, 7, 15, 17 and 48 attempts. Sessions with those counts send the fewest bytes within the mean rounds of the row above, with no spare commitments, and from a quarter to a third of sessions of these sizes fail. When rounds are matched in this way, accept bits first save nothing for two signers, and from a tenth to nearly a quarter for three or more. The saving is larger in the bytes sent after the message (17 kB, or 16 in runs, for 50 at 3 of 5) and in five rounds on spare commitments (43 for 62).<sup>[computed](../../code/calc/rime/cells.py)</sup>
- Mithril chooses its parameters for $`2^{50}`$ queries and for sessions that succeed half of the time, and to match, the last two rows count a signature as two sessions. Evaluated on these terms, a Rime session has 3 to 18 attempts, on [parameters](../../code/calc/rime/rows.py) that no parameter set has.
- Our proof holds only with more attempts than signers, $`K \gt T`$. At 2 of 2, 2 of 3 and 3 of 3, this lifts the success rate of sessions at Mithril's setting above one half, to 81, 77 and 63%, and a signature averages 16, 17 and 27 kB.<sup>[computed](../../code/calc/rime/rows.py)</sup>
- At 2 of 2, 3 of 3 and 4 of 4, Mithril's figures are read off its Table 9, and elsewhere they are double the bytes of one session in its table of ML-DSA-65 parameters (Figure 10). These figures include one response for each attempt. If rejected attempts sent none, as in Rime, the figures would be about 20 to 30% lower.

In the two-round form, about half of Rime's bytes go out before the message is known, and a signer receives about half the volume it sends. Accept bits first raise both fractions. The share sent before the message goes up from about 55% at 2 of 3 to about 80% at 5 of 5, and received bytes go from about 65% of sent bytes to about 95%.<sup>[measured](../../benchmarks/designs/rime-flags.md)</sup>

On one Xeon core, our portable code needs 8.1 ms for a signer and 3.8 ms for the coordinator at 2 of 3, and 44 and 21 ms at 3 of 5.<sup>[measured](../../benchmarks/designs/rime.md#t3-n5-f2-set65)</sup> With accept bits first, the figures for a signer at these sizes are 3.8 and 17 ms.<sup>[measured](../../benchmarks/designs/rime-flags.md#t3-n5-f2-set65)</sup> Mithril reports 1.4, 3.6 and 12.8 ms per party for signing and combining at 2 of 2, 3 of 3 and 4 of 4, with ML-DSA-65 in Go on an Apple M3 ([Table 9](../../benchmarks/published.md#mithril)).

## Parameter sets at 3 of 5

Throughout its life a key stays in one *parameter set*, which settles its form and parameters. The main sets appear in Table 2. *Masked* refers to the two-round form with pairwise masks, and *accept bits first* to the form described in the previous section. The sets all withstand two corrupt parties and are all implemented. The [Lean](../../lean/Rime/Main.lean) proofs cover sets 1 and 2, and [static bounds at ML-DSA-87](../../lean/Rime/Mldsa87/Proof/Numbers.lean) cover sets 3 and 4. None of these four sets identifies cheaters, repairs a lost share, or refreshes or reshares a key. Other sets [identify cheaters](rime-cheaters.md) or [repair a share](rime-keys.md#share-repair).

| Parameter set | Form | Sent | Rounds after the message | Assumptions of unforgeability |
|-|-|-|-|-|
| 1 | masked | 267 kB | 2 | ML-DSA's lattice problems |
| 2 | accept bits first | 70 kB | 3.4 | ML-DSA's lattice problems |
| 3, 4 | the same at ML-DSA-87 | 190, 52 kB | 2, 3.3 | ML-DSA's lattice problems |

Table 2. Sent figures give the measured number of bytes that one signer sends for one signature ([sets 1 and 3](../../benchmarks/designs/rime.md), [sets 2 and 4](../../benchmarks/designs/rime-flags.md)). The last column gives the assumptions behind unforgeability ([variants](../../proofs/rime-variants.md)). For sets 2 and 4, which put accept bits first, the claim at release is stated for the weaker notion. Under that notion, an attempt on an approved message counts as signed once the honest accept bits have all been set. For sets 1 and 2, and for the masked form of set [3](../../lean/Rime/Mldsa87/Proof/Adaptive/All.lean "Rime.Mldsa87.MaskedForm.Model.Adaptive.claims"), an adaptive bound is checked in Lean, and for set 2 the check goes only through the refinement proof for the code. Set 4 has one in the same way, through [its refinement proof](../../lean/TIES.md#rime-at-ml-dsa-87). At ML-DSA-87 no claim shows the numbers of the adaptive bound to be under 1. Each of the four sets can be run with bound sessions (see [Limitations](#limitations)). For cloned state, the claim of bound sessions has a written proof.

Other designs also work under one long-term key. [Helped Moulin](../test-hidden/moulin-helped.md) signs under a standard key that can be reshared, at a cost of around 1 MB and seven rounds after the message, provided that all five parties prepare each batch. Three ideas resemble Rime more closely:

- [Nilas under a Rime root](../test-skipped/nilas-root.md) signs with short-lived keys and sends a great deal less, on condition that verifiers check two signatures.
- The [all-live signer](all-live.md) cannot sign unless all five parties answer.
- [Rime with joined answers](rime-earned-wider.md) uses fewer rounds without leaving the strong notion or, on stock pieces, ML-DSA's lattice problems. The form is short-lived, sized for $`2^{44}`$ attempts, with rounds run before the message and spare sessions standing by.

If all five parties participate, [Pingo for helpers](../test-hidden/pingo-wider-check.md) sends 13 kB over five rounds under ML-DSA's lattice problems, using pools of 1,000 attempts whose preparation takes 36 rounds in advance.<sup>[computed](../../proofs/glaze-helpers-whole.md#5-costs)</sup> Two more ideas push further in narrower settings. Provided all five are online, [Rime in turns](rime-in-turns.md) with [packed responses, a grid and second listings](packed-responses.md) would need fewer bytes than Rime in three rounds, under the same problems (see [the table for small groups](../across/small-groups.md)). When one signer is co-located with the coordinator, [kept pieces](kept-pieces.md#first-protocol-a-host-that-tests-first) cut what the rest send.

## Limitations

- Costs rise exponentially on two fronts. The number of pieces is $`\binom{N}{T-1}`$, and the pass rate $`M^{-T}`$ drops even as the test's constant $`M`$ increases with the group. For $`2^{64}`$ signatures, [a lower bound](../walls/local-nonces.md) on proofs of this kind means at least 66, 1,500 and 60,000 attempts for one pass when $`T = 9`$, 13 and 17.<sup>[Lean](../../lean/LowerBounds/Reject/Gauss/Statement.lean)</sup> Its setting is a heuristic Gaussian model at [reference widths](../../terms.md#reference-widths), with the shortest hard key parts. At the widths Rime actually uses, and with $`N = T`$, Rime's exponent $`T \ln M`$ is [within a quarter](../../proofs/lower-bounds/reject.md#9-where-designs-stand) of that bound's exponent for real Gaussians.<sup>[computed](../../code/calc/bounds/reject.py)</sup>

  Some forms get further. [Shorter shifts](rime-shorter.md) can still sign at 7 of 10 under MLWE at other distributions or sizes, for around 1.5 MB at ML-DSA-65, and [two wider forms](rime-wider.md) reach beyond that for few signers or an honest majority. [Earned responses](rime-earned.md) reach further yet under MLWE at other distributions or sizes, as a short-lived form. Its proof covers $`2^{44}`$ attempts by each party, under static corruption and a weaker notion in which an announced attempt counts as signed. Signing lasts around seven to nine rounds after the message, on spare sessions. Runs at 7 of 10 on ML-DSA-65 used [52 kB](../../benchmarks/designs/rime-earned.md) of traffic for $`2^{44}`$ attempts, on keys from a shortened key check, and [50 kB](../../benchmarks/designs/rime-earned.md#bytes-later-t7-n10-f6-row5-format65-key-rated-check-whole-spare3) under one key that passed the whole check. [Fewer rounds](corner-rounds.md) come at the expense of more bytes.
- A reused nonce discloses a share. If a process is cloned between rounds, or the random source repeats, the same nonce ends up answering two challenges. FROST is open to the same exposure [one use later](../across/state.md), and [Meng, 2026](https://eprint.iacr.org/2026/2566) observes it in Mithril under simulated faults. Two such sessions and $`T-1`$ corrupt parties suffice to recover the key. If this happens to all signers, any observer of two published signatures on the same nonces can compute the key.<sup>[measured](../../code/calc/security/randomness-rime-sessions.py)</sup> In key generation with $`N \le 2T - 2`$, clones of this kind allow cheaters to [plant a key](rime-keys.md#attacks-by-corrupt-parties-on-key-generation), and with $`T - 1`$ cheaters one clone may be enough.

  An idle party is at risk as well, by way of the *offer* it holds: a handle for its next Commit that, with its key and a salt from the coordinator, fixes its nonces. The party therefore replaces that salt before Commit by a hash of its seed, the salt and bytes drawn at that moment. That rules this case out if the bytes never repeat, which needs a source outside the image of the machine. This does nothing for a state between Commit and Reveal, which a coordinator can stall.

  A value from outside the process that is new at each copy protects against copies made at any moment, even with $`T - 1`$ corrupt parties present. Commit reads it once, into that hash, keeps it with the state and never shows the hashed salt. Reveal takes in its whole request, then the state, then reads the value again, and refuses unless it is the kept one; no byte leaves, no reply is stored and the state does not return before this test. A run of key generation treats its start and each reply alike, with a count of runs in a form that holds under copies. The bound takes it that the bytes drawn beside one such value do not repeat, and that acknowledgements use fresh bytes.<sup>[proof](../../proofs/resets-rime.md#21-a-value-from-outside-the-process); [measured](../../code/calc/security/randomness-rime-outside.py)</sup>
- Bound sessions protect in part. With this option, the first messages of all signers are fed into the hash that generates each nonce, following the resettable protocols of [Goyal and Sahai](https://www.iacr.org/archive/eurocrypt2009/54790055/54790055.pdf). Values derived from the pair keys and the session also cover each pad seed, and before it answers a signer tests a tag on the session from each co-signer, so an honest signer's seed opens and its responses leave only when all honest signers have bound the same session. A signer that is cloned or whose randomness repeats is shielded by this if at least one co-signer drew fresh bytes, was not cloned, and is corrupted neither then nor later. The condition must hold in each signer set ever used, and it is the coordinator who picks the set, so corrupt and cloned parties together must not reach $`T`$. With $`T - 1`$ corrupt parties present, the option gives no signer any protection. Its overhead is 0.2 to 0.8 kB, and it binds commitments to the signer set.<sup>[proof](../../proofs/rime.md)</sup>

  Nonces computed by a PRF, with each commitment accompanied by a proof, [remove the reuse](../across/state.md) even when $`T-1`$ parties are corrupt. This is how [MuSig-DN](https://eprint.iacr.org/2020/1057) by Nick, Ruffing, Seurin and Wuille operates. With this approach, a signer proves its nonces in zero knowledge in each session, at 4,482 Keccak calls for 2 of 3 and 24,002 for 3 of 5, and verifies $`T - 1`$ such proofs.<sup>[computed](../../code/calc/security/randomness-stateless-counts.py)</sup> It is a classical argument, with premises about the proof system and with machinery for which no reduction is known (rung 4b). It covers signing but not key generation, faults or honest parties on different builds; the soundness of the nonce proofs enters key secrecy as a term.<sup>[proof](../../proofs/rime-deterministic.md#3-unforgeability)</sup> The proof system must be simulation-extractable. One accepted proof of a false commitment that shifts the challenge is all it takes for an honest nonce to be used with two challenges.<sup>[sketch](../../security/randomness-stateless.md#a-proof-for-each-nonce)</sup>
- Aborts are [not identifiable](rime-cheaters.md). A session is ruined by incorrect masked responses and also by false rejections, which can stay at honest rates where those rates sum to 1, as with three or more signers using [stock pieces](../../terms.md#piece). The coordinator's only recourse is to try other signer sets. In 12 sessions at 3 of 5 with false rejections at honest rates, none ended in a signature and no test identified any party.<sup>[measured](../../code/calc/security/attacks-rime-spoilers.py)</sup> ([Forced draws](rime-forced.md) would allow earned responses to identify cheaters, assuming an honest coordinator and a public board.) With $`N \le 2T-2`$, corrupt parties can also [spoil the key](rime-keys.md) while it is being generated.
- There is [no refresh and no resharing](rime-keys.md) in Rime. Any $`T`$ seeds that leak, at arbitrary times however far apart, suffice to compute the key. The attack has been run at 2 of 2, 2 of 3 and 3 of 5, on two keys over one [description](../../terms.md#description).<sup>[measured](../../code/calc/security/attacks-rime-runs.py)</sup> Using the seed for the adversary's groups too brings the adversary nothing more, provided each approval applies only to the group it was granted for and each description is bound to its true group. The proof handles the two forms at ML-DSA-65 with five parties or fewer, on seeds that serve nothing else, and the counts in its bound go up with the number of machines running the seed. Corruption after a cloned run, or under quantum queries after a cloned session, is covered only when sessions are bound, with a larger factor and subject to caps on the protected groups and their runs.<sup>[proof](../../proofs/second-committees.md#8-rime), [proof](../../proofs/second-committees-rime-nunatak.md#11-games-premises-and-counts)</sup> Splitting an existing key is also beyond Rime, though Mithril manages it at a loss of 7 to 12 bits.
- Several signatures can come out of one session. With all signers honest, a two-round session leaves around five signatures on its message. With $`T-1`$ corrupt signers it can leave up to around $`K/M`$, which is the number of attempts divided by the test's constant.<sup>[computed](../../code/calc/rime/signatures.py)</sup> In runs the count was 4.0 to 5.4 for honest signers, and 8.2 at 2 of 3 and 26 at 3 of 5 with $`T-1`$ corrupt ones.<sup>[measured](../../code/calc/security/attacks-rime-signatures.py)</sup> Those numbers concern the two-round form. With accept bits first, a session without a clone gives four at most.<sup>[proof](../../proofs/rime-answered.md#1-wins-and-theorems); [measured](../../code/calc/security/attacks-rime-accept-bits.py)</sup>
- A signature betrays its origin. The standard verifier accepts it, but its Gaussian $`\mathbf{z}`$ marks it out: a test on one signature passes 208 of 208 of Rime's signatures and 0 of 20 standard ones.<sup>[measured](../../code/calc/security/attacks-rime-signatures.py)</sup>

## Related work

This approach already appears in the literature. For $`N`$ of $`N`$, [Damgård, Orlandi, Takahashi and Tibouchi](https://eprint.iacr.org/2020/1110) have every party reject on the share it holds and run the attempts in parallel. In a preprint since superseded by [Hermine](https://eprint.iacr.org/2026/419), [del Pino, Espitau, Niot and Prest](https://eprint.iacr.org/2025/871) split a key into short replicated pieces, and in [Finally!](https://eprint.iacr.org/2025/872) each party rejects on those pieces. [Mithril](https://eprint.iacr.org/2026/013) applies this to the ML-DSA verifier with nonces drawn from a ball. Pebble does the same with Gaussian nonces. Rime adopts the approach, keeps Mithril's structure and draws on both Mithril and Pebble. It inherits from Mithril the [hidden piece](#replicated-key-shares), the parallel attempts, the [open commitment](../test-hidden/open-commitment.md) and a nonce that is wider in its first part, and from Pebble the Gaussian nonces and a check on the key.

On this base Rime uses five further techniques, each covered in the sections above:

- smoothing, under which a rejected attempt reveals nothing beyond a uniform vector and the result of the test;
- steering, a public offset that pushes the commitment away from the edges of HighBits;
- an even split of pieces under masks, shortening the shares and hiding the fractions that the split would reveal;
- a padded sum of commitments, which lets a signer read a single vector and keeps the challenge unpredictable (see the [signing protocol](#signing-protocol));
- a finer analysis of the test's error, which charges releases at the [mean rather than the worst case](#error-of-the-rejection-test).

Smoothing takes the place of an assumption. For rejected attempts, Finally!, Mithril and Pebble rely on MLWE at the distributions of the nonce and of an accepted response; because the balls are wide, Mithril's authors describe their instances as almost statistically verified. In Rime, this step holds statistically.

Earlier work contains precursors of both smoothing and steering. [Devevey et al., 2023](https://eprint.iacr.org/2023/245) give a statistical simulation of rejected commitments for nonces of high entropy. Pebble binds data by shifting the nonce by a public offset.

Replicated sharing was introduced by [Ito, Saito and Nishizeki, 1987](../../references.md#isn87). Dealerless generation of short replicated pieces is also found in [TORTL](https://csrc.nist.gov/csrc/media/Projects/threshold-cryptography/documents/TCall-1/TORTL-PW03.pdf), a submission to NIST's call for threshold schemes. [Thimza](https://csrc.nist.gov/csrc/media/Projects/threshold-cryptography/documents/TCall-1/Thimza-PW03.pdf), submitted to the same call, contains a related form of the rounding in the padded sum. In its section 2, each signer drops the low bits of its commitment before hashing and opening it.

Further credits appear in two proofs. [The proof of the variants](../../proofs/rime-variants.md) credits the schedule for two signers, and [the proof on adaptive corruption](../../proofs/adaptive-rime.md) credits the forced guess.

## Files

[Specification](../../specs/rime.md), [proof](../../proofs/rime.md), [Lean statement](../../lean/Rime/Statement.lean), [code](../../code/rime/), [benchmarks](../../benchmarks/designs/rime.md), [parameter search](../../code/calc/rime/). See also the pages on [shorter shifts](rime-shorter.md) (accept bits first, and shifts short enough to sign at 7 of 10), [cheaters](rime-cheaters.md) (the open and clear forms), [keys](rime-keys.md) (key generation and repair), [one round](one-round.md) and [larger groups](rime-wider.md).
