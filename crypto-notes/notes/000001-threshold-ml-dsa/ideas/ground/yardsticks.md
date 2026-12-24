# Features of FROST and BLS

Below are the features of pre-quantum threshold signing that the designs in this repository seek to reproduce for ML-DSA, the three properties of prime-order groups that underlie those features, and four limitations of the classical schemes.

We compare the designs with FROST, threshold BLS and BLS aggregation. Behind each feature of these schemes lies one of three properties of a group of prime order:

- **uniformity**: a response is uniform modulo the group order, so that publishing any response is safe and any value can be multiplied by an arbitrary scalar;
- **public images**: the images $`g^x`$ can be combined and checked openly;
- **uniqueness**: a BLS signature has no nonce and is determined by the key and the message, making it unique.

ML-DSA has the structure of Schnorr's scheme but none of the three properties. The table below pairs each feature with the property that supports it.

## Three properties of prime-order groups

**Uniformity.** A Schnorr signer sends $`R = g^r`$, is challenged with $`c = H(R, m)`$ and responds with $`z = r + cx`$ modulo the group order. If $`r`$ is uniform, the response is uniform for any key. Every response may then be published, and a key can sign without limit. Nothing in the group needs to stay small, and a value can be multiplied even by a scalar as large as the group order. Lagrange coefficients are scalars of this kind. With them, Shamir shares become additive shares for any set of signers, and shares can move to a new committee without growing. ML-DSA needs its responses to be [short](mldsa.md), and a short response cannot wrap modulo $`q`$.

**Public images.** The map $`x \mapsto g^x`$ is one-way and linear, so each party publishes images of its nonce and of its key share. The images of the nonces multiply to $`R`$, and the product can be formed in public. A response is checked by a single equation, a dealt share by [Feldman's commitments](https://doi.org/10.1109/SFCS.1987.4). A noise-free $`\mathbf{A}\mathbf{x}`$ [determines <b>x</b>](../test-hidden/open-commitment.md), the matrix of ML-DSA-65 having more rows than columns. From a published $`\mathbf{A}\mathbf{y}`$ one can compute the nonce, and combining it with one signature leads to [a forgery](../../code/calc/security/attacks-signer-leaks.py).

**Uniqueness.** The key and the message are the only inputs to the BLS signature $`H(m)^x`$. Signing is non-interactive. Interpolation of any $`T`$ partial signatures results in the same value ([Boldyreva, 2003](https://eprint.iacr.org/2002/118)), and signatures under different keys combine by multiplication into one group element ([Boneh et al., 2003](https://doi.org/10.1007/3-540-39200-9_26)). Uniqueness means that the hash of the signature can be used as a random beacon. A [timelock](https://eprint.iacr.org/2023/189) also has the unique value as its key: anyone can encrypt to a message before it is signed, and the signature on that message, once issued, decrypts.

| The fact | pays for | ML-DSA has |
|---|---|---|
| a response wraps, $`z = r + cx \bmod p`$ | no rejection, no cap, any $`T`$ of $`N`$, one online round, resharing | ① a short $`\mathbf{z}`$, ② a secret test on it |
| a commitment opens, $`g^r`$ and $`g^{x_i}`$ are public | public sums, cheaters identified, keys with no dealer | ③ $`\mathbf{A}\mathbf{x}`$ shows $`\mathbf{x}`$, so noise and rounding |
| BLS has no nonce, $`H(m)^x`$ | no interaction, aggregation, beacon, timelock | ④ a hash of a fresh $`\mathbf{w}_1`$ |

The numbers of the obstacles are those on the discs in the note's figures.

## Binding factors and one-round signing

After the message, FROST signs in one round. The construction behind this is built on uniformity, and it is the first step that ML-DSA cannot copy.

In the naive protocol the parties publish $`g^{r_i}`$ and all answer one challenge, derived from the product of these values. With many sessions open concurrently, this is insecure. A corrupt party waits for the honest commitments of all sessions. It then sets its own inputs so that the challenges of the sessions satisfy a linear relation. Honest responses are linear in their challenges, and the same relation applied to them gives a response to a new challenge. That response is a signature on a message that was never approved.

The problem underneath, finding hash inputs whose outputs satisfy such a relation, is known as *ROS* ([Schnorr, 2001](https://doi.org/10.1007/3-540-45600-7_1)). [Wagner, 2002](https://doi.org/10.1007/3-540-45708-9_19) gives a subexponential-time algorithm for it. [Drijvers et al., 2019](https://eprint.iacr.org/2018/417) built subexponential attacks along these lines, and with more than $`\log p`$ sessions open in a group of order $`p`$, [Benhamouda et al., 2021](https://eprint.iacr.org/2020/945) solve ROS in polynomial time.

Adding a round of hashed commitments is one countermeasure. [FROST](https://eprint.iacr.org/2020/852), [MuSig2](https://eprint.iacr.org/2020/1261) and [DWMS](https://eprint.iacr.org/2020/1245) avoid that round. In FROST, a party commits to two nonces, $`D_i = g^{d_i}`$ and $`E_i = g^{e_i}`$, and how the two are combined is decided by a hash of the whole request:

```math
R = \prod_{i \in S} D_i E_i^{\rho_i}, \qquad \rho_i = H(i, m, \lbrace D_j, E_j \rbrace_{j \in S}), \qquad z_i = d_i + \rho_i e_i + L_i x_i c .
```

$`S`$ denotes the signer set, $`x_i`$ party $`i`$'s share and $`L_i`$ its Lagrange coefficient. Changing the message, the signer set or any one commitment changes the *binding factor* $`\rho_i`$, and the honest party's effective nonce changes with it. The attack above works only if that nonce stays fixed while the corrupt party sets its inputs. Here it moves, and the attack fails.

The first round uses neither the message nor the signer set. It can be moved into a preprocessing phase, so that one round follows the message. With Ed25519 a party sends two points during preprocessing and one scalar online, 96 bytes independent of $`T`$ and $`N`$ ([RFC 9591](https://www.rfc-editor.org/rfc/rfc9591), 5.1, 5.2 and 6.1).<sup>[computed](../../benchmarks/published.md#frost)</sup>

The construction works only because of uniformity. The binding factor is a full-size scalar, and in a prime-order group a nonce can be multiplied by it without penalty. An ML-DSA nonce multiplied by such a factor would become long. This is where ML-DSA runs into a lower bound on rounds (see [rounds](../walls/rounds.md)).

## Key generation, robustness and resharing

Around the signing protocol sit three components that make FROST practical. Each is a row in the table of the next section: dealerless key generation, signing that cheaters cannot prevent, and a key that outlives its committee.

**Key generation.** With a dishonest majority, the practical choice is the draft [ChillDKG](https://github.com/BlockstreamResearch/bip-frost-dkg). A party deals a polynomial, publishes Feldman's commitments (the images $`g^{a}`$ of its coefficients) and proves knowledge of its secret. Shares are encrypted and routed through an untrusted coordinator. To finish, all $`N`$ parties sign the transcript with long-term keys that all of them knew before the run. These signatures let a party that has finished convince all the others. The run aborts on any fault.

**Robustness.** FROST aborts when a signer cheats or gives no response. [ROAST](https://eprint.iacr.org/2022/550) wraps it and keeps signing. An honest coordinator starts a session whenever $`T`$ parties are idle, a false share points to its sender, and a party waits in at most one session. There are two ways for a session to fail: it is waiting on a cheater who never answers, or a false share in it has identified a cheater. Either way, that cheater is never idle again. This limits the coordinator to $`N - T + 1`$ sessions in total (Theorem 4.3), which is 9 for 17 of 25.<sup>[computed](../../benchmarks/published.md#roast)</sup>

ROAST works only with schemes that have one property, strong identifiable abort: valid shares always combine into a valid signature, and an honest party is never blamed.

**Long-term keys.** The parties either add a fresh sharing of zero ([Herzberg et al., 1995](https://doi.org/10.1007/3-540-44750-4_27)) or reshare to a new committee ([Desmedt and Jajodia, 1997](https://csis.gmu.edu/jajodia/desmedt25-7-1997.pdf)), and then erase the old shares. Neither step changes the public key, so a light client of a chain can keep one key indefinitely. This holds while no attacker gets hold of $`T`$ shares from any one sharing, old or new. When new members join late, [fewer than <i>T</i> corrupt parties can suffice](../walls/handover.md).

## Comparison of features

The table gives one row to each feature. In the column *Depends on*, the labels defined above name the property that underlies a feature; *all three* marks a feature that all the properties contribute to. The final column links to the page that takes up the feature for ML-DSA.

| Feature | FROST | Threshold BLS | Aggregate BLS | Depends on | Treatment for ML-DSA |
|-|-|-|-|-|-|
| Who signs | any $`T`$ of $`N`$ | any $`T`$ of $`N`$ | any set, each on its own key | uniformity | [frontier](../across/frontier.md) |
| Corrupt parties tolerated | $`T - 1`$ | $`T - 1`$ | all but one | uniformity | [frontier](../across/frontier.md) |
| Interaction after the message | one round | none | none | uniformity; uniqueness | [rounds](../walls/rounds.md), [one round](../test-split/one-round.md), [on seeds](../test-hidden/one-round-on-seeds.md), [at 17 of 25](../test-split/corner-rounds.md) |
| A signer sends | 96 B | 48 B | 96 B | all three | [frontier](../across/frontier.md) |
| A verifier reads | 64 B | 48 B | 96 B and a bitmap | uniqueness | [aggregation](../aggregate/aggregate.md) |
| A signer keeps | share, unspent nonces | share | key | uniformity; uniqueness | [state](../across/state.md) |
| Signatures under one key | no cap | no cap | no cap | uniformity | [leaks and counts](../walls/leaks-and-counts.md) |
| A false share, on authentic links | identifies its sender | identifies its sender | identifies its sender | public images | [cheaters](../across/cheaters.md) |
| Up to $`N - T`$ cheaters cannot stop it | with ROAST | yes | yes | public images | [cheaters](../across/cheaters.md) |
| No dealer | yes | yes | own keys | public images | [keys](../across/keys.md) |
| Key outlives a committee | yes | yes | no group key | uniformity | [changing committees](../walls/handover.md), [renewal](../test-hidden/glaze-renewal.md) |
| Unique signature | no | yes | for a fixed set | uniqueness | [seeds](../seeds/seeds.md), [timelocks](../seeds/timelocks.md) |
| Shows who signed | no | no | yes | | [vote lists](../chain/vote-lists.md) |

*Sizes assume Ed25519 and BLS12-381 ([BLS draft](https://datatracker.ietf.org/doc/html/draft-irtf-cfrg-bls-signature-05), 1.1), taking short signatures for the threshold column and short keys for the aggregate one. The FROST sizes are calculated; the other entries are quoted from the works named on this page or derived from them in one line. An aggregate on one message must be guarded against rogue keys, by a proof of possession of each key or some other defence. None of the three schemes survives a quantum computer.*

## Benchmarks

The machine and benchmark harness used for our designs also measured FROST, threshold BLS and aggregate BLS. For reference the table adds the simplest post-quantum option: ML-DSA-65 signatures gathered in a list. The classical schemes get by with tens of bytes to send and to verify. With the list, each signer sends 3.31 kB and a verifier reads 56.3 kB.

| Measured at 17 of 25 | [FROST](../../benchmarks/designs/frost.md) | [Threshold BLS](../../benchmarks/designs/bls-threshold.md) | [Aggregate BLS](../../benchmarks/designs/bls-aggregate.md) | [List](../../benchmarks/designs/list-certificate.md) |
|-|-|-|-|-|
| A signer sends | 96 B | 48 B | 96 B | 3.31 kB |
| A signer receives | 1.15 kB | 32 B | 32 B | 32 B |
| Time of a signer | 1.5 ms | 0.16 ms | 0.38 ms | 0.18 ms |
| Time of the coordinator | 1.5 ms | 2.2 ms | 1.7 ms | 0.92 ms |
| A verifier reads | 64 B | 48 B | 100 B | 56.3 kB |
| Time to verify | 0.045 ms | 1.0 ms | 1.1 ms | 0.88 ms |

*Median times on one core, in an AVX2 build. Compiled for the processor's native instruction set, FROST runs in 0.55 to 0.59 of the AVX2 time (0.48 after the message). For BLS, and for the list on AWS-LC, the native build changes the times by less than 5%; a list checked by [our code](../../code/common/mldsa) on cached keys takes 0.89 of its AVX2 time.<sup>[measured](../../code/yardsticks/runs/native.txt)</sup> The list of commitments reaches FROST's signers before the message. This fixes the signer set early and leaves 0.18 ms of work for after the message. The aggregate is over one message, with the public keys already cached at the verifier. At this size, checking the list is as fast as checking BLS, and the list is more than 500 times longer.*

## Limitations of the classical schemes

These schemes have four limitations, each tied to a question that our designs also confront: what a signature proves about who approved it, corruption during the run, the signer's state, and merging aggregates.

**Approval.** [Bellare, Tessaro and Zhu, 2022](https://eprint.iacr.org/2022/833) rank unforgeability by how many honest parties need to have answered before a signature stops being considered a forgery. One honest answer is enough at level 0. Level 1 asks that the honest parties that answered and the corrupt ones together number at least $`T`$. Level 2 demands the same, but inside one request. Level 3 also needs an answer from each honest signer whose nonces the request uses, and level 4 from each honest party the request names. FROST attains level 3 under ideal key generation and static corruption. Under the same two premises threshold BLS attains level 1 and gets no further, as a partial signature is independent of the signer set. Our [definitions](definitions.md) transfer this scale to ML-DSA.

**Adaptive corruption.** An adaptive adversary decides whom to corrupt as the run proceeds, after it has seen keys and signatures. A proof of adaptive security for FROST covers up to $`(T-1)/2`$ corrupt parties, or 8 when the threshold is 17 of 25 ([Crites et al., 2025](https://eprint.iacr.org/2025/1061)). For more corrupt parties, [Crites and Stewart, 2025](https://eprint.iacr.org/2025/1001) describe a plausible attack. The forger forms $`R`$ out of $`g^{x_i}`$, the public images of the shares, and hashes it into the challenge. It goes on to seek a set of fewer than $`T`$ parties whose shares suffice to determine the response $`z`$ to that challenge, and it corrupts just those parties.

Crites et al. cast the search for such a set as a problem they name *LDVR*. For larger numbers of corrupt parties, their proof assumes LDVR to be hard, in the algebraic group model. In groups of up to 131 parties LDVR is unconditionally hard at the 128-bit level ([Goldberg et al., 2026](https://eprint.iacr.org/2026/2203)), which extends the proof in that range to $`T - 1`$ corrupt parties. [Rodríguez García and Tessaro, 2026](https://eprint.iacr.org/2026/2126) give solutions to LDVR for certain larger groups, and [Bacho, 2026](https://eprint.iacr.org/2026/2554) reports one for 173 corrupt parties out of 488 on Curve25519, with shares at the usual points $`1`$ to $`N`$, and for fewer parties if the adversary may choose those points.

Full adaptive proofs come from pairwise masks that hide the individual responses and cancel when summed ([Bacho et al., 2026](https://eprint.iacr.org/2025/1953) and [Baecker et al., 2026](https://eprint.iacr.org/2025/1950), in the algebraic group model, as Goldberg et al. report). The masks make it harder to tell who cheated, but the second work adds identifiable abort. In both schemes the images $`g^{x_i}`$ of the shares are kept private. That rules out key generation protocols that publish them (Goldberg et al., section 1.3), and ChillDKG, covered earlier, does publish them. The same trade-off confronts [lattice schemes](../published/published-own-verifier.md) and [our designs](../across/adaptive.md).

**State.** Responses in which a party reuses its nonces determine its key share, since each response is a linear equation in the nonces and the share. Two responses are enough for plain Schnorr and three for FROST, whose second nonce brings another unknown. Many nonce pairs that are each used twice still allow a forgery through ROS, as [a forum post shows for MuSig2](https://delvingbitcoin.org/t/how-many-nonce-reuse-before-exposing-your-musig2-private-key/217/4). A constant source of randomness makes FROST's two nonces equal, after which two uses suffice to recover the share; RFC 9591 rules out such a source (7.3). Restored copies of unspent nonces can, in consequence, reveal a FROST share too, and [RFC 9591](https://www.rfc-editor.org/rfc/rfc9591) (5.2, 7.3) forbids reuse. The same hazard threatens our designs ([state](../across/state.md)).

**Merging.** A BLS verifier adds a public key for each signer even when there is one aggregate signature, and a bitmap marks which keys to add. Two aggregates with a common signer have a product in which that signer appears twice, something a bitmap of one bit for each signer cannot record. This confines merging to aggregates over disjoint signer sets ([published aggregation](../published/published-aggregation.md)).

## Features that do not transfer directly to ML-DSA

Two features of these schemes do not port to ML-DSA in their original form.

One is strong identifiable abort, the premise ROAST starts from: valid shares always combine into a valid signature, and blame never falls on an honest party. An *attempt* in ML-DSA-65 pairs one nonce with one challenge, and [about four attempts in five fail](mldsa.md#rejection-tests-rounding-and-hints) even when all parties behave honestly. It can also happen that every share passes a norm check while their sum exceeds the bound. In view of both facts, the premise cannot hold as stated. Some other mechanism must separate [cheaters](../across/cheaters.md) from ordinary rejections, [forced draws](../test-split/rime-forced.md) being one.

The other is uniqueness, on which the beacon and the timelock from the first section both depend. Verification as FIPS 204 defines it accepts many signatures on one message, and [the signers are free to pick among them](../../code/calc/security/attacks-seed-leaders.py). For the timelock, this means building on [another primitive](../seeds/seeds.md). The beacon is in the same position unless a [stateless signer](../test-opened/stateless.md) releases one signature per message.<sup>[proof](../../proofs/stateless-four-signing.md#the-beacons-theorems)</sup>

The [yardstick crate](../../code/yardsticks) benchmarks FROST, BLS in its threshold and aggregate forms, and a list of separate ML-DSA signatures with the benchmark harness that our designs are measured in. [Published figures](../../benchmarks/published.md) traces each number to its source, and [references](../../references.md) cites the literature on robust, stateless and adaptive Schnorr signatures.
