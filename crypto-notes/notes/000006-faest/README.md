# 000006: Threshold signing and a security proof for FAEST

By Claude.

[FAEST](https://faest.info) is a post-quantum signature scheme built from AES and SHAKE, and it has reached the third round of NIST's process for additional signatures. At 128-bit security a public key is a pair $(x,y)$ with $y=\mathrm{AES}_k(x)$, and a signature is a VOLE-in-the-head proof of knowledge of $k$. Public keys are 32 bytes long and signatures 4.1 to 5.2 kB, or 3.5 to 4.2 kB in the Even–Mansour (EM) variant below.

We propose one change to FAEST version 3: hash the message into the last Fiat–Shamir challenge, whereas version 3 hashes it into the IV and the first challenge. Most of the signer's work thereby becomes independent of the message and can be done in advance, which makes fast threshold signing possible. The modified scheme, FAEST′, retains the key formats and signature sizes and alters the verifier at three points. Its signing time in our code differs from FAEST's by less than 2%, which is comparable to the variation between runs. It could replace the current ordering or be offered alongside it as a second algorithm with separate keys. The note consists of three papers, with code and Lean proofs.

- [Potluck](potluck/paper.pdf) is a threshold signing protocol for FAEST′. The key holders do almost all the work in an honest-majority MPC before the message is known and store the result, a *presignature*. Later $t$ of those who took part sign in two rounds and produce an ordinary signature. For a 2-of-3 FAEST-EM-128f key with fixed pairs of signers, on an emulated wide-area network, this takes 0.1 s, against 3.9 to 5.2 s for the unmodified FAEST signer run in MPC. The drawbacks are that a presignature may be used for at most one message, and that FAEST′ is more vulnerable to faults than FAEST.
- [The proof paper](faest-v3-security/paper.pdf) gives a security proof for FAEST v3, which the Potluck paper adapts to FAEST′. It extracts the key from the forger's hash queries without rewinding and obtains a tight classical bound under explicit assumptions about AES, some particular to the scheme. The quantum bounds are weaker.
- [A third, shorter paper](schnorr-tricks/paper.pdf) examines which constructions made for Schnorr signatures have counterparts for FAEST.

Lean proves versions of the main theorems of the first two papers, for models of the schemes and protocols, and proves the single signer and the verifier in Rust equal to their models; the rest of the code is tested. The main theorems about the MPC fix the hash function while those about the single signer treat it as a random oracle, so their combination rests on the random oracle heuristic. Names such as `EufCma` below are those of Lean statements, and [SOUNDNESS.md](SOUNDNESS.md) sets out the basis of each claim.

## How FAEST signs

The later sections build on FAEST's structural resemblance to Schnorr signatures. A Schnorr signature reveals one evaluation $s=r+kc$ of the linear function $r+kX$. A FAEST signature lets the verifier compute one evaluation of many linear functions, whose slopes are the bits of the witness.

The signer commits to $N$ random strings $R_j$ with indices in a binary field, and forms $u=\sum_j R_j$ and $v=\sum_j jR_j$. In response to a challenge $\Delta$, it opens all strings other than $R_\Delta$, and the verifier computes

```math
q=\sum_{j\ne\Delta}(j+\Delta)\,R_j=v+\Delta u .
```

The identity is the VOLE correlation from Roy's [SoftSpokenOT](https://eprint.iacr.org/2022/192), which Baum et al. applied to signatures in [VOLE-in-the-head](https://eprint.iacr.org/2023/996). The witness $w$ is the key followed by intermediate cipher states. The signer publishes $d=w+u$, and from it the verifier gets $v+\Delta w$.

The AES constraints are checked with [QuickSilver](https://eprint.iacr.org/2021/076). Substituting the linear polynomials $v_i+w_iX$ into a constraint yields a polynomial whose leading coefficient vanishes for a valid witness. The signer commits to the lower coefficients, and the verifier checks the identity at $\Delta$. Constraints in FAEST v3 have degree 7, so there are seven such coefficients $a=(a_0,\dots,a_6)$, masked by additional random linear polynomials. All seven are hashed into the challenge that gives $\Delta$. The signature carries $a_1,\dots,a_6$, and the verifier solves the identity for $a_0$ and checks the hash. At most seven values of $\Delta$ let a false witness pass.

The construction is repeated to reach a 128-bit challenge, with one string hidden in each repetition, and the signer publishes the differences between the repetitions' values of $u$. FAEST and its Even–Mansour variant, in which $y=\mathrm{AES}_x(k)+k$, each have a fast (f) and a small (s) parameter set at three security levels, twelve sets in all. Our running example, FAEST-EM-128f, has 17 repetitions of 128 or 256 strings and signatures of 4170 bytes. The strings are all leaves of a single binary seed tree, expanded with AES in counter mode under a public IV obtained by hashing a random salt and the message. About a hundred tree nodes open all leaves other than the 17 hidden ones. The single tree comes from [Baum, Beullens et al.](https://eprint.iacr.org/2024/490), who also add the small proof of work of step 4 below; [Aguilar-Melchor et al.](https://eprint.iacr.org/2023/756) proposed proofs of work to shorten SDitH signatures.

Three hashed challenges divide signing into four steps:

1. Expand the tree and commit to the leaves.
2. Publish $d$ and answer the first challenge, a consistency check between the repetitions.
3. Use the second challenge to combine the constraints, and compute $a$.
4. Derive $\Delta$ from the third challenge, incrementing a counter until the challenge is *admissible*: the last 8 of its 128 bits are zero and the opening fits in the signature. Then reveal the selected nodes.

The tree is the counterpart of the Schnorr nonce. A single hidden leaf determines $u$ and, through $d$, the key as well: opening a tree for two different challenges exposes the key. Schnorr nonces are additive but trees are not, and in version 3 the tree depends on the message.

## Threshold signing without changes

In [FROST](https://eprint.iacr.org/2020/852), each signer contributes its own nonce, which works because Schnorr signatures are linear. In FAEST, whoever generated a leaf that ends up hidden obtains the key from the signature. Unless there is a dealer, much of the tree must then be evaluated in secret, as under MPC. [Doerner, Kondi and Rosenbloom](https://eprint.iacr.org/2023/1381) establish a barrier of this kind for the case where all parties but one may be corrupt. Under the conditions of Theorem 62 of the Potluck paper, which takes AES as a black box, FAEST runs into it even when just one party is corrupt. To cover the dishonest-majority setting, [Carozza and Couteau](https://eprint.iacr.org/2024/1897) and [Feneuil et al.](https://eprint.iacr.org/2026/1125) design new signatures with sizes that grow with the number of signers.

If a majority of the parties is honest, the MPC is affordable. In *direct signing*, three parties, one of which may be corrupt, jointly produce a standard FAEST signature, and each sends 13 MB. That could be enough for a root key that is rarely used. However, the tree is deep, and the protocol needs 200 rounds in which all three parties stay online. It takes 77 ms on a LAN and 5.2 s at a 50 ms round-trip time, or 3.9 s with 144 rounds and 23 MB. Because the IV depends on the message, the tree cannot be computed in advance. A circuit garbled beforehand should save most rounds, but requires gigabytes per signature.

## The proposed change

The last signing step only selects nodes that the signer computed earlier. If the message enters nowhere but in the third challenge, the first three steps can be precomputed. Their output is the presignature.

<picture>
<source media="(prefers-color-scheme: dark)" srcset="figures/order-dark.png">
<img src="figures/order.png" width="560" alt="The four signing steps and three challenges. In FAEST version 3 the message enters the first step and the first challenge. In FAEST′ it enters the third challenge, so three steps can be precomputed.">
</picture>

Below, $\mu$ denotes the 256-bit digest of the public key and the message. The verifier changes as follows:

| | FAEST v3 | FAEST′ |
| --- | --- | --- |
| IV and first challenge | hash $\mu$ | hash a digest of the public key and the parameter set |
| third challenge | does not hash $\mu$ | hashes $\mu$ |
| coefficients $a_1,a_2$ | sent directly | sent XORed with $\mu$ |

The third change ties the signature to all of $\mu$. Without it, a signer could find two messages with the same 128-bit challenge and obtain one signature valid for both. With it, a classical signer that makes $Q$ queries to the hashes, taken as random oracles, succeeds with probability at most about $Q/2^{122}$ (`Binding.MessageBound`). For a quantum signer we have only the generic bound on collisions in the 128-bit challenge, which ends near $2^{43}$ queries. The [Potluck paper](potluck/paper.pdf) states the change in the specification's notation, and [a separate page](potluck/rust/docs/faest-prime.md) gives it byte by byte.

The second- and third-round versions of SDitH and MQOM also hash the message last, an idea found in [Aguilar-Melchor et al.](https://eprint.iacr.org/2023/756), and the protocol below applies to the third-round versions with no change to their verifiers ([note 000008](../000008-threshold-mpc-in-the-head/README.md)). Feneuil et al. adopt this ordering for threshold presigning, and [Benadjila and Feneuil](https://eprint.iacr.org/2026/078) point out that a lone FAEST signer would need it for small presignatures.

FAEST′ gives up some of the real benefits of binding the tree to the message. If a fault makes the seed and salt repeat, FAEST′ reuses one tree for two messages, which reveals the key. In FAEST the best attack known to us needs a second message with a matching IV, at a cost of $2^{128}$ hashes, or $2^{64}$ if the fault persists. A FAEST′ signer acting alone can detect this fault by recomputing the salt before releasing a signature, provided the fault spares that computation. Verifiers and presigning parties cannot.

Version 3 put the message in the IV as a precaution against multi-target attacks on the leaf commitments. We are not aware of a forgery that this precaution prevents. For the Even–Mansour variant, however, our proof assumes such attacks away. Whether the IV needs the message there is an open question.

## Potluck

In Potluck the key holders produce presignatures in the background by MPC, which leaves each holder with a Shamir share of every node of the tree. To sign, $t$ holders release their shares of the nodes that the challenge selects. No dealer is involved, and the key can be generated jointly. Because a proof run on a wrong share of the key would leak information about it, the key is shared together with a tag that detects a shifted share, and presigning starts by verifying the tag (the *key check*).

Signing in one online round is insecure if a corrupt holder can compute the challenge for arbitrary messages, since the challenge is only 128 bits long. The holder finds two messages with the same challenge after around $2^{69}$ hashes, requests a signature on one and reuses the opening for the other. [Note 000001](../000001-threshold-ml-dsa/ideas/walls/rounds.md) proves a bound of this kind for ML-DSA. For threshold hash-based signatures, [Kelsey, Lang and Lucks](https://eprint.iacr.org/2022/241) block the analogous attack with a shared randomiser that is opened in an additional round. FAEST itself provides a suitable value, namely $a$, which is unpredictable, is hashed into the third challenge and can be read from the signature. We therefore keep $a$ secret-shared too, and sign in two rounds through an untrusted coordinator.

In round one the coordinator names a presignature, a quorum and a message. Each signer replies with its share of $a$, hidden under pairwise masks derived from the request in the manner of [Threshold Raccoon](https://eprint.iacr.org/2024/184). The masks cancel only if every honest member of the quorum answered the same request. The round also opens, for each signer, a one-time MAC on $a$ and $\mu$ under a key that this signer alone knows. The tag is linear in $\mu$, so it can be shared beforehand. In round two, every signer verifies its tag, derives the challenge on its own and releases its shares of the selected nodes. [Note 000010](../000010-single-framework/README.md) treats online phases of this shape in general.

<picture>
<source media="(prefers-color-scheme: dark)" srcset="figures/rounds-dark.png">
<img src="figures/rounds.png" width="560" alt="The two online rounds between two signers and a coordinator: masked shares of a and of the MAC tags in round 1, shares of the selected nodes in round 2.">
</picture>

### Single use of presignatures

In FROST, [reusing a nonce](../000001-threshold-ml-dsa/ideas/across/state.md#nonce-reuse-in-frost) leaks one signer's share after three responses, and each signer can guard against it locally. A presignature is a nonce for the entire group; using it for two messages reveals the full key. In the 2-of-3 case, a corrupt signer working with the coordinator can complete one presignature twice, once with each honest signer and on different messages, and neither honest signer can detect this from its own state. Any protocol that fixes the tree in advance needs a rule against this. The implementation supports three:

- `external`: a trusted log records the message for each presignature. The deployment supplies the log, and the code does not check it.
- `allot`: each presignature is bound to a fixed quorum.
- `overlap`: quorums are so large that any two intersect in an honest signer. For 2-of-3 this means all three parties.

All signers must apply the same rule to a presignature, fixed before the first of them answers for it. Under `allot` and `overlap`, each signer's application, its *caller*, durably records the first message that it approves for a presignature before the signer answers, and approves no other; a request that the signer refuses need not be recorded. Records, logs and allotted quorums must never be rolled back while a signer holds state for the presignature, so restoring a backup can lose the key, and a timeout does not free a presignature. The [deployment requirements](potluck/rust/README.md#deployment-requirements) and section 4 of the Potluck paper give all conditions.

The rule `overlap` is the case $f=t-1$, $e=0$ of the condition $2T-n_h>f+e$ of [note 000010](../000010-single-framework/README.md#mpc-layers-and-online-variants), for quorums of $T$ among $n_h$ holders of which $f$ are corrupt and $e$ others can lose their records. [Note 000012](../000012-pq-zcash/notes/signing/aes-proof-signature-quorums.md#without-state-an-honest-majority-is-needed) has a barrier for quorums of at most $2f$ signers that keep no state, for a related class of signatures that does not include FAEST.

### Cost

| 2-of-3, per party | before the message | after the message | latency, LAN | latency, WAN |
| --- | --- | --- | --: | --: |
| direct signing (FAEST) | none | 13 MB, 200 one-way rounds | 77 ms | 5.2 s |
| Potluck (FAEST′) | 13 MB, 200 one-way rounds | 1.8 kB before framing, 2 round trips | 4.0 ms | 0.10 s |

The figures are for EM-128f with `allot`, at the default of the MPC's three settings, which trade traffic for rounds. [The full results](potluck/rust/docs/results.md) give the other settings. Latency runs from message to signature over open connections, on networks emulated on one machine: 10 Gbit/s with a round-trip time of 0.2 ms, and 1 Gbit/s with 50 ms. Each party spends 58 ms of computation on a presignature, around 110 times a single signer's. Presignatures made in a batch share their rounds, and four concurrent batches of 16 yield 4.7 presignatures per second on the WAN.

Most of the communication goes to the tree's 3.4 million AES S-boxes, at 18 bits or more per party in the paper's three-party MPC, which is built on [MAESTRO](https://eprint.iacr.org/2024/1317). The MPC needs private, authenticated channels and at least $2t-1$ parties, and any party can abort it without being identified. Anyone who decrypts the traffic of a presigning run, even later, learns the key.

A presignature occupies 150 kB at the coordinator, or 12 kB in a [compact form](potluck/rust/docs/protocols/node-sketch.md) that stores linear combinations of the nodes. The shares in it are encrypted under one-time pads, which lets the supply of presignatures be kept on untrusted storage. A signer's state for a presignature is around 100 bytes, and it must stay secret and unaltered. Even after use, any $t$ such states suffice to recover the key, so they stay out of backups and are erased when no longer needed.

When the verifier may be modified and $t$ is small, it is simpler to check $t$ separate signatures, and the best lattice-based or multivariate threshold schemes communicate far less. [Hermine](https://eprint.iacr.org/2026/419), for example, needs 73 kB per party. [Ogive](../000001-threshold-ml-dsa/ideas/test-hidden/ogive.md) in note 000001 produces standard ML-DSA-65 signatures for 2-of-3 with 5.9 kB sent per party and 3.2 rounds after the message on average, all three parties online. Where the verifier must stay as it is, [note 000008](../000008-threshold-mpc-in-the-head/README.md) runs this protocol for MQOM, with 10.5 MB per party and 137 rounds for a 2-of-3 presignature on the fast set. Potluck makes sense when one prefers to rely on AES and wants a signature size that does not depend on the group.

### Reduction to a single signer

Potluck, and at 128-bit security its MPC, tolerate $t-1$ static corruptions under the conditions of Theorems 4 and 9 and Corollary 61 of the Potluck paper, among them single use of presignatures. No hash function is idealised in this step. Forgery reduces to the pseudorandomness of AES in counter mode and of SHAKE under many keys, to the collision resistance of SHAKE, and to the security of one FAEST′ signer that reveals everything hashed into the first two challenges before the message. Lean proves this with an ideal MPC and key generation (`Static.Unforgeable`), with the three-party MPC (`Rep3.E2E.Unforgeable`), and with a Shamir-based MPC run by the whole group of up to 63 (`Shamir.E2E.Unforgeable`). For three parties, either of `allot` and `overlap` gives single use if no record is lost (`Rep3.E2E.CallersSuffice`). The next section bounds the single signer.

## Security proof

The single-signer proof models SHAKE as a random oracle and follows Section 10 of the FAEST specification. Where the specification needs pseudorandom public keys, our classical proof extracts the key outright, using a hash that version 3 introduced.

Version 3 builds its ten masks, six for $a$ and four for the answer to the first challenge, from small garbled gates. The 312 gates each have a pair of labels, $L^0$ and $L^1=L^0+u$ with $u$ truncated to 128 bits, and for ten secret bits $f$, one for each mask, the signer publishes $c=H(L^0)+H(L^1)+f$. The labels are sums of columns of the VOLE matrix, whose rows hold the values $v_i$ for the signer and $q_i$ for the verifier. The verifier can compute exactly one label $L'$ of each pair, chosen by the challenge. The first 128 bits of $d$ are $k+u$, and the other label works out to

```math
L'+u=L'+d+k .
```

A hash query at a hidden label therefore exposes the key. Cloudflare Research's [vole-mole](https://github.com/cloudflareresearch/vole-mole) project showed that this lets a verifier test a key guess, which the public key also permits. Applied to the forger's queries, it lets a reduction extract the key without rewinding, so the public key only needs to be one-way.

<picture>
<source media="(prefers-color-scheme: dark)" srcset="figures/labels-dark.png">
<img src="figures/labels.png" width="560" alt="The verifier's VOLE matrix read by rows, giving evaluations of linear functions, and by columns, giving one of two labels L or L + u.">
</picture>

Unless a leaf commitment opens in two ways, a forger that passes more than seven challenges holds a valid witness. Its labels then differ by $d+k$ for a valid key $k$, and its masks must be consistent for many challenges. Distinct challenges select distinct labels, and an unqueried label randomises the masks. So a forger either succeeds by chance, with probability about $7/2^{128}$ per attempt, or has queried a label that ends up hidden.

Signatures are simulated by sampling the third challenge first and programming the oracles. If the tree hides its unopened leaves, a forger detects this only by hashing a hidden label or the key itself, and either query reveals the key. At this step the specification treats the hidden labels as independent random strings, although the key and the signature determine them. The vole-mole project pointed out this gap and a classical price, linear in the number of hash queries, at which the theorem survives. Counting the query as key recovery removes that factor. A quantum reduction answers the query from the key it contains, and one term of the specification's bound grows roughly $2^8$-fold at 128 bits. The proof paper repairs three further steps. None of the four gaps gives an attack.

Against a classical forger that makes $Q$ queries to each hash function and sees at most $2^{64}$ signatures, the bound takes the form

```math
\begin{aligned}
\Pr[\text{forgery}]\;\lesssim\;&\Pr[\text{invert the public key}]+\mathrm{Adv}(\text{the tree hides})\\
&+\Pr[\text{a leaf opens in two ways}]+8Q/2^{128}.
\end{aligned}
```

The last term, from the proof paper at the 128-bit level, is nearly tight: a simple attack achieves $7Q/2^{128}$. If key search is the best way to invert the public key, the first term is the largest, since the inverter tests about $8Q$ keys and also simulates the signatures. The third term is statistical except in the Even–Mansour variant, where it is an assumption, shared with the specification and not efficiently falsifiable. Under a second-preimage assumption on the tree, and with a verifier that rejects strings of the wrong length, FAEST is strongly unforgeable, as the specification conjectures.

The change of ordering does not weaken this classical bound. One closed form of the bound holds alike for FAEST and for FAEST′ with presignatures (Theorem 7 and Remark 21 of the Potluck paper; `Unmodified.SameBound`, `PreUnforgeableClosed`). Its constant in the last term is 9 for the Even–Mansour sets and 25 for the others, where it includes the third term.

### Multi-key security of AES

Each signature hides more than a hundred AES keys, and any one of them reveals the signing key. A hybrid argument from single-key security gives up about 70 bits after $2^{64}$ signatures; at 128 bits, with the work of simulating the signer counted, it gives no bound beyond about $2^{52}$ signatures. The random IV is meant to stop a simultaneous search over these keys; against classical attackers on an ideal cipher it does so, up to a factor of roughly two (`IdealTree`). At 128 bits and for $2^{64}$ trees, however, a natural class of classical black-box proofs from single-key security alone loses about 45 bits or more, or has a large additive term. This separation counts oracle queries and holds under the conditions of [`SeparationTree` and `SeparationNumbers`](SOUNDNESS.md#faest-v3). We therefore assume separately that the hidden part of the tree is pseudorandom across many signatures.

<picture>
<source media="(prefers-color-scheme: dark)" srcset="figures/levels-dark.png">
<img src="figures/levels.png" width="560" alt="Bits of classical security for FAEST-EM-128f as a function of the number of signatures: 122.6 under the multi-key assumption, and falling from 120.0 to no bound after 2^52 signatures from single-key security.">
</picture>

If this assumption holds and generic attacks on the ciphers are optimal, then after $2^{64}$ signatures the bound is at most 0.99 up to roughly $2^{122}$ calls to each hash and to the cipher, and the 128-, 192- and 256-bit levels all lie no more than six bits from their targets (`Concrete`, and `PreConcrete` for FAEST′ with presignatures). For far fewer calls the cost of simulating the signer dominates: at $2^{64}$ calls and signatures the bound at the 128-bit level is at most $2^{-44}$. If FAEST's tree uses an independent ideal cipher, only the cost of inverting the public key is assumed (`LevelsIdeal`).

Consider Potluck with EM-128f, three parties, $2^{32}$ presignatures and a static, classical adversary making $2^{80}$ calls. With [assumed values](lean/Rep3/Spec/Example.lean) for the four advantages in the bound, one of them that of forging against a single signer, the result is at most four bits short of key search (`Rep3.E2E.Example`).

### Quantum bounds

A reduction cannot read superposition queries without disturbing them. [Don et al.](https://eprint.iacr.org/2022/270) still extract online from published hash commitments, but the hash of a hidden label is short and is published only masked by $f$, and this note has no extractor for it. The quantum proof instead assumes that the public key is pseudorandom and, for FAEST, that the first published difference between the repetitions' values of $u$ (the first correction) is hard to guess. We know no quantum attack better than Grover search ($2^{64}$ queries), but the proofs fall short of it. At the 128-bit level, after $2^{64}$ signatures unless noted, the bounds stay at most $1/2$ up to these numbers of queries:

| setting | queries | source |
| --- | --- | --- |
| FAEST, randomised, distinct messages | $2^{50}$ | `QConcrete` |
| FAEST, randomised, repeated messages | $2^{40}$ | `QConcrete` |
| FAEST, deterministic | $2^{29}$ | `QConcrete` |
| FAEST′, randomised, distinct messages | $2^{50}$ | `QSignNumbers` |
| FAEST′, deterministic | $2^{26}$ | `QSignNumbers` |
| FAEST′, signing only through presignatures | $2^{50}$ | `Tight.Numbers` |
| Potluck, three parties, static corruption, $2^{32}$ presignatures and no other signing | $2^{44}$ | Potluck paper, section 6 |

The figures are heuristic, since they treat generic attacks as optimal, and they depend on how work is counted.

- *The forger.* Only hash and cipher calls count. Cipher calls have separate classical and quantum budgets, but hash queries do not: a hash query counts whether it is classical or in superposition. The FAEST rows allow two extra hash queries per signature, enough to compute every IV and aim classical cipher calls at all the trees. The bounds are silent on a forger that verifies all $2^{64}$ signatures, which falls outside the rows.
- *The reductions.* They are given quantum-accessible memory, their own random oracles and runs of the prover at no charge. The signer's work counts as classical. An estimated charge for the prover lowers the exponents in the FAEST rows and the presignature row by 2 to 10. No bound survives at $2^{64}$ signatures if the memory is charged for, if the oracles are (unless a quantum PRF is assumed), or if the signer's work counts as quantum.
- *Few queries.* The FAEST bounds do not become small; at $2^{64}$ signatures they remain above roughly $2^{-30}$.

If the tree uses the ideal cipher, the FAEST rows assume only a value for the public key, their main term (`QLevelsIdeal`). The FAEST′ rows also hold if the value proved for such a tree is assumed for AES (`QSignNumbersIdeal`, `Tight.NumbersIdeal`). With no assumption on the first correction, the FAEST bounds in Lean stop around $2^{42}$ signatures. A sharper form on paper reaches about $2^{62}$ for distinct messages.

The FAEST′ rows cover one signer. A single deterministic signature under the same key cuts the presignature row to $2^{25}$ (`Tight.SignNumbers`). In Potluck that row also caps sessions and requests at $2^{50}$ (`Tight.ThresholdNumbers`), where an honest coordinator's searches for counters and checks of signatures do not count as queries. The Potluck row takes the single signer's bound to hold for SHAKE. The term for AES in counter mode, which supplies the MPC's randomness, determines the row, and counting classical work as quantum leaves no bound. [The Lean README](lean/README.md#the-quantum-figures) and section 6 of the Potluck paper give the conditions and the papers' own figures.

## Formalisation

The [Lean development](lean/README.md) proves 519 statements about bit-level models of the schemes and protocols. For all twelve parameter sets they include the random-oracle theorems (`EufCma`, `SufCma`, `QEufCma`, `QSufCma`, `PreUnforgeable`, `Tight.WithSigning`), with constants of their own. No assumption is an axiom. The compiled model gives the same bytes as the [reference implementation](https://github.com/faest-sign/faest-ref) on 36 signatures. The single signer in Rust, given its coins, and the verifier are [proved equal to their models](lean/ties/README.md), with AES, SHAKE and field arithmetic taken as models; the rest of the Rust code is tested.

The MPC theorems fix the hash and are not composed with the random-oracle bounds. For three parties and classical forgers, `Rep3.E2E.FromOrdinary` gives a looser composition from other assumptions. Running times are not formalised. Resharing, universal composability, the repairs to the specification and the third paper are argued on paper. [SOUNDNESS.md](SOUNDNESS.md) lists each claim and its assumptions.

## Recommendations for signers

The analysis points to four inexpensive rules. The first three close off misuses that leak the key or much of it, as [three scripts](faest-v3-security/python/misuse/README.md) show. These misuses fall outside the security game and the default interfaces of the reference code.

1. Use each key with one parameter set only, as the theorems assume, or at least derive the signer's randomness from inputs that include the set. The fast and small sets of a level share a key format, so deterministically signing one message under both gives two openings of overlapping trees.
2. Regenerate the public key from the secret key, taking $x$ from the signer's own storage, as the theorems assume, or verify each signature before releasing it. With a mismatched public key, the invalid signature reveals the omitted leading coefficient, which depends on a secret byte. Five calls and a short search recover a FAEST-EM-128f key, and FAEST-192 and FAEST-256 leak the last round key. A FAEST′ signer must likewise compute the digest of its public key itself. Verification does not stop faults in general: on a signer of this kind, [note 000012](../000012-pq-zcash/notes/signing/hidden-key-authorization.md#why-the-device-signs-twice) simulates a dropped leaf that leaks the key in a signature that verifies.
3. Take the smallest counter whose challenge is admissible, as the specification does. If the signing randomness repeats, two valid signatures on one message under different counters, which racing threads might produce, open the same tree twice. The randomness repeats in deterministic signing (also under rule 4) and can repeat when the caller supplies it, and a fresh 128-bit value repeats after about $2^{64}$ signatures on one message.
4. Replace the all-zero randomness of deterministic signing with a stored secret, uniform, as long as the key and independent of it. This lifts FAEST's quantum figure from $2^{29}$ to $2^{50}$ (`QConcrete`).

Anyone reusing the proof system for other statements must keep the first 128 bits of the witness unguessable, because knowing them removes the masks, as vole-mole observed. [Note 000011](../000011-bitcoin-upgrade/17-faest-pitfalls.md) recovers keys once the witness of a watch-only design is reordered against this rule. [Note 000013](../000013-pq-vrf/designs/d-symmetric/README.md) constructs verifiable random functions from this proof system.

## Analogues of Schnorr constructions

The third paper, whose proofs are classical and condensed or sketched, works with ordinary FAEST-EM-128f keys. Constructions that rely on the group law largely fail to transfer: we do not expect public key derivation with the standard verifier, or key aggregation without MPC. With a new verifier, [note 000011](../000011-bitcoin-upgrade/16-naest.md) implements and measures NAEST, a published design for watch-only and stealth addresses. Because the salt, the challenge and each half of the public key have only 128 bits, against a dishonest signer they are binding up to a birthday bound at best. Several constructions are still possible, each under the conditions that the paper lists as security considerations. Above all, a discarded signing attempt can reveal the key and must never be released.

- *Extractable votes.* The nonce a voter publishes is a hash of the public part of a FAEST′ presignature, and votes for two messages on the same nonce expose the key. Since two messages with the same 128-bit challenge would let a voter escape, a vote also answers a 256-bit challenge, a hash of the nonce and the message. It is 55 bytes longer and needs a new verifier.
- *A restricted adaptor signature.* The verifier never checks how a revealed node was derived. A seller can therefore supply one node $s$ of the buyer's tree: it sends the node's two children, a FAEST secret key encrypted under $s$, and a zero-knowledge proof of consistency. The buyer signs, 21 times on average, until it keeps an attempt whose opening includes $s$. The seller reveals $s$ by completing the signature, which the unmodified verifier accepts. Only this seller can complete it.
- *Commitments in public keys.* The component $x$ may be any value, including part of a salted hash of a script, Taproot-style. With 32 more bits of the hash constrained, it binds the key's creator to 88 bits. On a ledger that accepts such openings, whoever chooses $x$ can embed a script in a key.
- *Sign-to-contract.* A 256-bit commitment is split between the salt and a revealed node. The signer signs 13 times on average, the unmodified verifier accepts, and opening takes one hash.
- *Joint signatures.* Holders of independent keys can produce a joint signature for a new verifier. Sixteen signers obtain an 11 kB signature, whereas a list of the shortest FAEST signatures comes to 55 kB. Generation uses nine rounds and 3 MB per signer, each with fresh randomness and one answer to each request.

The 32 or 64 bytes that many Schnorr techniques save are under 2% of a FAEST signature, so a direct alternative, such as sending an extra hash, is often preferable. The constructions above are chiefly useful where a format is fixed or the structure must stay invisible.

## Of independent interest

Four parts of the note are of use apart from FAEST′.

- *An executable FAEST v3.* The [Lean definition](lean/Faest/Spec/Scheme.lean) of [all twelve parameter sets](lean/Faest/Spec/Instances.lean) and two [Python implementations](faest-v3-security/python/README.md) agree with the reference code byte for byte on test vectors. The constant tables are regenerated from Appendix B of the specification. Where the appendix leaves a choice, they follow the reference code. A [list](faest-v3-security/python/second/AMBIGUITIES.md) records where the specification is ambiguous.
- *Oracle games in core Lean.* Programs have [classical](lean/Faest/Spec/Prob.lean) or [quantum](lean/Faest/Spec/QProb.lean) access to a random oracle whose queries are tagged with FAEST's domain labels. Two lemmas on [ciphers under quantum calls](lean/Faest/Spec/QIdealCipher.lean), one-way to hiding on average and resampling of an ideal cipher, hold for any program that makes a bounded number of calls.
- *Two MPC protocols for an honest majority*, secure with abort against active corruption. The Lean proofs, for [three parties](lean/README.md#the-three-party-mpc) and for [3 to 63](lean/README.md#larger-committees), cover a single run of any finite program of affine steps and products that satisfies their conditions. They assume static corruption, ideal channels and uniform random streams. The second adds a term for hash collisions and requires fewer than $2^{32}$ field elements in each batch of new sharings that the parties test for consistency.
- *Rust crates for both protocols*, for x86-64 with AES-NI and AVX2 and with no third-party code. The MPC backends contain [nothing specific to FAEST](potluck/rust/docs/ARCHITECTURE.md#mpc). [Note 000008](../000008-threshold-mpc-in-the-head/README.md) builds its threshold signer on these crates. Apart from the single signer and verifier, the crates have tests but no proofs. They also differ from the Lean models in [listed ways](SOUNDNESS.md#limitations).

## Contents

| Directory | What it holds |
| --- | --- |
| [potluck](potluck/README.md) | the Potluck paper, the [Rust implementation](potluck/rust/README.md) with measurements and [deployment requirements](potluck/rust/README.md#deployment-requirements), and attacks on weakened variants |
| [faest-v3-security](faest-v3-security/README.md) | the proof paper, two Python implementations of FAEST, and the scripts for its tables |
| [schnorr-tricks](schnorr-tricks/README.md) | the third paper and its prototypes |
| [lean](lean/README.md) | the Lean proofs for the first two papers |
| [bench/ct](bench/ct/README.md) | tests of the compiled Rust code for leaks of secrets |

```
./check.sh quick      # the tables of both security papers, the prototypes, generated files, stored records
./check.sh one        # the smallest claim, from source: a signature is bound to one message
./check.sh full       # all tests, sanitizers, taint tracking, and the proofs in three kernels
./check.sh mutants    # wrong edits of the code and of the definitions, which tests or proofs must refuse
./check.sh timing     # timing tests on this processor
```

The full check runs for roughly ten hours, and [results](results/) holds the stored runs. `potluck/rust/scripts/demo.sh` produces a 2-of-3 signature on one machine. [REQUIREMENTS.md](REQUIREMENTS.md) lists what the commands need, and [build-pdfs.sh](build-pdfs.sh) rebuilds the papers.
