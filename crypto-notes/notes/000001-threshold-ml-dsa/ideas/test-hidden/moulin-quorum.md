# Moulin on a quorum

In majority Moulin a [batch](../../terms.md#batch), material for many attempts prepared before the message is known, is bound to one set of signers. If any of them falls silent after the message, the attempt halts and the remainder of the batch is lost. Its forms with [two](moulin-two-rounds.md) or [three](moulin-majority-three-rounds.md) rounds after the message aggravate this, since they add masked terms together and a sum cannot be formed without all of its terms. An honest majority supplies redundancy that can be put to use. A value shared at degree $`f`$ is determined by any $`2f + 1`$ consistent shares, regardless of which parties send them. The variant of majority Moulin described here extends that redundancy to the final round, where the response is released. The one-time keys that release the response lie on polynomials of degree $`2f`$, and the coordinator interpolates these polynomials from the replies of whatever parties answer. Signing proceeds over a chain of attempts even while some holders stay silent, send false values or have been cloned. For the binary, a forgery bound is proved with reductions to ML-DSA's lattice problems and ML-KEM. The design starts from [majority Moulin](moulin-majority.md) and [Frazil](frazil.md#signing-in-three-rounds).

A batch is kept by $`m`$ parties, called its *holders* ($`m_W`$ in the specification). A request requires a *quorum* of them, for example any 21 of 25, and $`T`$ of these must approve the message. An *attempt* is the use of one nonce with one challenge. A *move* is one command of the adversary, for instance a single call at an honest party; hash queries are counted separately. The signature distribution and the mechanism that computes it each get a [rung](../../terms.md#rung) on [the ranking of assumptions](../ground/assumptions.md), which grades distance from ML-DSA.

| | Moulin on a quorum |
|-|-|
| Setting | $`N \le 128`$ parties, the coordinator and $`f \lt \min(T, N/2)`$ of them corrupt, chosen ahead or during the run; any $`f + 1`$ stored shares give the key |
| Verifier and key | unmodified FIPS 204 ML-DSA-65 or -87; one key, generated and reshared with no dealer, proved for $`2^{59}`$ moves of the adversary, about $`2^{52}`$ signatures among 25, which is [short of a long-term key](#limits-of-the-proofs) |
| Signature distribution | rung 2, the MLWE and SelfTargetMSIS instances of ML-DSA-65 ([rung 2\*](../ground/assumptions.md#the-narrower-key-under-ml-dsa-87-rung-2) at ML-DSA-87); random oracles |
| Mechanism | rung 1: ML-KEM-768 (ML-KEM-1024 at ML-DSA-87) and SHA-3 |
| Rounds and bytes | 20 rounds for a batch; after the message a poll of approvers and three rounds for each request, 4.6 in all for a signature on a ready batch; 0.27 MB at 17 of 25 |
| After a false message or a silence | a request continues if a quorum of honest holders answers, and an honest coordinator identifies the senders of false shares where it decodes them (proved for static corruption); a batch, key generation or resharing aborts |
| State | a key share, [pair keys](../../terms.md#pair-key) each shared by two parties, and a KEM secret on disk, batches in memory, no counter; cloned or reset processes are tolerated up to a stated number of parties, resumed machines are not |

Lean proves the forgery bound for [the program that runs](../../machine/quorum-65) and for [its binaries](../methods/machine-code.md), relative to a processor model, within a single game covering key generation, resharing, batches, signing and clones. The proof treats [static corruption](../../proofs/moulin-quorum.md) with classical or quantum queries, and [adaptive corruption](../../proofs/moulin-quorum-adaptive.md) with classical queries. Lean also establishes what an honest coordinator's code outputs. A [specification](../../specs/moulin-quorum.md) and [benchmarks](../../benchmarks/designs/moulin-quorum.md) accompany the protocol.

## Chained Moulin

Starting from the batches of majority Moulin, we explain the chain on its [signing layer](../../specs/moulin-signing.md), with a single challenge per nonce, and assume a fixed set of $`T \ge 2f + 1`$ signers, all of whom respond. The round-reduction techniques come from [Moulin in two rounds](moulin-two-rounds.md) and Frazil. In the batch, each commitment $`\mathbf{w}`$ is opened beforehand. Once the message is known, a shared random value called the *late coin* shifts the commitment to make the challenge fresh. Each request lists a few nonces (the specification calls the run of a request an online phase). The nonces make up a chain, which is opened as far as the first pass, the first attempt that passes the test. The nonces following the pass are *reclaimed* for a later request, in which the test receives fresh noise and a fresh mask.

Reclaiming holds down the cost of requests. Since a single attempt signs with probability [0.58](../../code/calc/moulin/majority-rate.py), three parallel attempts sign with probability 0.93 and spend 3.2 nonces per signature. A chain spends 1.7. Reclaiming is also the target of cloning. A party that has been cloned or reset loses track of which nonces it has spent, and any nonce answered in two requests exposes the key.

In majority Moulin, a [sealed layer](moulin-majority.md#limits) shields batches from clones. That layer encrypts every message under the [tags](../across/state.md) that all peers derive from the same transcript, each a MAC keyed by the pair key of sender and receiver, so that a message opens on a single view only. Two-round Moulin reclaims nonces but [drops this protection](moulin-two-rounds.md#limits). [Three-round Moulin](moulin-majority-three-rounds.md) retains the protection, while spending every nonce it lists. [Sealed Frazil](../../proofs/resets-seeds.md#8-frazil) achieves both with seeds. *Chained Moulin* achieves both with pair keys, through three rules. Every signer marks the nonces a request spends, the coin is sent in sealed form, and no value is sent until the previous one has been checked.

1. **List.** Every signer approves the message and rejects any request that lists a nonce already marked as spent. It marks the nonces as spent, together with a coin, masks and keys used for no other request, and for every peer it tags the request with a MAC under the pair key it shares with that peer, binding batch, sender and receiver. Its share of the coin is sent encrypted under its *seal key*, defined as the sum of the tags it expects to receive. Hence the coin opens only if every honest signer holds this request, and no echo round is needed.
2. **Mask.** Every signer verifies that the tagged coin shares are consistent, derives the challenges, and sends its shares of the masked test values $`v`$.
3. **Release.** Every signer checks these values in the same way and obtains from them a share of each accept bit $`b_j`$. Response shares are sent encrypted, each under a one-time key belonging to the signer that sends it. The keys themselves are sent [masked by a local product](../across/conditional-release.md#what-is-masked). Summing over all signers, with pads that cancel out, yields the key for place $`j`$ plus a hidden random multiple of $`1 - b_j + \sum_{i \lt j} b_i`$. The random factor is fresh for each key and each of its numbers, and the expression is zero only at the first pass.

When a signer is shown its own key for a place, it knows that the chain ended there. It reclaims only the nonces following that place and closes the request permanently.

Assume that one signer is [*good*](../across/state.md#opening-on-agreement), that is, honest and neither cloned nor reset. For every nonce it holds as free, this signer tags one request only. Because every other request lacks its tag, the coin stays sealed there and nothing further is sent. In the request that opens, every value is correct, having been checked, and clones do no more than repeat their messages. Chained Moulin thereby tolerates cloned processes at $`T - f - 1`$ parties, as many as majority Moulin.<sup>[Lean](../../proofs/moulin-quorum.md#10-chained-moulin)</sup>

The programs and these theorems are on [the lighter layer](moulin-lighter-layer.md), in packed batches of 32 nonces among $`2f + 3`$ parties or more. [On majority Moulin's own layer](../../specs/moulin-quorum.md#11-chained-moulin) the chain should also serve smaller committees and batches of four.<sup>sketch</sup>

Round 3 is its weak point. The sums require all signers, and a false term identifies nobody and can cost the rest of the batch.

## Release keys on polynomials of degree 2<i>f</i>

Each holder, at each place of the chain, is the *owner* of two secret numbers $`\alpha`$ and $`\zeta`$. The number $`\zeta`$ is its *reject key* and opens its message for the next place of the chain. Its *accept key*, $`\alpha + \zeta`$, opens its share of the response. The verdict $`b`$, 1 on a pass and 0 on a refusal, is shared on a polynomial $`b(X)`$ of degree $`f`$. The coordinator should learn the key that matches the verdict, $`\alpha b + \zeta`$, and no other key. This arrangement is an [accept label](../across/conditional-release.md#accept-labels).

The owner shares $`\alpha`$ on a polynomial $`A`$ of degree $`f`$ and $`\zeta`$ on a polynomial $`Z`$ of degree $`2f`$. Holder $`k`$ sends its share $`b(k)`$ and also the value $`A(k)\,b(k) + Z(k)`$, a point of the *release polynomial*

```math
F = A\,b + Z ,
```

of degree $`2f`$, with $`F(0) = \alpha b + \zeta`$. Any $`2f + 1`$ of its points determine it. Table 1 works modulo 11 with four holders and $`f = 1`$, for an owner holding $`\alpha = 5`$ and $`\zeta = 2`$.

| $`X`$ | 0 | 1 | 2 | 3 | 4 |
|-|-|-|-|-|-|
| $`b(X) = 3X`$, sent | 0 | 3 | 6 | 9 | 1 |
| $`A(X) = 5 + 2X`$, secret | 5 | 7 | 9 | 0 | 2 |
| $`Z(X) = 2 + 5X + 9X^2`$, secret | 2 | 5 | 4 | 10 | 1 |
| $`F(X)`$, sent | **2** | 4 | 3 | 10 | 3 |

**Table 1.** A refusal among four holders, modulo 11. The points that are sent fix $`b(0)`$ and $`F(0)`$, so the reject key 2 comes out, whichever holder is silent.

The accept key, 7, stays hidden. A corrupt holder at $`X = 2`$ knows one point of $`A`$, and a line through one point is unconstrained at 0. If $`A`$ is replaced by $`A + D`$, for any line $`D`$ with $`D(2) = 0`$, and $`Z`$ by $`Z - D\,b`$, then $`F`$ and the corrupt holder's points do not change but $`\alpha`$ does. The argument is the same for $`f`$ corrupt holders, with $`A`$ of degree $`f`$ and $`Z`$ and $`F`$ of degree $`2f`$.

**Generation with no dealer.** Such polynomials can be [prepared in advance](../chain/freshet.md#extension-to-a-long-term-key), or derived from [a seed for each set of <i>f</i> parties](../chain/frazil-votes.md#lock-polynomials-from-seeds), an option that works for up to around 25 parties. Pair keys are enough. The owner and holder $`k`$ derive two *pair values*, $`a_k`$ and $`z_k`$, from the stream of their pair key. The owner interpolates $`A`$ through $`\alpha`$ and the first $`f`$ values $`a_k`$, and $`Z`$ through $`\zeta`$ and the first $`2f`$ values $`z_k`$. It publishes *corrections* $`A(k) - a_k`$ and $`Z(k) - z_k`$ for the other holders. Holder $`k`$ sends the *term* $`a_k b(k) + z_k`$. The share $`b(k)`$ is public, so the coordinator adds the corrections itself. Say holder 4 in Table 1 derives $`a_4 = 6`$ and $`z_4 = 0`$. Its term is 6 and its corrections are 7 and 1, and $`6 + 7 \cdot 1 + 1 = 14`$, which modulo 11 is the point 3. Terms and corrections go out in the same round.

Each pair key of the owner contributes two further values, one to $`\alpha`$ and one to $`\zeta`$, and these numbers are the sums of the contributions. This way a batch prepares no key and a holder stores none. No value here is reused across batches, requests, places or owners, because pair values used with two different shares disclose $`\alpha`$. In practice a key is made of ten such numbers of 34 bits, so the construction runs ten times in parallel.

**The chain.** Each holder is an owner at all places of the request. Its message for a place, encrypted under its reject key for the previous place, contains its share of the verdict, its terms for all other owners, its corrections and its point of $`F`$. The coordinator decodes the verdict of the first place, then the keys matching it, and with these it opens the responses or the next place. It goes no further than the first pass. Messages after that are never decrypted, and each later key also includes the reject key that was never opened.

**The lighter layer.** The program is built on [the lighter layer](moulin-lighter-layer.md), whose nonce and test cost less. On that layer a request has up to three nonces, each used with two challenges of which at most one is answered. The verdict is 1 if the first challenge is answered, −1 if the second is, and 0 if neither is. The same polynomial then releases one of three keys. Chained Moulin handles two challenges with [weights in its sum](../../specs/moulin-quorum.md#11-chained-moulin).

**False shares.** Shares of the coin, the test values, the verdicts and the response are evaluations of polynomials of degree $`f`$. Once $`2f + 1`$ of them agree, the coordinator decodes them, and this identifies the senders of the others. (The response is reconstructed from $`f + 1`$ shares, and goes to decoding only when these give no signature.) The release polynomial lacks this redundancy. Correcting $`e`$ false points at degree $`2f`$ needs $`2f + 1 + 2e`$ points, and with 25 holders and $`f = 8`$ at most four can be corrected.

A false key is caught, however, because a true one decrypts a header of zeros. If decoding finds no true key, the coordinator asks the owner, who knows each $`a_k`$ and $`z_k`$, which terms are true, and interpolates through $`2f`$ of these and the owner's point. Such a *check of terms* adds a round at each place that needs it. The owner answers once for all ten numbers of a term, as calls can be repeated. The check removes false terms without identifying a sender, since the liar may be at either end. A corrupt owner can keep its keys closed, and that amounts to staying silent.

## Quorums

The release now calls for $`2f + 1`$ true points, which may come from any holders. Rounds 2 and 3 ask for nothing further. In them a holder goes on if its own share and $`2f`$ tagged shares agree, because $`f + 1`$ of these are honest and determine the value. Only round 1 decides how many requests a nonce can be used in.

A quorum consists of $`n_{\rm q}`$ holders, $`T`$ of whom belong to the approvers designated in the request. An approver replies only once it has approved the message for this set. The request also picks out the holders whose tags seal the coin, and a holder turns the request down unless these make up a quorum. If they all reply, the coin opens immediately. If a tag is missing or false, the coordinator forwards to each holder the tags it received, and a holder gives out its seal key if the valid ones come from a quorum. This is the one case that calls for a fourth round.

Any two quorums out of $`m`$ holders have $`2n_{\rm q} - m`$ parties in common, and [one of these has to be good](../across/state.md#quorums), neither corrupt nor cloned. As $`m`$ is left to the coordinator, the committee settles the *overlap* $`n_\cap`$ once, at the same time as its key, and each batch works with

```math
n_{\rm q} = \max\big(N_0, \lceil (m + n_\cap)/2 \rceil\big), \qquad N_0 = \max(T, 2f + 1), \qquad f \lt n_\cap \le N_0 .
```

A bigger overlap copes with more clones and with fewer absences.

| Overlap $`n_\cap`$ | Quorum $`n_{\rm q}`$ | Silent or false in a list, $`m - n_{\rm q}`$ | Cloned or reset, $`n_\cap - f - 1`$ |
|-|-|-|-|
| 17 | 21 | 4 | 8 |
| 13 | 19 | 6 | 4 |
| 9 | 17 | 8 | 0 |

**Table 2.** The trade at 17 of 25 with $`f = 8`$ and all 25 as holders. Clones count over the life of the key, or within windows of [a trusted clock](../../proofs/moulin-quorum.md#the-clock) for the claim on forgery.

No row attains both completely, and [none can](../../proofs/lower-bounds/robust.md#2-when-does-stock-need-a-mark) unless there is a log or counter that clones cannot fork. These numbers coincide with those of [Gyre on an untrusted log](../../security/randomness-gyre-chain.md#security-under-the-rules), for which a matching attack demonstrates that they are tight. [Sealed Frazil and Yedoma](../across/state.md#with-one-good-signer) trade in the same way between sets named with the request. Here the set can shrink during a chain.

Holders outside the approving set reply but do not approve, as helpers do when [helped Moulin](moulin-helped.md) falls back. This lets $`T`$ go as low as $`f + 1`$, and a refusal does not amount to a veto.

## False tags and terms

One kind of false message still cannot be traced to its sender. A holder may report a tag or a term from a peer as false. As in majority Moulin, the two then [make up a pair](moulin-majority-identify.md#choosing-the-next-set) containing a cheater. This is proved for pairs that arise from a request, under the premises and bound of [the claims about liveness](#security) below.<sup>[Lean](../../machine/shared/quorum/lean/Coordinator/PairStmt.lean "Pairs, proved as Threshold.Moulin.Out.pairs in PairEnd.lean")</sup> Pair keys are not opened, and later batches drop one end of each pair. (When a tag on the share of the coin or on the test values is false, no pair results, and nothing is held up provided $`2f + 1`$ honest holders reply.)

This weakens identification. A party sending false tags or terms is identified once it appears in more than $`f`$ pairs and not before, because an honest party is paired with cheaters only, so it can belong to $`f`$ pairs but not to more.<sup>[Lean](../../machine/shared/quorum/lean/Coordinator/FCount.lean "Threshold.Count.pairs_name")</sup> Knowing nothing but pairs, a coordinator can lose [44 batches or more](../across/cheaters.md#verdicts-on-pairs) to eight cheaters out of 25, and the bound of 49 on failed signer sets that majority Moulin has does not apply here. [Fresh pair keys on every run](../chain/moulin-majority-ahead.md) bring such counts down with no long-lived key, but forfeit the protection against clones.

**An option left switched off.** A pair could be settled by a *dispute* that opens its key. The program provides [an entry for this](../../specs/moulin-quorum.md#8-option-a-dispute-on-a-tag), and in the games the adversary is allowed to call it. [A different design](moulin-majority-identify.md#tracing-after-the-commit-point-and-limitations) of this kind sets honest parties against one another, so each step here reads one complete string, and no state. That string, the *claim*, holds the two parties, a fingerprint of their key taken when the key was created, the input of the tag, and the tag as it was received. Each end checks the fingerprint and recomputes the tag from nothing but the claim and its key.

1. The accuser backs the claim only when the tag is false under its key. The backing takes the form of a *note*, a tag on the claim, made for each of the other parties. For a term, it also requires the ticket that its own check of terms produced.
2. The other parties declare whether their note is valid, and pass a note of their own to the accused only if it is. Denials from more than $`f`$ parties identify the accuser.
3. The accused discloses the pair key only when the tag is true under that key and the claim is backed, by the accuser's note or else by notes from $`f + 1`$ others.

Two honest ends hold the same key, so steps 1 and 3 never both pass, and no key is opened on a claim made in an honest party's name.<sup>[Lean](../../machine/shared/quorum/lean/Moulin/EndN.lean "Threshold.Moulin.heard")</sup> This is true up to an advantage against ML-KEM and small terms, for classical queries, with clones counted over the life of the key. An opened key convicts the accuser of a false accusation. A party that in fact sent a false tag is unable to answer, and is excluded as late without being identified. An honest party that is falsely accused can be excluded too, unless $`2f + 1`$ honest parties answer in time.

**Keys opened this way are long-lived,** which is [the known danger](../across/key-leaks.md#classes-of-key-loss) of this approach and the reason the option is disabled. The forgery game models disputes and leaves faults out. A fault in any step, or two builds that recompute a tag differently, can open the key of an honest pair, and with $`f`$ cheaters that is enough to recover [the signing key](../../proofs/moulin-quorum.md#4-keys-shares-and-disputes).<sup>[sketch](../../proofs/moulin-quorum.md#9-attacks-outside-the-premises)</sup> Nothing has to be approved before a step runs, and any step can be repeated. [Robust Frazil](frazil-robust.md#limits) opens pair keys too, on signed claims, and in that design a fault costs one party.

A corrupt coordinator is able to request any step, so the risk disappears only if each party's calling program refuses such requests. Our calling program never issues these calls, and our coordinator forms pairs. That leaves the adversary fewer moves than the games give it, so the bounds on forgery hold as stated. The same goes for the outcome of a request, which reads no dispute.

## Security

The adversary controls the network, the coordinator and $`f`$ parties in each committee. It picks the coins for every run, can clone processes between calls, and observes branches and memory addresses. The committees, and for the bound below also the corrupt parties, are fixed before execution begins. Starting on reused coins is treated as a clone. The only randomness assumed sound is the bytes from which a party first derives its keys, and a new party can join a sharing only if an honest party has stored that sharing.

A message is deemed signed once, in some set of $`N_0 = \max(T, 2f + 1)`$ parties, all the honest ones have answered a request for it, under one set of approvers that contains $`T`$ of them.

**Theorem.** Assume that every pair of quorums in a batch has a good party (honest, and neither cloned nor reset) in common, and that each key generation or resharing includes one. If the adversary makes at most $`2^{252}`$ classical hash queries and $`2^{59}`$ other moves, of which $`g`$ start or clone a key generation, then at ML-DSA-65<sup>[Lean](../../machine/shared/quorum/lean/Steps/End.lean "Threshold.Moulin.Free.secure")</sup>

```math
\Pr[\text{forgery}] \le 1.05\,\big(g\,(1.53\,\varepsilon + 2^{-195} + \sigma) + \varepsilon_{\rm K} + \delta\big) .
```

In this bound $`\varepsilon`$ is the sum of the MLWE and SelfTargetMSIS advantages, while $`\varepsilon_{\rm K}`$ is an advantage against multi-key ML-KEM. The signing layer loses the factor 1.53. The factor 1.05 comes from branch-free derivation of field elements from hashes. Guesses and collisions, batch checks and repeated ciphertexts are covered by $`\sigma`$ and $`\delta`$.

With $`2^{64}`$ queries, $`2^{40}`$ moves and a thousand KEM keys and key-generation starts, the terms besides the advantages total [about 2<sup>−182</sup>](../../proofs/moulin-quorum.md#8-concrete-bounds), assuming no ciphertext has probability greater than $`2^{-255}`$. Under quantum queries they are $`2^{-110}`$ and grow to 1 at roughly $`2^{124}`$ queries ($`2^{122}`$ when moves are at their cap). At ML-DSA-65 the search among challenges, which is part of the advantage against SelfTargetMSIS, binds first. It is priced at $`2^{-141}`$ for these counts and makes the classical bound trivial from $`2^{215}`$ queries; priced with no bound on depth, it ends the quantum bound by $`2^{107}`$ queries. Going from $`\varepsilon_{\rm K}`$ to IND-CCA loses a factor of $`2^{20}`$ at these counts. It also contributes $`2^{-144.7}`$ for decapsulation failures at ML-DSA-65, at the failure rate given in FIPS 203.<sup>[computed](../../code/calc/moulin/sponge-terms.py)</sup>

The theorem concerns the x86-64 and AArch64 binaries running in the processor model of [note 000015](../../../000015-processor-model/README.md). In the game the oracles answer hash calls, memory has the layout that the binary requires, and a call may take any number of steps. The trust assumptions are listed in [one file](../../proofs/machine-code.md). [Another](../../proofs/sponge.md) lets the binaries execute the sponge code they contain on a random permutation, which adds terms and needs an additional assumption about ML-KEM.

**Proof outline.** The batch is treated the same way as for majority Moulin. For a request together with its nonce chain, the argument depends on four facts, the first two about quorums.

1. *The coin opens only once there is a quorum,* and at that point the message is signed. Before that, the key sealing each honest share of the coin contains a tag that has never been sent.
2. *At most one request opens the verdict on a nonce.* Any two quorums have a good holder in common, which means a free nonce enters no more than one request that opens. Reclaiming it requires a true accept key for an earlier place in that request, after which the request ends.

The remaining two are about values and keys.

3. *Every opened value is correct.* Hence clones send the same messages again, and the pair values underlying a term are used with a single share only.
4. *Keys not matching the verdict are uniform,* by the argument below Table 1. The data they encrypt is random until a hash query hits one of those keys.

This leaves an ideal signer revealing the shifts by the coin, the masked test values, the verdicts up to the first pass and a single response. The key is taken out of it by [the rejection theorem](../../proofs/moulin-lighter-layer.md), and when the coin opens, the simulator programs the hash.

**Liveness.** Within a request, the coordinator's decisions are also a program. Assume an honest coordinator. When every call is answered by a quorum of honest holders whose batches are ready, a request reaches its result in at most eight exchanges with them, regardless of what the other holders send. With 25 holders, that tolerates four corrupt or absent ones at a quorum of 21, and all eight at a quorum of 17. The result is the outcome of the test on the stored values, possibly a refusal.<sup>[Lean](../../machine/shared/quorum/lean/Coordinator/End.lean "Threshold.Moulin.Out.finishes")</sup> An honest party is never identified as a cheater by any request.<sup>[Lean](../../proofs/moulin-quorum.md#6-an-outcome-and-no-false-name)</sup>

The two claims hold in the same game. They assume static corruption, classical queries, ideal links and the good parties of the theorem above. They also assume inputs equal to the values in the holders' memory, no concurrent call on the batch, and half of the caps above both before and during the request. Per request, they can fail with probability bounded by ML-KEM and small terms. They do not cover identification by pairs, and the code that stores pairs has no proof. Following a key generation and a batch without cheaters, and except for rare events, no session is broken, and the holders agree on the request's values and answer it.<sup>[Lean](../../machine/quorum-65/lean/Coordinator/Proper.lean "Threshold.Moulin.Out.proper_play")</sup> We have not proved that batches complete when cheaters participate. The signing rate comes from measurement.

## Cost

Neither form minimises the bytes sent. They make up for it with a bound on forgery that holds for the binary, with clones and resharing in the game, and they need about 0.1 s of computation. The quorum form, in addition, has a proved outcome for a request with absent and false holders.

At 17 of 25, nine tenths of the bytes go to the batch, and the batch gives close to 20 signatures from 32 nonces. Before each request the coordinator polls the holders to find out who approves, and the figures include this round. Table 3 compares both forms, marked †, with close alternatives drawn from the main designs. Chained Moulin is the form [described earlier](#chained-moulin), where the signers all respond. Where a row contains *or*, it shows the two ends of the trade-off in Table 2.

| 17 of 25, eight corrupt | kB sent by a party; at 67 of 100 | Rounds | Work | Rungs of distribution; mechanism | Clones tolerated | Who answers after the message |
|-|-:|-:|-:|-|-|-|
| Moulin on a quorum† | 266; 205 | 4.6 | 0.07 s | 2; 1 | 8, or none | any 21, or any 17, as they come; 17 of them approve |
| Chained Moulin† | 232; 167 | 3.5 | 0.09 s | 2; 1 | 8 | the 17 of the batch |
| [Packed Moulin](moulin-packed.md) | 363; 187 | 9.6 | 0.06 s | 1; 1 | 8 | the 17 of the batch |
| [Frazil for large groups](../across/large-groups.md#frazil-for-large-groups) | 112; 57 | 5.3 | 0.07 s | 1; 1 | none | any 17, named with the message |
| [Pingo's default form](pingo.md) | 37 | 5.1 | 1.1 s | 3; 1 | 8 | the 17 of the pool |
| [Frazil, sealed](../../proofs/resets-seeds.md#8-frazil) | 24 | 3.2 | 22 s on AES | 1; 1 | 8, or none | a fixed 17, or any 17 named |
| [Graupel](graupel.md) | 20.5; 44 | 6 | 8.2 s | 1; 4b | 8 | the 17 of the batch |

**Table 3.** Bytes of the busiest party and processor time of a party, for a later signature at ML-DSA-65, when nobody cheats and a batch is ready. All 25 prepare, except for Pingo and Graupel, which need only their signers, and in the first row all 25 answer. The other rows come from [the tables of prices](../across/frontier-tables.md), and sealed Frazil's is the plain row plus 2.2 kB by count.

The costs in the † rows assume easier conditions. Those rows use ML-KEM-768 and [a shorter key lifetime](#limits-of-the-proofs), and they regard a resumed machine as corrupt, not as a clone.

Their figures are [measured](../../benchmarks/designs/moulin-quorum.md#what-is-counted) and then scaled to the number of signatures a batch gives across many runs.

**Designs with less traffic.** The last three rows handle the same number of clones and send between 20 and 37 kB, at the cost of seconds of computation. When protection against clones is dropped, Frazil for large groups sends less than half the bytes of the first row for similar computation, and [Frazil on fewer seeds](../across/large-groups.md#pseudorandom-secret-sharing-on-coverings) sends 33 kB in 3.2 rounds and less than 2 s on AES, for any 21 named. Frazil on seeds can also sign in 2.15 rounds, sending 47 to 65 kB. The quorum form sends a quarter less than packed Moulin at 17 of 25, a saving that comes entirely from the lighter layer, and it sends more at 67 of 100.

**Designs that exclude cheaters.** [Gyre](../test-opened/gyre.md), [robust packed signing](robust-packed.md) and [robust Graupel](graupel-robust.md) also accept responses as they come in and, beyond that, remove cheaters from their batches. [Robust Frazil for large groups](../across/large-robust.md) prepares even when holders are absent and identifies cheaters, at rung 1. Of these designs, only forms of Gyre are protected against clones. These and other alternatives are compared in [the benchmarks](../../benchmarks/designs/moulin-quorum.md#beside-other-designs).

The table leaves some costs out.

- **The first signature.** Because a batch on the lighter layer always holds 32 nonces, a first or single message on a quorum [costs 4.9 MB](../../benchmarks/designs/moulin-quorum.md#first-signatures-and-absent-parties), compared with about 1 MB for packed Moulin on a batch of four, 0.7 MB for Frazil for large groups, and less than 0.1 MB for Graupel and for plain Frazil in three rounds on all seeds. A holder stores 38 MB in memory for the life of the batch.<sup>[measured](../../benchmarks/designs/moulin-quorum.md#cost-of-a-later-signature)</sup>
- **Latency.** On a quorum, the coordinator shipped with the code sets up a batch only when a message arrives and finds none, which puts the mean at 5.7 rounds. Chained Moulin's coordinators start a new batch with each call, and a message in the queue [waits an extra round](../../benchmarks/designs/moulin-quorum.md#what-is-counted). Holders who fall silent after the poll, or who send false values, [can add rounds](../../benchmarks/designs/moulin-quorum.md#absent-and-false-holders).
- **Absence.** Parties that miss the batch use up the spare places that give packing its advantage, [which cannot be avoided](../../proofs/lower-bounds/robust.md#5-silence-limits-packing). When eight are absent the cost triples to [818 kB](../../benchmarks/designs/moulin-quorum.md#cost-of-a-later-signature) and all 17 must respond. [Robust Frazil](frazil-robust.md#cost), by comparison, sends 116 kB, with no protection against clones. Should the silent holders vary between requests, each request may consume all three of its nonces, which halves the yield.

For ML-DSA-87 with ML-KEM-1024, a signature on a quorum costs 0.31 MB,<sup>[measured, scaled](../../benchmarks/designs/moulin-quorum.md#cost-of-a-later-signature)</sup> and in groups of at most 25 parties [seed-based designs again send far less](../across/other-sets.md).

## Limits

### What exposes the key

- **Any $`f + 1`$ stored shares,** of any committee that ever held the key. One pair key of two honest parties also exposes it, given $`f`$ cheaters and a recording of the traffic. Short of the key, $`T - f`$ honest approvals are enough to sign a message.
- **Clones beyond the count of Table 2, or a whole machine.** The count is for processes. A machine that resumes from a snapshot also restores its approvals. These never expire, unlike those of majority Moulin, so such a machine counts as corrupt.
- **One fault,** as in majority Moulin. Here most failed steps of a request change nothing and can be called again, so only a cap in the calling program slows a search for faults.

Errors in the surrounding software can also expose the key. The games give each process correct inputs, and [rules](../../specs/moulin-quorum.md#12-duties) for callers, operators and users are meant to ensure them. No theorem shows that the rules suffice. Given that they do, other keys on the same machines and the rule for erasing old shares have [short proofs on paper](../../proofs/moulin-quorum.md#other-families-and-erasure). One cheater who fills $`f`$ further places of a committee unnoticed holds the key. A line that was left blank in the description of a committee holds an ML-KEM key that hides nothing. As in [majority Moulin](../../specs/moulin-majority.md#2-messages-keys-and-tests), a party starts no key generation or resharing in which it would encapsulate to such a key,<sup>[Lean](../../machine/quorum-65/lean/Moulin/Blank.lean "Threshold.Moulin.blank_refused")</sup> and the calling programs test for it too. A place counts as corrupt if anyone else can read under its key, which no test finds in general. In these rules [a test signature](../../specs/moulin-quorum.md#12-duties) replaces majority Moulin's signed record of a sharing, and users must refuse its message. The caller that comes with the code [implements part of the rules](../../specs/moulin-quorum.md#14-model-code-and-this-file), and only one of its builds links the proved binary.

### What stops signing

- **Only requests proceed despite silent parties.** A batch, key generation or resharing cannot finish without all of the parties that started it, so the design is not robust in the way Gyre or robust packed signing are. For a quorum of 21, five cheaters who stay silent stall all requests of a batch and remain unidentified, and the following batch must exclude them. The coordinator is free to spend nonces as it pleases, and a false key at a reclaim ends a holder's batch.
- **Several kinds of cheater escape identification:** those cheating in key generation and resharing, those sending false tags and terms in up to $`f`$ pairs each, and parties that [round their masks falsely](moulin-majority-identify.md) yet pass [the sampled audit](moulin-majority-identify.md#auditing-the-rounding).
- **Identification persuades the coordinator and no one else,** and the coordinator can exclude an honest party on the grounds that it is late. The code behind its links, timers, batch rounds and pair handling has not been proved, and no bound on failed batches applies to it.

### Limits of the proofs

Key lifetime is short and the security notion weak, while the assumptions sit further from ML-DSA than majority Moulin's do.

- **Key lifetime.** The $`2^{59}`$ moves translate into [about 2<sup>52</sup> signatures](../../proofs/moulin-quorum.md) among 25, while a long-term key ought to cover $`2^{60}`$ attempts. Refused and unapproved calls are included in this count, though no party records how many there are.
- **Assumptions.** The distribution of signatures relies on rung 2, and there is no reduction to an unmodified signer. As in majority Moulin's sealed games in Lean, the bound on the probability of one ciphertext is taken as a premise, one that its paper proof can do without. For ML-DSA-65 the links are built on ML-KEM-768 (majority Moulin uses ML-KEM-1024), and ML-KEM-768 [has no reserve](../../security/margins.md#reserves) for a hybrid over ciphertexts. For ML-DSA-87 it is ML-KEM-1024 that [caps the bound](../across/other-sets.md#security-level-of-the-preprocessing-mechanism).
- **Notion.** The bound above lets the approvers' answers come from different requests, which places it at [level 1](../../specs/definitions.md#forgery). There is an adaptive bound, for classical queries, in which [one request must bind these answers](../../proofs/moulin-quorum-adaptive.md#a-count-of-signatures), but approvals can still be pooled there unless the caller uses each approval for one request only. The proofs give a count of signatures by requests in place of strong unforgeability, based on an MSIS instance of rung 3 with an error bound close to $`q/4`$, for which we provide no estimate.

The bound also has tightness losses.

- **Counts.** The factor $`g`$ is a count of parties: 25 for one key generation among 25, or 1 in [a form counted by run](../../proofs/moulin-quorum.md#fewer-guesses-and-one-oracle). The step from many keys and ciphertexts to IND-CCA is lossy by a factor equal to their number.<sup>[Lean](../../machine/quorum-65/lean/MoulinBinary/CcaEnd.lean "Threshold.Moulin.On.secureCca")</sup>
- **Bad sessions.** Just one session in which no party is good renders the bound trivial for all keys in the game, and a party corrupted late is considered corrupt in all earlier sessions.
- **Running time.** The bounds leave out the running time of the reductions. Read literally, both the static and the adaptive solvers run in exponential time. [Our reading](../../proofs/moulin-quorum-adaptive.md#6-the-work-of-the-solvers) of the main classical solvers, in which tables are sampled as they are read and values are stored, puts a call at about four honest calls under static corruption and up to about 260 under adaptive corruption. These programs are not written out in any theorem.

Chained Moulin shares most of these limits. In [its theorems](../../proofs/moulin-quorum.md#10-chained-moulin), an approval names all the signers. They guarantee no outcome when cheaters are present and cover no more than $`2^{120}`$ queries. Priced as above, the search among challenges makes the quantum bound trivial sooner, from $`2^{107}`$ queries ($`2^{91}`$ at ML-DSA-44) for a thousand starts of key generation. The theorems are static, and the batch check's field is 80 bits smaller than majority Moulin's; [adaptive corruption](../../proofs/moulin-quorum-adaptive.md#8-chained-moulin) in large groups would require those bits.

The theorems all concern [programs built for them](../../machine/README.md). Public keys and signatures are those of FIPS 204 as it stands, but stored shares and messages do not match those of [the majority crate](../../code/moulin/majority), and shares cannot be moved from one program to another. Like that crate, the programs make $`\mathbf{z}`$ narrower than an unmodified signer does and leave all of $`\mathbf{t}`$ public.

## Credit

The selection of one of a party's two keys by a shared bit, through a product of shares, originates with [Damgård and Ishai, 2005](https://eprint.iacr.org/2005/262) (sections 3.3 and 3.4), who also show that decoding corrects false shares under such keys. [Goyal, Li, Ostrovsky and Song, 2025](https://eprint.iacr.org/2025/508) (section 2.1) chain such openings to lower the round count. The hiding argument under Table 1 is modelled on theirs. [Li and Song, 2026](https://eprint.iacr.org/2026/1296) (section 2.3) decode these openings in the presence of absent and false parties, in a setting with dealt labels. On the ML-DSA side, *Beskar* ([Kolby, Orlandi and Pawlak, 2026](https://eprint.iacr.org/2026/3023)) opens the keys of its response at degree $`2f`$ over three rounds, while *Triptych* ([Li et al., 2026](https://eprint.iacr.org/2026/3084)) achieves the same under a garbled label.

Using a message that opens only if all views agree in place of a round appears in [Ananth et al., 2019](https://eprint.iacr.org/2018/1078) (section 7), [Cohen, Garay and Zikas, 2020](https://eprint.iacr.org/2019/1183) (section 4) and [Damgård et al., 2021](https://eprint.iacr.org/2020/1254) (section 7.2). For hash-based keys, [Kelsey, Lang and Lucks, 2025](../../references.md#kll22) tolerate restored states at every signer except one. [Fadavi, Jao and Jaques, 2026](https://eprint.iacr.org/2026/2238) (section 8) keep the approval count separate from a larger binding quorum. The trade of our Table 2 is that of reliable broadcast with separate thresholds for safety and liveness ([Hirt, Kastrati and Liu-Zhang, 2020](../../references.md#hkl20); [Momose and Ren, 2021](https://eprint.iacr.org/2021/671), section 3).

[The proof file](../../proofs/moulin-quorum.md#credit) lists the sources for the corrections ([broadcast secret sharing](../../references.md#dly21)), the seal, the late coin and the disputes. Other sources are [Shoup, 2023](https://eprint.iacr.org/2023/1019) for the shift by the coin, [Zhang et al., 2021](https://eprint.iacr.org/2021/857) (Lemma 2) for the test for the first pass, [Momose, 2024](https://eprint.iacr.org/2024/1717), whose treatment of disputes [Bandarupalli et al., 2024](https://eprint.iacr.org/2024/1666) adopt (their section 2.2 and Appendix B), and [Patra, Choudhary and Rangan, 2009](https://eprint.iacr.org/2009/492) (section 2) for witnesses to tags. *ROAST* ([Ruffing et al., 2022](https://eprint.iacr.org/2022/550)) supplies the coordinator that is trusted only for progress.

## Files

- [Specification](../../specs/moulin-quorum.md)
- [Game and static theorems](../../proofs/moulin-quorum.md) and [adaptive corruption](../../proofs/moulin-quorum-adaptive.md)
- [The lighter layer](moulin-lighter-layer.md)
- [Proofs down to the binary](../methods/machine-code.md)
- [Code and Lean](../../machine/quorum-65)
- [Benchmarks](../../benchmarks/designs/moulin-quorum.md)
