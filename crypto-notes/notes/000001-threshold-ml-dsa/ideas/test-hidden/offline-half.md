# The offline half: sealed attempts with a dealer that does not hold the key

Below, the design of [sealed attempts with one number](sealed-scalar.md) is changed so that its offline dealer no longer learns the key, provided the dealer never colludes with a signer. The change applies the key split of [two halves](../test-split/two-halves.md). The same goal is harder to reach with a proof that does not program the hash, and the note says why.

In sealed attempts with one number, a dealer prepares signing attempts in advance and never comes online. An attempt pairs one nonce with one challenge. The dealer seals the attempts, and when a message arrives the *holders* open one over several steps. The $`N`$ parties are the holders, and signatures come from a named set of $`T`$ of them. Knowing every nonce, the dealer can read the key off a single signature. A second dealer fixes this weakness, even when $`T - 1`$ holders are corrupt, but the rounds double, and each of the two dealers fills a store twice as large.

Absent collusion between the dealer and any holder, the holders can fill the role of the second dealer. The key is split into two halves by the method of two halves. In that method an online outsider holds one half, while every holder knows one seed and the other half, which is short. Here the dealer holds one half and seals attempts for that half alone, while every holder knows the short *common half* and one *common seed*. The holders form a second dealer replicated $`N`$ times, one that works in the clear and keeps no store. The key is the sum of the two halves; on its own the dealer does not have it. This design is the *offline half*, so named because the dealer seals attempts only for its own half and stays offline.

The adversary may corrupt $`T - 1`$ holders, or it may corrupt the dealer, but it may not do both. Whichever it chooses, it may also control the coordinator and the public store of sealed material. The dealer and any holder between them have the key. Key generation is done once, by a trusted party that is not the dealer, draws both halves afresh for each key and then forgets them. Each party takes its channels to the other parties from its operator, never from the call. It checks that the holders listed for the key are distinct, that the dealer is not among them, that $`2 \le T \le N`$, and that the parameter set and the row of widths for the common nonce are among the fixed ones. In [the toy](../../code/calc/variants/offline_half_toy.py), reused seeds, a holder listed twice, a dealer among the holders or a row of the caller's choice each give the key, and a dealer that generates the key, or a caller that names the channels, forges.

## Local rejection on the common half

Two sealed dealers need both rejection tests to pass in the same attempt, and three rounds are lost to every failure. The common half is tested in another way. Every holder knows that half and can run the test locally, before sending anything.

To begin, the holders open the commitment the dealer made for the attempt. Next, from the common seed and the request, each holder derives a nonce for the common half, adds the commitment of that nonce to the dealer's commitment, computes the challenge, and runs textbook Gaussian rejection on the common half ([Lyubashevsky, 2012](../../references.md#lyu12)). A rejection makes the holder derive the next nonce and try again. Each such try is a *draw*. The draws, and the one where they stop, are the same at all holders. Rejected draws stay with the holder.

Draws exchange no messages, so a holder can run many of them, and a narrow common nonce becomes possible. The response adds the two nonces, and with the common nonce narrow, almost all of the room for noise is left to the dealer's nonce. At an average of eight draws the two parts of the common nonce have deviations of about 6,250 and 5,000, and [a toy at full size](../../code/calc/variants/offline_half_toy.py) signs with the dealer on the narrow parameter set.

## Signing

Signing proceeds in four steps. The dealer's own rejection test stays sealed until step 3, and a signature results only when a draw and the verdict both pass.

1. The dealer's commitment is opened. The request identifies the message, the attempt, the signer set and a digest of the sealed commitment, a digest that itself names the set. Otherwise a corrupt dealer could have two sets answer one attempt, so its nonce would meet two challenges and give the key. A holder approves the message under the public key, marks the attempt as used and sends its share of the 32-byte key that opens the commitment. It checks the opened commitment against the digest and only then runs the draws, on a hash of the whole request as it recorded it. With the message or the digest left out of that hash, a corrupt dealer beside restored holders has one nonce meet two challenges.
2. The scalar that the dealer's sealed test depends on is opened, in the same way as in sealed attempts with one number. The opening is made on the challenge of the first draw to pass. In the same step each holder sends one $`T`$-th of the hash $`\tilde{c}`$. The coordinator needs this hash and could compute it only with the common seed.
3. The verdict of the dealer's test is opened, as with one dealer. A holder takes steps 2 and 3 once each for an attempt, since a repeat of either opens an attempt whose test refuses.
4. The holders respond. Each sends two shares, a share of the dealer's response and a share of the common response. A pad made by the dealer covers the dealer's response. Each holder also sends one $`T`$-th of the lowest bits of $`\mathbf{w}_1`$, from which the hint is computed.

A corrupt dealer is held in check by three rules:

- Zero-sum masks blind the shares of the common response, so any $`T - 1`$ of the blinded shares are uniform. They are drawn from the common seed, the hash of the request and a digest of the common response, so each request has new ones. The threshold holds even when the dealer cheats.
- The signer set is named by the dealer, so a holder checks that the set is made up of $`T`$ distinct holders.
- A holder reads the public key, $`T`$, the modulus of the response, the row of widths for the common nonce and its position in the set from its stored state. It never takes them from a message.

None of the three is redundant. A dealer holding $`T - 1`$ responses comes away with a signature in either of two cases: the masks are omitted, or a holder reads $`T = 1`$ from the dealer's messages. And if the holders read from the dealer's message a row that has no nonce, the key equals the common response divided by $`c`$.

Against corrupt holders the dealer has a rule of its own. It serves only sets of exactly $`T`$ distinct holders, and it takes $`T`$ and the channels to the holders from its own record of the key, never from the call. Otherwise $`T - 1`$ corrupt holders collect all seeds of a set, which give the dealer's half and so the key.

## Security

We sketch the argument, which has the structure of the one for sealed attempts with one number. It assumes static corruption and a dealt key, with $`H`$ programmed and queried only classically. For the signature distribution it depends on MLWE and SelfTargetMSIS, the lattice problems that the proof of ML-DSA-65 uses.

Corrupt holders know the common half and all of the draws. In the dealer's half, one thing is new: a rule now picks the challenge $`c`$, setting it to the challenge of the first draw that passed. The request sets all draws before the dealer's commitment is opened, which lets a simulator sample every hash value at the outset. Those values determine $`c`$. From that point, the argument follows that of sealed attempts over Moulin's ideal signer.

A corrupt dealer is free to choose its commitment, but the digest binds that choice before any nonce is derived: each nonce is used with one challenge. Every draw the dealer sees has been accepted, and accepted draws are close to ideal draws that never read the key: accept with probability 1/8, then output a centred Gaussian. This case makes no use of the holders' records, so it holds even when holders are cloned or reset, as long as no holder's memory is ever read.

## Comparison with related designs

Relative to one sealed dealer, the offline half leaves the dealer unable to learn the key, and the bytes are nearly the same. A few hints are added because the common nonce is narrow. The drawback is the work done after the message: for each draw, candidate offsets are ranked to [steer away from the edges](open-commitment.md#public-offsets).

Compared with two sealed dealers, the offline half needs no second dealer to trust, and it doubles neither the rounds nor the store.

Two halves makes the same trust assumption as the offline half. In the offline half, though, the outsider is offline: the dealer sees no message and so cannot refuse one. On the other hand, two halves signs without state, works for any $`T`$ holders, holds up under adaptive corruption and keeps making progress after a lie.

The offline half and [Frazil for outside signers](outside-tables.md) differ in the kind of trust. In Frazil, $`M`$ helpers hold the key and must be online for each batch. No $`h`$ of them can learn the key, but any $`h + 1`$ together can (two of three; of 25, nine at $`h = 8`$ and 13 at $`h = 12`$), and the signature distribution depends on the standards themselves. The offline half keeps the dealer away, yet at any time the dealer and any one holder have the key between them, and the signature distribution depends on ML-DSA's lattice problems.

Two other designs trust an outsider differently. The provider of *[Trilithium](../published/published-stock.md)* holds neither key nor nonce, but it supports only two signers. The [warded signer](../test-split/warded-signer.md) survives its helper being broken even with $`T - 1`$ corrupt holders, according to a sketch that leaves two steps open.

## Proofs that do not program the hash

The argument above programs $`H`$. A black-box reduction that uses $`H`$ as given is a stronger kind of proof. Such a proof is possible for a dealer that may know the key, through [a hint check](sealed-gate.md). If the dealer does not know the key, some secret belonging to the holders must alter the dealer's nonce. Below is a list of the approaches we know. It is not a lower bound.

- Picking one of a few nonces fails, as the dealer can try them all.
- A short piece that is fixed before the message and adds over the integers. On a stock key (FIPS 204, unaltered), [no black-box reduction covers it without programming the hash](../walls/rung-one-costs.md#filling-the-box). This holds alike for boxes, Gaussians and other explicit product distributions.
- Two approaches are still unresolved: a piece from a coin or a second hash after the message, and a secret subset of more than about 2,560 dealt nonces, twice the length of the response. Below that size least squares over a box finds the subset ([a toy](../../code/calc/variants/offline_half_toy.py) does so at 2,400 and fails at 2,800). We have no signer for either approach.
- A piece whose sum with the dealer's nonce wraps around the modulus. Every form we can write down belongs to this kind. The carry, whether the sum wraps, depends on both values, and so some party must compute it. With one dealer that colludes with no one, seeds and dealt values can compute the carry, which is what [Nunatak by one dealer](../test-opened/nunatak-wider.md#one-dealer) does. That design is a sketch. Suppose there are two dealers, one of them corrupt together with $`T - 1`$ holders, and no further holder helps. The parties form two sides, and either may be the corrupt one. A nonce in additive shares, with each side missing all but a few bits, then [takes oblivious transfer](../walls/joint-nonces.md#oblivious-transfer-against-all-but-one-corruption).

## Limits

- Between them, the dealer and one holder have the key, even if the two are compromised years apart. In a larger group more machines hold the common half, and a holder that leaves the group still counts.
- A holder sends nothing until it has approved the message. A corrupt dealer knows its own pad, and to such a dealer the response shares thus already reveal the signature, whatever the verdict.
- Records must never roll back. A rollback has the effect of a corrupted dealer: one holder compromised later then gives the key. A record also must not start again. So a party takes a key, and a holder the name of a set, only once, and remembers both after it has left the key or ended the set. The dealer draws a fresh identifier for each set. A party tests its stored state against a digest before loading it and uses nothing from a state that fails. It takes a copy of a key's record only from its operator, and only if the key's description in it hashes to the value that the operator names. A new store has a new channel key, and no old seed is sent to it. The other [duties of sealed attempts](sealed-scalar.md#limitations) all continue to apply. A public store works for one signer set and is exhausted after that.
- The key is a sum of two halves, so the signature distribution hinges on ML-DSA's lattice problems, not merely on the standards. The key is not a stock key, and the signatures are distinguishable from a stock signer's.
- The holders of a request must all compute the draws by the same rule. Two holders that pick different challenges for the same nonce reveal the common half. To rule this out, the hash of each request includes the revision of all code and constants that a holder runs from the request to step 4, and before each step a holder tests that its record was written under its own revision. Two builds of the same revision must compute the same function, including how they rank offsets, test a draw against its bounds and cut streams into draws. The draws access secrets, and their timing must not reveal them.
- A corrupt dealer can ruin every attempt and can come away with several signatures on an approved message. The protocol identifies no cheater, and the argument does not treat faults.
- Without a trusted party, key generation would follow two halves and keep the dealer online for four rounds.

## Related work

The credits in [sealed attempts with one number](sealed-scalar.md#related-work) and [two halves](../test-split/two-halves.md#related-work) also hold here. [Beaver's commodity server](../../references.md#commodity-based) is a server that prepares material and then takes no further part. The model with a server that does not collude with the parties is that of [Kamara, Mohassel and Raykova](../../references.md#kmr11). [BIP 327](../../references.md#bip327) has a final signer hash the other's commitment into its nonce. In a proof that programs the hash, rejected draws call for a step devoted to them, which [Barbosa et al., 2023](../../references.md#barbosa23) and [Devevey et al., 2023](../../references.md#dfps23) study. Masks that cancel in the sum of responses are taken from [threshold Raccoon](../../references.md#raccoon-t), where pairwise seeds generate them. Ours are drawn from one common seed, which matches the model of [Feige, Kilian and Naor](../../references.md#fkn94).

Section 3.1 of [Boudgoust and Takahashi, 2023](https://eprint.iacr.org/2023/159) has a signer add its commitment to a fixed earlier one and redo its rejection without the others, on a challenge specific to that signer. The user of [Rückert's blind signature](../../references.md#ruckert10) reruns a test alone on one commitment. [Trees of commitments](../../references.md#aeb20) respond with the first nonce to pass. Our draws form a [choice among challenges](../test-split/stretching-local-rejection.md#private-choice-among-several-challenges). A holder need not prove this choice to the others, for each of them computes it from the request and the common seed.
