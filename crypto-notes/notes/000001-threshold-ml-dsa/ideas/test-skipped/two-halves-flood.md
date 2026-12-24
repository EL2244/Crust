# Two halves with flooding: halves renewed each epoch

This page outlines a design in which one server and any $`T`$ of $`N`$ key holders produce an ML-DSA-65 signature between them, with one answer from each holder. Corrupting the server in one epoch cannot be combined with corrupting holders in another. The construction pairs [two halves](../test-split/two-halves.md) with [flooding](flooding.md).

## Idea

Under [two halves](../test-split/two-halves.md), the key $`\mathbf{s}_1`$ is divided into two short halves. One server, the *outsider*, stores one of them, and all the holders know the other. The halves are fixed for good. An attacker who reads the outsider one time and one holder one time learns the key, even when the two reads are far apart in time.

Fresh halves would stop this. The catch is that short halves [cannot be renewed indefinitely](../../proofs/refresh-short-shares.md), because each new pair is a noisy view of the key. The rejection test is the sole reason the halves must be short. [Flooding](flooding.md), used in Whiteout, drops that test, and its responses carry noise wide enough to mask the key. Signatures nonetheless leak slightly, which is why the key has a *cap*, a fixed number of signatures allowed over its lifetime that the parties enforce with counters. With the test gone, wide halves are allowed.

That freedom lets time be divided into *epochs*, fixed periods like a day or a month, with a new pair of wide halves for each epoch. An outsider half from one epoch cannot be paired with a holder half from another. The holders' long-term Shamir shares of the key are not renewed, and once a share has been read it stays compromised.

The model has one outsider and $`N \le 255`$ holders, any $`T`$ of whom sign. During an epoch the adversary may corrupt the outsider or some holders but not both, and over the life of the key it may corrupt up to $`T - 1`$ holders. Corruption is adaptive, and erasures are assumed. Verifiers run FIPS 204 ML-DSA-65 without modification, under one capped key.

## The halves for one epoch

The holders each hold a Shamir share of $`\mathbf{s}_1`$. At the start of an epoch, they agree on a fresh seed, known to all of them. The seed expands into a wide vector $`\mathbf{X}`$, its coefficients much larger than those of the key. Holder $`i`$ adds $`\mathbf{G}(i)`$ to its share and forwards the sum to the outsider. The polynomial $`\mathbf{G}`$ has degree $`T - 1`$ and satisfies $`\mathbf{G}(0) = \mathbf{X}`$. Its other coefficients are taken from disjoint portions of the seed's expansion. Below this degree, a corrupt outsider recovers $`\mathbf{s}_1`$ by combining these messages with $`T - 1`$ shares read in another epoch. Such messages are points on a polynomial equal to $`\mathbf{R} = \mathbf{s}_1 + \mathbf{X}`$ at zero, and any $`T`$ of them determine $`\mathbf{R}`$. The seed is encrypted only to keys that holders on the epoch's trusted list have signed, and a holder takes it only under the signature of a listed holder. A holder encrypts its point to a key that the listed outsider has signed. Each signed string names the epoch. Without these tests a corrupt outsider learns the seed, or $`T - 1`$ holders get one more share, and either gives $`\mathbf{s}_1`$. A holder gives one point in an epoch, and the outsider keeps one opening. A party runs each of these steps once in an epoch, and only if its process started before the epoch's set-up opened. During this epoch:

- the outsider's half is $`\mathbf{R}`$;
- the holders' half is $`-\mathbf{X}`$, which each of them derives from the seed;
- adding the two gives $`\mathbf{s}_1`$.

If a key coefficient is 57, the holders' half could be $`15{,}204`$ and the outsider's $`-15{,}147`$, and each of these taken separately tells little about 57. In fact $`\mathbf{R}`$ is a response to the challenge 1 with nonce $`\mathbf{X}`$, so it leaks as a response does and is charged to the cap.

The outsider verifies the opened half the way it would verify a response. The holders send one more value, $`\mathbf{D} = \mathbf{A}\mathbf{X} + \mathbf{X}'`$, in which $`\mathbf{X}'`$ is a second vector from the seed expansion. The image reaches the outsider in slices under $`T`$ tags. One of those tags belongs to an honest holder, and that is enough for the outsider to read the true image. Each tag also covers its holder's point, and the outsider tests the tags first, since otherwise its verdicts would reveal bits of an honest share or of the key. The outsider then checks that $`\mathbf{R}`$ and $`\mathbf{t} + \mathbf{D} - \mathbf{A}\mathbf{R}`$ are both short. With honest inputs, the second of these is $`\mathbf{s}_2 + \mathbf{X}'`$. Honest values always pass. If a false $`\mathbf{R}'`$ passed too, the two pairs of short vectors would differ by a short nonzero vector in the kernel of $`[\mathbf{A} \mid \mathbf{I}]`$, which solves MSIS. So the outcome of the check says nothing about the key.

## Signing

Signing follows [two halves](../test-split/two-halves.md#protocol) and makes one attempt, pairing one nonce with one challenge. Part of the nonce comes from the outsider and part from the holders.

1. **Request.** The outsider draws a nonce $`\bar{\mathbf{y}}^O`$ and sends the message along with the image of that nonce, rounded to ten bits.
2. **Answer.** A holder responds to a message only if it approves that message for this epoch. Its nonce $`\bar{\mathbf{y}}^H`$ is derived from the seed and a hash of the request. Next it sums the two images, computes the challenge $`c`$ and debits its [counter](short-lived-keys.md#metering-the-leak-with-a-ledger). The payload is made up of $`c`$, a hint bit for every coefficient and $`\mathbf{y}^H - c\mathbf{X}`$. That last value is taken modulo a power of two larger than the range of $`\mathbf{y}^H + c\mathbf{s}_1`$, the value that the outsider recovers from it. A nonce is drawn again if a coefficient passes a fixed cut, which bounds this range. Without the cut, whether the value wraps is a test on $`c\mathbf{s}_1`$ with no noise. The longer-lived form, built on MLWE at Whiteout's widths, must use a larger modulus of this kind. As in two halves, the holder encrypts and disperses the payload. It then sends its slice, its share of the encryption key and a tag on a digest of all the slices and shares. The payload can be rebuilt from any $`T`$ slices.
3. **Finish.** From the replies of any $`T`$ distinct holders the outsider rebuilds the payload and the digest, and it goes on only if all $`T`$ tags pass. It adds $`c\mathbf{R}`$ to obtain $`\mathbf{y}^H + c\mathbf{s}_1`$, then adds its own nonce on top. It releases the result only if it verifies as a signature.

Corrupt holders can subtract $`\mathbf{y}^H`$ from a signature, and the remainder, $`c\mathbf{s}_1`$, is masked by the outsider's nonce. To a corrupt outsider, $`c\mathbf{s}_1`$ appears masked by the holders' nonce. Whichever side is corrupt, the nonce that continues to hide the key makes up half of the session's noise, and this share does not depend on $`T`$. An honest signer in Whiteout contributes only a fraction $`1/T`$.

## Counting signatures against the cap

The part of the key's cap that falls to an epoch is the epoch's *allowance*. While the outsider is honest, its count bounds the leak. It sends a request only if its counter has room for the largest charge of every open session and of the new one, and it finishes each session once, charging its counter before it adds its nonce. While the outsider is corrupted, the holders are all honest, and a session cannot run without $`T`$ of them. On this basis a holder may spend $`T/N`$ of the allowance, because the $`N`$ counters between them hold $`T`$ allowances and a session is charged to $`T`$ of them.

## Security

The argument below is a sketch. It aims at MLWE and SelfTargetMSIS at ML-DSA-65's parameters, in the classical random oracle model, or for a longer lifetime at MLWE at Whiteout's widths. The check of an opened half needs one more assumption, MSIS at half of ML-DSA-65's bound.

The first case is an adversary that declares at the start of each epoch which side it corrupts. Whichever side that is, a session shows $`c\mathbf{s}`$ under one hidden nonce, and the counters bound the number of such sessions across all epochs. These facts mean that all answers combined can be generated from [one noisy copy](short-lived-keys.md#the-responses-as-one-noisy-copy-of-the-key) of the key, and the part left hidden by that copy is an MLWE secret. At no point does the simulator need the shares. When the outsider is honest the points are sent encrypted, and a corrupt outsider sees them as points of a random polynomial through $`\mathbf{R}`$.

A change to the protocol is needed for one step. The outsider's image is part of the request, sent before any holder approves. The simulator must therefore program the hash for a session that may never be released, and a forgery on such a session is worthless to it. The change is a secret coin of the outsider that makes one session in 64 *idle*. An idle session outputs no signature, and the simulator does not program the hash in it. The outsider draws the coin, charges an idle session like any other, and does not show by its timing whether a session was idle or failed. An idle session thus appears the same as a failed one, so at least one forgery in about 64 is made where the hash is unprogrammed. This factor of 64 is lost in the reduction to SelfTargetMSIS.

In the second case the adversary may switch sides partway through an epoch. Here requests and replies are encrypted and authenticated. Both nonces go through the same drawing and rounding, so a signature leaves no trace of which side contributed which part. The simulator runs two nonces, one it knows and one hiding the key, and the known one goes to whichever side is corrupted. In the MLWE step this swapping of nonces loses nothing. In the SelfTargetMSIS step it loses a factor that increases with how often the outsider is corrupted. The argument treats this number as given, and no bound on it is enforced.

The forgery game treats a message as approved once $`T`$ holders, corrupt or honest, have approved it in one epoch. After that a corrupt outsider may obtain many signatures on it.

## Variant with a new key for each epoch

If verifiers hold the list of holders, every epoch can get a fresh key, an arrangement that [Nilas](nilas.md) also adopts. The outsider draws one part of the key and sends its image. The other part is derived from the seed and a hash of this offer, since otherwise the outsider could choose the key. $`T`$ holders then certify the sum. This variant opens nothing, and no cap is shared between keys. A counter dies with its process and has no need of a clock, although a clock still marks the end of the epoch.

The more keys there are, the larger the security loss. In a sketch, the reduction guesses the honest side and its key, and so loses twice the larger of two counts: offers made by honest outsiders, and keys certified by honest holders. A corrupt outsider is free to show every holder a different proposal. If each party runs each step once, an epoch's count can then go as high as $`N`$ keys. A further condition of the argument is that fewer than $`T`$ of the holders' keys on the verifiers' list are ever corrupted.

A verifier that accepts two signatures makes a simpler method possible, from [Nicolosi et al.](../../references.md#two-schnorr) (section 2). The two sides sign under two standard keys, one each. The outsider signs once it holds $`T`$ tags and not before, and the holders send their signature in encrypted slices, as they send a payload. Nothing has to be counted. Unlike this method, which produces two signatures, the variant above produces one.

## Comparison

The test is also absent from [Nilas](nilas.md), a main design that strikes a different balance. Nilas makes a fresh key for exactly $`T`$ signers and does its counting in memory, which obliges verifiers to track a member list. The present design holds to one capped key under the unmodified verifier and allows any $`T`$ of $`N`$ to answer. The downside is that the outsider must be honest in every epoch in which holders are corrupted. In addition, the outsider and one holder of the same epoch can form the key between them.

Set beside Whiteout, this design with its one server sends fewer bytes and uses one round fewer, because each holder answers once. Its lifetime is no longer than that of Whiteout with all $`N`$ holders present in every session. Shortening the epochs is paid for in bytes and in lifetime. If the same fixed set signs every time, or the request goes to all holders, just $`T/N`$ of the allowance gets used. Whatever allowance is left when an epoch ends is forfeited. [Flurry](flurry.md) is one more design without the test. It copes with any $`T`$ and assumes no trusted party.

Three sketched alternatives change these terms:

- [Two gated servers](../test-split/two-halves-wider.md) is a form of two halves that puts a second server beside the outsider. It can also recover from corruption if they flood and renew the halves modulo $`q`$. Its weaknesses are that the two servers jointly hold the key and that each epoch also needs new keys for approvals.
- The outsider need not store a half at all. Even then, it gets the key with the help of one holder.
- With [threshold Raccoon's](../published/published-own-verifier.md#noise-flooding-in-threshold-raccoon) dedicated verifier there is room for $`2^{60}`$ signatures, which removes the need for counting. There, [Thimza](../../references.md#thimza) signs with no outsider involved.

## Limitations

- The outsider, combined with one holder of the same epoch, holds the key.
- The Shamir shares are not refreshed, and no refresh protocol is specified. Because of this, reading $`T`$ holders at any points in the key's lifetime, however far apart, recovers the key. An adversary that corrupts a holder may also overwrite its share. Once this has happened at $`N - T + 1`$ holders, no epoch can start.
- Recovering from a corruption is impossible without new identity keys from outside. A corrupted side continues to be compromised until a trusted list names new identity keys for it, and old seeds, halves and keys must actually be erased. An honest holder that receives a false list surrenders its share. A clock that runs behind leaves its holder in an old epoch. There, a holder yet to hand over its point fares no better than one with a false list. This rules out letting the network set clocks.
- Nothing restores the allowance, and it is enforced by clocks. After a restart, a process takes no part for the rest of its epoch. Overspending results from a cloned or reset signer, or from a clock that runs backward. Each side can drain the other's allowance, as can the network. Receiver-specific tags and a one-time charge on every label stop replays, but dropped replies still reduce the lifetime to $`T/N`$.
- Losing an epoch is easy. Signing halts until the next epoch if the outsider restarts once or $`N - T + 1`$ holders restart. Just one cheater can split the holders over two seeds or send a false point, and nothing identifies it.
- If a fault occurs while $`\mathbf{R}`$ is being opened, a corrupt outsider that also reads $`T - 1`$ shares at another time can learn the key. Holders guard against this by computing their points twice.
- A dealer generates the key. A holder takes its share only from the dealer named for the group, and keeps one store for the group. A share from a second dealer is known to the adversary, and with $`T - 1`$ shares from another epoch a corrupt outsider then reads $`\mathbf{s}_1`$. If there is no dealer, the first outsider deals a part of the key. One proof must then show both facts: that this part is short, and that the dealt points carry it. This form is a sketch.

## Related work

The credits in [two halves](../test-split/two-halves.md#related-work) apply to this page in the same way. In threshold decryption, [Passelègue and Stehlé, 2024](https://eprint.iacr.org/2024/1984) have an uncorrupted server add the flooding noise. The [noise helper](flood-budget.md#a-helper-that-adds-noise) does the same in signing and tolerates more.

[Nicolosi et al., 2003](../../references.md#two-schnorr) and [intrusion-resilient signatures](../../references.md#ir02) share a setting: two shares refreshed from epoch to epoch, with one side corrupted at any given time, facing [a mobile adversary](../../references.md#oy91) with [new keys after a break-in](../../references.md#chh98). Nicolosi et al. (section 3.3) also fix the split at the first break-in, against an adversary that never sees the messages sent while both sides were honest, and leave the stronger adversary for later work. In the exchange of nonces above, such reads are allowed. Shares that are wider than the secret originate in proactive RSA, [MacKenzie and Reiter](../../references.md#mr01) for one, while [Hermine](../../references.md#hermine) refreshes short shares a bounded number of times. The coin that makes sessions idle comes from [tokens](../test-split/one-round.md#one-round-rime-with-and-without-a-stamp).

In section 1, [Zyskind et al., 2023](https://eprint.iacr.org/2023/832) state that resharing reverses a temporary breach of their outside party. [The warded signer](../test-split/warded-signer.md) also opens a fresh share to an outside party at every epoch. Under a long-term key, it survives the corruption of that party and of $`T - 1`$ holders for a few epochs. In its [enclave form](../published/published-stock.md#skipping-the-test-with-a-capped-key-lifetime), TALUS signs in one round under a cap, and the nonce is visible to the enclave.
