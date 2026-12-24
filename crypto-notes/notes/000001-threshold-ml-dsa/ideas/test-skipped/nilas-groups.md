# Nilas with overlapping groups under an honest majority

[Nilas](nilas.md) does without the rejection test and creates a fresh, short-lived key for exactly $`T`$ signers. Each signer keeps a *ledger* of what its responses have leaked so far, and the key is retired before that leakage builds up. Its proof needs only that one share of the key be unknown to the adversary. Since all the other signers may be corrupt, every signer transmits a complete commitment and a complete response.

What follows concerns the case in which at most $`f`$ of the $`T \le 32`$ signers are corrupt, with $`f`$ under half, 8 of 17, say. The straightforward option runs Nilas in rotation: just $`f + 1`$ signers, nine in the example, sign under any given key, and the set changes with each key. That saves half the average load and nothing beyond it.

More is saved by sorting the signers into overlapping *groups*, each with a common seed. A group stands in for one party of Nilas, as the committees in [committee signers](../test-split/committee-signers.md) do for the parties of Rime. The members of a group all know its part of the key, and that allows them to share out the job of sending it. In the case of 17 signers, 8 corrupt, groups of four leave each signer a quarter of each vector to send.

## Three signers

In the smallest case there are three signers, one of them corrupt, and each of the three pairs forms a group. A pair expands its common seed into a short *piece* of the key and a short piece of each nonce. The key is the sum of its three pieces, and each nonce the sum of its three. The piece of the other two signers is unknown to the corrupt one, and one hidden piece is all that the proof of Nilas calls for.

A pair's piece is known to both of its members, so they can split the sending of it between them. Polynomials in ML-DSA's ring have 256 coefficients, and with $`Y = X^{16}`$ each one splits into 16 small polynomials in $`Y`$, referred to below as *values*. There are 80 values in a response of five polynomials. Vectors are cut into rows of two values $`(v_0, v_1)`$. Within a row, signer $`p`$ contributes one value $`x_p`$, and the coordinator reconstructs the row as

```math
v_0 = x_0 + x_1 + x_2, \qquad v_1 = x_0 + Y x_1 + Y^2 x_2 .
```

To encode its piece, a pair uses only the unknowns that belong to its two members and sets the third to zero. Signers 0 and 1, say, solve $`x_0 + x_1 = v_0`$ and $`x_0 + Y x_1 = v_1`$ for every row of their piece, and signer 2 never touches it. Each signer sums the solutions from the two pairs it belongs to and sends the result, its *share*. By linearity, the coordinator decodes the sum of all three pieces. The load on each signer is one value in each row of two, half a vector.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/side-groups-dark.svg">
  <img src="../../figures/side-groups.svg" width="640" alt="Three signers and three pairs. Each pair knows one piece with two values in a row, and writes it as two entries in the columns of its members and a zero in the third. Each signer adds its column and sends one value. The coordinator reads two values from three. Signer 2 is corrupt and misses the piece of signers 0 and 1.">
</picture>

**Figure 1.** Three signers share out one row of a vector. The outlined pair of signers 0 and 1 holds the piece unknown to signer 2, who is corrupt.

The construction converts replicated shares into Shamir shares as [Cramer, Damgård and Ishai](../../references.md#pw-prss) do, and does so in [packed form](../test-hidden/moulin-packed.md), where one share carries several values. When groups have $`m`$ members, the same method leaves each member one $`m`$-th of a vector to send. Two properties make powers of $`Y`$ a good choice for ML-DSA:

- To solve the equations one divides by their differences, $`Y - 1`$ among them. With up to 32 signers these are units modulo any odd number, so nothing forces a response to be sent modulo $`q`$. It goes instead modulo an odd $`P`$ of 16 bits, just wide enough for $`\mathbf{z}`$, a vector that in this design stays well within the verifier's bound.
- Decoding multiplies by these powers, and all that does is rotate coefficients. This lets a signer round its share of the commitment $`\mathbf{w}`$ to ten bits, and the rounding errors accumulate as they do in Nilas.

The shares need no mask. They reveal nothing beyond each group's commitment and response, and Nilas reveals those anyway.

## Number of groups

With three signers, every possible corrupt signer is excluded from one pair. For example, signer 2 lies outside the pair of signers 0 and 1. More generally, the family of groups must have the same property for every possible corrupt set. Whichever $`f`$ signers are chosen, some group must contain none of them, and that group's piece is the one that stays hidden.

A family's cost is measured by its number $`n`$ of groups, since the noise of every group adds up in the signature while only one group hides the key. Since a group of $`m`$ members excludes $`T - m`$ signers, the least $`n`$ is a *covering number*: the least number of sets of $`T - m`$ signers that together cover every set of $`f`$.

For 17 signers with 8 corrupt, the [La Jolla tables](../../references.md#ljcr), last updated in April 2026, list upper bounds of 20, 42, 122 and 282 for $`m = 3`$ to 6. [Our family](../../code/calc/variants/_groups.py), whose covering property [a toy](../../code/calc/variants/groups_toy.py) checks, consists of 44 groups of four, two more than the tabulated count. Each signer belongs to between 7 and 16 of them. Key lifetimes also get shorter as the number of groups grows.

## Binding each nonce to one challenge

Two further problems need solving. Because the members of a group hold one nonce, they must answer the same challenge. If their nonce were used with two challenges, the difference would reveal the group's piece. In addition, a group cannot speak for the signers outside it, yet a signature should show that every honest signer approved. A single mechanism, named here a *lock*, solves both.

The setup is as follows. Each party on the list has an identity key, which is a standard ML-DSA-65 key, and an ML-KEM-1024 key. From these keys every two parties derive a *pair key*, a single time for the whole list. One of the two encapsulates only after the other has signed the list and its own place on it, and signs the ciphertext together with the list and both places; the other accepts no ciphertext without this signature. An identity key signs nothing else under the contexts of these messages and of the vouches below. Next, $`f + 1`$ signers are appointed *witnesses*, chosen so that every group contains one. Each witness keeps a hash chain with one 64-byte *link* per nonce. Hashing a link gives the previous one, and the end of the chain is hashed into the key's name. This lets any signer check a link by hashing it back to that end.

A *request* names a message and the sum of all signers' shares of $`\mathbf{w}`$. To bind a request, a signer hashes it under its pair key with each witness into a 32-byte *part* for that witness, then sends the parts. A witness computes every part addressed to it and sends its link under a pad keyed by their xor. As a result, an honest witness's link opens only if every honest signer bound the same message and sum. No signer answers until every witness's link has passed its check. This holds each group to one challenge per nonce. It also means that a completed signature shows that every honest signer approved.

The links do a second job. In Nilas each signer's commitment stays hidden under a digest and a pad until it is opened, so that no party can choose a commitment to target a challenge. Here the links hash to a short public vector $`\pmb{\delta}`$. Every party signs with $`\mathbf{w} + \mathbf{A}\pmb{\delta}`$ in place of $`\mathbf{w}`$, and the coordinator adds $`\pmb{\delta}`$ to $`\mathbf{z}`$. The commitment that is hashed stays unknown until the last link opens. The shares of $`\mathbf{w}`$ can therefore be sent beforehand and in the clear. The same after-the-fact shift of the commitment is used in [two-round Moulin](../test-hidden/moulin-two-rounds.md#public-commitment-with-a-random-shift).

Signing proceeds in four steps, with two rounds after the message:

1. Key generation, beforehand. Each group has one member, its *leader*, who draws the seed and sends it to the others encrypted under pair keys, with a pad whose label identifies the group. If the label did not identify the group, a leader of two groups would pad both seeds identically for a member the groups share. A handful of corrupt parties would then learn every seed of the family and, through them, the key. The leader also publishes a digest of the seed, which the key's name covers, and each member aborts unless its seed matches. Pieces are expanded from the seed together with the key's name, which each new run of a signer changes. Otherwise seeds and links replayed to new runs of a member draw exact equations in its piece, and four replays give a forgery. All signers commit to their shares of $`\mathbf{t}`$ under a digest and a pad, as in Nilas, and open them along with a lock on the digests and the sum. With no pad, the coordinator sends a sum that cancels the shares, and forges.<sup>[measured on a toy](../../code/calc/variants/groups_toy.py)</sup> Once the openings and links have passed, and each witness has found its own link, as it sent it, among them, the witnesses vouch for the key with standard signatures under their identity keys. A verifier holds the list with its groups, leaders, witnesses and widths and the digest of its KEM keys. The key's name and each vouch cover a hash of all these, and no request chooses them. The verifier checks the $`f + 1`$ signatures once for a given key, and from then on one signature with each message. It further checks that the signed statement lists exactly $`T`$ signers, each at a distinct position, and it disregards any signature not from a witness. Skipping these checks would let one corrupt party, entered at every witness's position, vouch for any key. A signer that is not a witness can be led to finish a false key, so a signer too takes a key as the group's only from vouches that pass these checks.
2. Commitment, in advance. Each signer sends its rounded share of $`\mathbf{w}`$ for nonce number $`j`$.
3. Reveal. Upon approval, each signer binds $`j`$ to the message and the sum a single time and sends the parts. Each witness adds its link under its pad.
4. Response. Each signer checks the links, forms the challenge $`c`$, charges its [ledger](short-lived-keys.md#metering-the-leak-with-a-ledger) and sends its share of $`\mathbf{z}`$. It sends nothing if the charge would pass the budget, with each lower number that it has not answered counted at the worst case.

Every earlier link can be computed from a given link. A coordinator could then obtain link $`j`$ from link $`j + 1`$ without any parts for $`j`$. For this reason a signer reveals only a number above the last one it revealed, a Reveal cancels any earlier request, and sessions under one key run one after another. Without the first rule, two members of a group can be led to answer two messages on number $`j`$.

## Security

The argument is a sketch, patterned on [the proof for Nilas](../../proofs/nilas.md). The reduction guesses the seed of a group none of whose members is ever corrupted; the covering property guarantees its existence. Every other seed is left at its true value, so whenever a signer is corrupted, its history is true; this is the source of the argument's tolerance for [adaptive corruption](../across/adaptive.md). In the reduction, the guessed group behaves as one Nilas signer:

- its witness vouches that every member opened a common key containing the group's piece;
- the links in the witness hold the members to one challenge per nonce;
- each member's ledger records every earlier nonce as answered or at the worst case, so its own test against the budget bounds what the group leaks.

The sketch points to a bound that takes that of Nilas and adds a term for forging identity keys and a term for ML-KEM. Its MLWE and SelfTargetMSIS terms, evaluated at ML-DSA-65's parameters, carry a factor equal to the number of seeds ever drawn. A key here draws 44 seeds (Nilas draws 17 shares) and has a shorter lifetime. The net effect, for an equal number of messages, is a weaker bound than Nilas's: the count of seeds costs $`\log_2(44/17) \approx 1.4`$ bits, and the shorter lifetime adds to that. Queries to the random oracle are classical only, and the coins of the KEM and of the identity signatures are assumed to stay secret when a party is corrupted.

## Limitations

The design trades corruption tolerance and robustness for lower traffic. It improves on Nilas in rotation, and on a list of $`f + 1`$ standard signatures in rotation, only if signers are reliably online.

The corruption threshold is $`f`$ parties, counted over the whole list from which signer sets are chosen, not all but one. Each group has a witness, so the $`f + 1`$ witnesses together hold every seed; at 17 signers this form tolerates 8 corruptions and Nilas 16. Any $`f + 1`$ stolen identity keys can vouch for any key, and so no holder may fill two places on the list.

The key ends at the first crash, and one cheater can make every session fail without being detected. Mixing many pieces into each share forfeits the per-response check of Nilas and with it the bound on progress, and an abort gives no indication of who cheated. A loss holds a message back five rounds; Nilas holds it back three. Outages eat into the gain or wipe it out: Nilas in rotation loses fewer keys, and a list in rotation loses nothing in an outage, though its verifier reads nine signatures per message.

Keys are short-lived. A key ends after a few dropped sessions, and each new key brings $`f + 1`$ signatures vouching for it, which the verifier has to check.

Pair keys have long lives. A stolen disk opens its owner's seeds under every key on the list, past and future.<sup>[measured on a toy](../../code/calc/variants/groups_toy.py)</sup> This exposure lasts until the pairs are renewed on a new list with new KEM keys and the old keys are erased. That place on the list also needs a new identity key after a theft. One read of a signer's memory counts as a corruption too.

A party that is cloned or reset reveals exact equations in the pieces of its groups, and so counts as a corrupt signer. If only one of its groups is hidden, the piece of that group falls out of a few such repetitions, four in our runs.<sup>[measured on a toy](../../code/calc/variants/groups_toy.py)</sup> Also counted as corrupt is a random source that repeats at a new key. Faults are out of scope for the security argument, and they build up to a piece if a commitment is recomputed at each request.<sup>[measured on a toy](../../code/calc/variants/groups_toy.py)</sup>

Families quickly become large. When $`f`$ is near $`T/2`$, families of groups of size $`m`$ must contain something like $`2^m`$ groups, if not more, and the La Jolla tables end at $`f = 8`$.

## Related work

Simulating one party with a set of parties is [player emulation](../../references.md#player-emulation). [Micali and Sidney](../../references.md#ms95) are the source of seeds on the complements of a covering. [Benhamouda et al.](../../references.md#gprss) (section 3) construct packed sharings of random values from coverings. Our sharings carry short values and keep no randomness. Short noise drawn from replicated seeds originates with [Bendlin and Damgård](../../references.md#bd10), and [Arctic](../../references.md#arctic) takes its nonces from such seeds.

[SPRINT](../../references.md#sprint) and [Escudero et al.](../../references.md#eksv26) pack across signatures. This design instead packs the coefficients of one signature. [Albrecht and Lai, 2021](https://eprint.iacr.org/2021/202) evaluate sharings at powers of $`X`$, as [Benhamouda et al., 2014](../../references.md#bckln14) did before them. We work with these powers modulo odd numbers. Their differences are units there, and the division is exact.

[Gargos](../../references.md#gargos) and [Niot, Reichle and Takemure, 2025](https://eprint.iacr.org/2025/1941) both use openings under masks bound to the request. Shifting the commitment after it is sent is borrowed from [Shoup, 2023](https://eprint.iacr.org/2023/1019), which in turn draws on the ECDSA technique of [Groth and Shoup](../../references.md#gs21-presig). Within this repository, [Freshet](../chain/freshet.md) is another design that packs the response, with dealt nonces.
