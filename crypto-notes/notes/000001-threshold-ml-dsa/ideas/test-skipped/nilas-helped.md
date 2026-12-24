# Helped Nilas

Helped Nilas, a variant of [Nilas](nilas.md), has holders of a short-lived key who approve no messages send part of what its $`T`$ signers would otherwise send, with $`T - 1`$ parties corrupt. Its group layout is that of [Nilas on groups](nilas-groups.md). Each message gets one signature for the verifier to check, and a FIPS 204 verifier, left unchanged, accepts it. Two rounds of signing follow the message, and three rounds before it make a new key, with all holders present. The scheme tolerates $`T - 1`$ [adaptive corruptions](../across/adaptive.md) in any mix of roles and a corrupt coordinator, without an honest majority.

## Background

In Nilas a fresh key is created for exactly $`T`$ signers. Having no rejection test, the scheme retires the key after a counted number of signatures. Each signature has every signer send a full commitment and a full response.

Nilas on groups splits the key in another way, into a sum of *pieces*. Every piece is held by a small group of parties with a common seed, from which each member derives the group's piece of the key and of each nonce. The arrangement of groups guarantees that, for any $`T - 1`$ parties, some group has no member among them. The piece of that group is hidden from them, and Nilas's proof goes through with one hidden piece. In that design, all holders of pieces approve.

## Signers and helpers

Frequently more parties are on hand than have to approve, and in a 13-of-25 setup twelve of them are left idle. Helped Nilas gives each holder one of two roles:

- a *signer* gives its approval to each message;
- a *helper* holds key pieces but approves nothing, and sends some of what the signers would send without it.

Under the layout, any $`T - 1`$ parties still miss one group, whichever roles they have.

## Commitments and the late shift

Helpers can contribute because of two properties of the group layout.

First, the commitments of a group are independent of the message. They can be made public and fixed before any message exists, so a helper is free to send them early and depart.

Second, the challenge is known to no party until each signer has approved. Every signer has a hash chain, and it approves by revealing the next *link* of that chain, 64 bytes. Hashed together, the links of all signers give a short public value that shifts the nonce, and the challenge is a function of that shift. [Nilas on groups](nilas-groups.md#binding-each-nonce-to-one-challenge) calls this the *late shift*. No one knows the challenge before the last honest link has been revealed. (Where each request names its signers, fixed witnesses keep the chains, and approvals unlock their links.) A *lock*, described below, is attached to each group as well and binds it to one request. Because of this, a helper that stays can answer for a message that it never sees: the lock fixes its answer, and the signers' links decide whether any challenge exists at all.

Three forms of the protocol result:

- *helpers ahead*: before any message, helpers send commitments and then leave;
- *fixed signers*: helpers remain, and the same $`T`$ parties always sign;
- *signers by request*: helpers remain, and each request names which $`T`$ parties sign.

## Helpers ahead of the message

An example at 3 of 5 has three signers S and two helpers H on a path, in the order S, H, S, H, S. Neighbours on the path form a *pair* with a seed they share, making four pair seeds. A fifth seed, and with it a fifth piece, is common to the three signers.

With two parties corrupt, three are honest. If two of the honest ones are neighbours, their pair piece stays hidden. Otherwise the honest three are the three signers, and their common piece stays hidden. Whichever happens, one piece has no corrupt holder.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/side-helped-path-dark.svg">
  <img src="../../figures/side-helped-path.svg" width="640" alt="Five holders stand on a path, signers at both ends and in the middle, helpers between them. Each pair of neighbours shares a piece, and the three signers share a fifth. Ahead of the message a helper sends one whole commitment for its two pieces and a signer a third of one. After the message only the signers send, each a whole response. If both helpers are corrupt the piece of the signers stays hidden, and in any other case a pair does.">
</picture>

Figure 1: the 3-of-5 path. Each dot is a piece, S marks a signer and H a helper, and the green line picks out a piece missed by two corrupt parties. The bars underneath give the fraction of a vector sent by each party.

Each nonce piece consists of two short parts, $`\mathbf{y}`$ and $`\mathbf{y}'`$, and its *image* is defined as $`\mathbf{A}\mathbf{y} + \mathbf{y}'`$. The commitment is the total of the images of all pieces and goes out before the message:

- Either member of a pair can compute the image of the pair's piece, and this leaves the sending to the helper. A helper sends one vector: the sum of its two pieces' images.
- The image of the signers' common piece is divided into thirds, with each signer taking one.

After the message, each piece needs a response, and one of the signers holding the piece, called its *speaker*, gives it. A signer speaks for two pieces at most, and sends the sum of its responses as one short vector. Altogether, then, a signer sends a third of a commitment before the message and one full response after it, while a helper sends nothing once the message is out.

The images need not be hidden, because the late shift keeps the challenge unknown. During key generation, every holder opens its share of the public vector $`\mathbf{t}`$. After that, a helper can send enough commitments to cover the key's full lifetime, erase its state and depart, never having seen a message. The layout need not be a path: any tree over the signers with a helper on each edge will do.

With keys of this lifetime, in a session that has no rejection test, and for proofs by [one noisy copy](short-lived-keys.md#the-responses-as-one-noisy-copy-of-the-key) at our widths, a count that we give as a sketch makes this nearly the least a signer can send. If $`T - 1`$ signers are corrupt, the remaining signer must send a complete response. If every helper is corrupt (they number at most $`T - 1`$), the piece they miss is held by signers, who collectively must send one commitment. Four premises underlie this count:

- the holders of each nonce piece know it completely, with no MPC or encryption;
- the coordinator does not compute, from $`\mathbf{w}`$ and $`\mathbf{t}`$, parts of the response $`\mathbf{z}`$ that no party sent;
- no message, for instance a dealing of nonce pieces, comes before the ones that give the commitment;
- the images of nonce pieces are *spread*, in the sense that a little added noise makes them uniform modulo $`q`$, and we assume that ours are.

## Helpers that stay

Helpers that remain after the message can also share the response. A group's members then divide both its commitment and its response. Each sends a *packed* share, which on groups of four is a quarter of both vectors.

For this the groups must be larger than pairs. In the case of 13 of 25, the 25 holders are split into *blocks* of eight, eight and nine. Inside the blocks, 58 groups of four are arranged so that any five parties of one block include some group in full.<sup>[computed](../../code/calc/variants/nilas_helped_toy.py)</sup> However the thirteen honest holders are spread over the three blocks, one block receives at least five of them. That block must then contain a group with only honest members, one to which none of the twelve corrupt holders belongs.

Each group member, helper or not, now speaks for its piece. All members must answer the same challenge, and the challenge must not appear without approval. The group's lock guarantees both conditions:

- one member of each group is its *witness*, and the challenge cannot be obtained without the witness's link;
- the witness encrypts its link under a pad before sending it;
- the pad can be removed only given a 32-byte *part* from every other member of the group. Each part is a hash of the request and the member's *pair key*, which is a key shared by two parties through ML-KEM-1024.

This lock keeps the link closed until every member has seen the same request, and all members answer a common challenge. Every form of key generation, the one with helpers ahead among them, includes this lock. There a witness collects parts from all other members of its groups, helpers too, and checks its own link as it was received, not from memory. Otherwise, a helper opens first, and the signer is shown a sum that cancels its share of $`\mathbf{t}`$. The outcome is a forgery.<sup>[measured on a toy](../../code/calc/variants/nilas_helped_toy.py)</sup> A helper runs no test on the message digest $`\mu`$ and accepts it as the request presents it, while a signer forms $`\mu`$ itself from the key and the message that it approves. Approval can enter in either of two ways.

### Fixed signers

The signers are the $`T`$ witnesses. A signer sends its link only upon approving. Parts go from a party only to the witnesses of the groups it belongs to. Those groups are all in one block of eight or nine parties, which contains four or five witnesses. A party sends five parts at most, independent of how many parties hold the key.

### Signers by request

The request may name any $`T`$ parties from the list, and its hash takes in that set. Named parties that approve send a part to each witness. These parts add up to $`32T`$ bytes, and a lock opens only when they are present. A pad is keyed with the xor of its parts, one from each party, and that holds even for a member that is also a named signer: a part entered twice would cancel, letting members of one group answer two challenges on the same nonce. A signer selected like this need not hold a piece. Lacking one, it carries no secret of the key, only a record of the approvals it has given, which must outlast restarts because each approval may be used once only.

Requests are limited in four respects. First, the hash of the request must cover the set of signers. Otherwise the coordinator could tell every honest party that it is just a helper, and gather a signature that no party approved. Second, every party refuses a set that is not $`T`$ distinct places of the list, since a set of corrupt places alone gives such a signature too. Third, a holder sends parts only on the request that it has bound, and never as a signer without a piece. Otherwise it binds one request and sends parts on another, and two challenges meet one nonce. Fourth, with helpers ahead, a request must not pick who answers, or else two members of one group would answer two challenges on one nonce.<sup>[measured on a toy](../../code/calc/variants/nilas_helped_toy.py)</sup>

## Security

Every new key is certified by *vouches*: each of the $`T`$ witnesses signs the key with its identity key (an ML-DSA-65 key), under a context string in which that key signs nothing else. A verifier checks that the holders fill distinct places of the list and that all $`T`$ vouches pass, and it disregards a vouch from any other holder, since such a holder can be led to finish a false key. These checks and the other rules of [the four steps on groups](nilas-groups.md#binding-each-nonce-to-one-challenge) hold in all three forms. The reduction guesses the seed of a group whose members are never corrupted. That group then becomes the single run of Nilas's proof. The witness's vouch attests that all members opened the same key, the lock binds every speaker to one challenge, and the lock does not open without approval. On the path, a pair's speaker and its witness are the same party.

Denote by $`N_{\mathsf{id}}`$ the number of identity keys, by $`Q_{\mathsf{kem}}`$ the number of KEM keys times the largest number of ciphertexts sent to any one key, and by $`U_s`$ the total number of seeds ever drawn. The argument above is a sketch along Nilas's proof. For one signature it leads to a bound of the form

```math
\Pr[\text{forgery}] \le N_{\mathsf{id}}\ \mathsf{Adv}^{\mathsf{euf}} + Q_{\mathsf{kem}}\ \mathsf{Adv}^{\mathsf{cca}} + K\ U_s \left(\mathsf{Adv}^{\mathsf{mlwe}} + \mathsf{Adv}^{\mathsf{stmsis}}\right) + \varepsilon .
```

Here $`K`$ is the factor of [Theorem A on Nilas](../../proofs/nilas.md#3-theorems), read at the widths of this design. The lattice term depends on the hardness of MLWE and SelfTargetMSIS for the ML-DSA-65 parameter set, the very lattice problems of ML-DSA-65, in the classical random-oracle model. Pair keys depend on the standard ML-KEM-1024, and vouches on the standard ML-DSA-65. Because a key here draws more seeds than Nilas draws shares, and is used for fewer messages, the bound is weaker than Nilas's for the same number of messages.

### Which parties approved

Say that $`f' \le T - 1`$ of the parties are actually corrupt. For helpers ahead or fixed signers, at least $`T - f'`$ honest parties approved. Otherwise, the honest approvers and the corrupt parties would total at most $`T - 1`$. Some group would then contain none of them, and so its witness did not approve. The bound regards that case as a forgery. Outside that case, the honest approvers and the corrupt parties reach $`T`$ together, which is [level 1](../ground/definitions.md) of unforgeability and the guarantee that threshold BLS gives. With signers by request, a signature attests that all honest members of one named set of $`T`$ approved within one request, if no approval is spent twice. The coordinator chooses that set and the key, unless the application reads the request and checks them both.

## Certification under a root key

A verifier need not keep $`T`$ vouches for each key. It can hold [a root key](nilas-root.md) instead. The parties that approve for the root check the vouches, and the root signs the new key. Outside the X.509 format, the bounds add. One choice of root is [helped Moulin](../test-hidden/moulin-helped.md). It tolerates the same $`T - 1`$ corrupt parties out of $`2T - 1`$, and the combination inherits all its caps and premises. Where a machine holds shares in both schemes, a root that is secure only under static corruption makes the combination secure only under static corruption too. Whatever the model of corruption, one misled approver and $`T - 1`$ corrupt parties certify any key.

## Comparison

On the path, helpers shift bytes from signers to helpers but save none overall. Trimmed to the same short lifetimes and run with signer sets that take turns, [Nilas](nilas.md) sends no more on average.<sup>[estimated](../../code/calc/variants/nilas_helped_costs.py)</sup> Helpers leave a fixed set of signers with a light load. Packing, with helpers that stay, is the one thing that lowers the total.

The yardstick here is a simple list of $`T`$ standard signatures. A list whose signatures are in [compact](../ground/compact-signatures.md) form, each with a narrower nonce and fewer bytes, sends close to what a signer with helpers ahead sends, or less. On average it sends close to what the cheapest of the forms sends, or less. Such a list falls behind at two points. The first is the verifier, which reads one signature per message and not $`T`$. The second, at some settings, is the busiest party when helpers stay and answer, and there the compact list and helpers ahead come out close together. A rejection test improves none of these configurations at the same settings.<sup>[estimated](../../code/calc/variants/nilas_helped_costs.py)</sup>

Designs with a long-term key work in the same setting: [helped Moulin](../test-hidden/moulin-helped.md), [helped Gyre](../test-opened/gyre-helped.md), Frazil with few signers ([on seeds](../test-hidden/frazil.md#signing-with-f--1-signers) or [on pair keys](../across/large-few-signers.md)), and [Pingo with helpers ahead](../test-hidden/pingo-helpers-ahead.md), the last of them under static corruption. All of them send more per signature. Helped Nilas sends less, but its keys end, and new ones can be generated only with every holder present.

## Limitations

- Helpers count among the holders. Any $`T`$ parties, helpers included, that together meet all groups hold the key, and they can bypass any signer without a piece. Leaving does not change this for a helper, because its pair keys on disk open its seeds under each key of the list. No holder may fill two places, as any $`T`$ stolen identity keys certify any key.
- Keys have short lives, and replacements are costly. Under vouches, a few dropped sessions end a key. The coordinator can make helpers drop sessions with no approval. It can also end the key immediately by asking a helper that stays for the last number. If a tail bound on the challenges replaces the ledger, with a lower cap on the nonces of a key, a drop costs one session. No new key can be made without all holders, nor, under a root, without a run of the root. If fewer are online, the parties fall back on Nilas under its own list. Losing a holder that answers also ends a key, as does losing the coordinator's supply of commitments, and outages are therefore costly.
- One cheater spoils each session without being caught. A helper with false commitments does the same, even after it has left. Nilas's test of a response is lost, and the bound on progress goes with it. No cheater is identified.
- In the case of helpers ahead or fixed signers, an honest signer can be passed over if each group whose witness it is has a corrupt member. Its link is needed all the same, so it must also have approved another message, on this nonce or a later one, whose link hashes down to this one. Exchanging parts among the signers keeps this from happening, in return for up to $`32(T - 1)`$ more bytes per signer.
- [Copied memory](short-lived-keys.md#limitations-common-to-the-three-designs), a stolen disk and a repeated random source each count as a corrupt party. With signers by request, rolling back each speaker of a group with no corrupt party once, to the state before an answer, can result in a signature that nobody approved, as a later link opens the earlier number. A durable count must protect the answer as well. The model does not cover faults, and if a commitment is computed anew at each request, they add up to the key.
- Holding $`\mu`$, a helper that stays can test guesses of the message.
- The argument is limited to classical random-oracle queries.

## Related work

Having $`2T - 1`$ parties prepare and $`T`$ finish is the arrangement used by [Dalskov and Escudero](../../references.md#escudero-dalskov) for MPC, by [Damgård et al.](../../references.md#djnpo20) (section 3) for ECDSA, and by [TALUS](../../references.md#talus) (section 7.3) for ML-DSA under a capped key, one whose use is limited. TALUS binds each nonce to one quorum, and helpers there draw pieces of their own, as they do in [helped Whiteout](whiteout-helped.md). [Iceberg](../../references.md#gkpf26) derives key and nonces from replicated seeds, so that one quorum commits up front and another signs; like [Arctic](../../references.md#arctic), it keeps $`2T - 1`$ parties online.

[Finally!](../../references.md#finally) (section 3.2) partitions the pieces so that each has one speaker, and [Mithril](../../references.md#mithril) balances that partition. Seeds on the complements of a covering are due to [Micali and Sidney](../../references.md#ms95). Our blocks are the sums of coverings of Morley and van Rees (1990), in the presentation of [Gordon, Kuperberg and Patashnik, 1995](https://arxiv.org/abs/math/9502238) (section 5).

[Lindell's post](../../references.md#lindell19) describes parties whose sole task is to approve, each sending one message, and warns that an approval without key material does not bind. [Bellare, Tessaro and Zhu](../../references.md#btz22) (Theorem 3.1) reach level 1 by guessing a set that holds all who act on the forged message; in our case, guessing a seed already does this job. The late shift comes from [Shoup](../../references.md#shoup23), whose approach grew out of that of [Groth and Shoup](../../references.md#gs21-presig) for ECDSA.

Signers by request also appear in [Nilas on groups](nilas-groups.md), and [columns](columns.md) split only the response.
