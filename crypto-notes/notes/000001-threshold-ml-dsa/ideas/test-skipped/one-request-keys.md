# Keys that answer one request

We describe here a way to sign in one round after the message with short-lived keys, each of which answers a single batch of messages. It builds on [one round after the message](../test-split/one-round.md) and on [Nilas](nilas.md).

In one-round signing after the message, the signers prepare everything they can in advance; once the messages are known, each sends a single reply. The coordinator's *request* names the messages and includes what the signers need to answer them. A proof that does not rewind must answer whichever request the adversary chooses. Since the adversary may hash many requests before choosing one, the reduction has to guess which it will be.

Under a key that answers many requests, these guesses multiply. The *gadget token* avoids this under a dealt key whose use is capped. Each signer's token includes extra public columns hiding a trapdoor, the gadget, which lets the simulator open the token to any request. These columns add [tens of kilobytes](../test-split/one-round.md#gadget-tokens-in-ml-dsa-65s-format) to every token.

The construction here instead uses a key that answers one request over its entire lifetime. With such a key, the reduction needs one guess and no gadget. Because that request may contain a thousand messages, the expense of generating and certifying the key is amortised over all of them.

## Construction

The short-lived key is a fresh [Nilas](nilas.md) key of the $`T`$ signers. It is generated before the batch and certified by a long-term root key, following [Nilas under a root key](nilas-root.md). A verifier checks two standard signatures: the root's signature on the key, and the key's signature on the message. The setting is $`T`$ of $`N \le 128`$, with $`T-1`$ signers and the coordinator statically corrupted, within what the root tolerates.

Because Nilas signs without the rejection test, every response reveals a small amount about the key. For this reason each signer keeps [a *ledger*](short-lived-keys.md), which sums the weights of the challenges that it answers at each of the 128 pairs of roots, and gives no response whose charge would pass the budget at one of them.

The key has $`J`$ *slots*, one per message in the batch. Each slot holds one nonce from every signer. Signing proceeds as follows.

1. Tokens, before the batch: each signer publishes one rounded commitment for every slot, in the clear, and does so once for a key. These are its tokens.
2. Request: the request names the messages and gives each slot's sum of commitments, which is not checked. Hashing the complete request assigns each slot a short public vector $`\mathbf{u}`$, and the slot's commitment is its sum plus the *shift* $`\mathbf{A}\mathbf{u}`$.
3. Answer: each signer first tests that every message and context is the one that its application approved for this key and slot. It forms the hash of the request, the shifts and the challenges itself, since a coordinator that supplied them could forge. It then answers all slots simultaneously, with no rejection test and within its ledger, and erases its share and nonces before the reply leaves.
4. Combination: the coordinator adds the responses and $`\mathbf{u}`$. A message whose attempt fails is passed to the next key.

One guess suffices because of the shift. The signature's hash is evaluated at the input $`\mu \Vert \mathbf{w}_1`$, which combines the message and the rounded commitment. Because the shift is derived from a hash of the full request, no hash input belonging to a request exists before that request is hashed.

## Simulation

The simulator proceeds in reverse. First, it selects the challenge $`c`$ and the honest signer's response $`\bar{\mathbf{z}}`$ at random. As that signer's commitment it publishes the value fixed by these two, $`\bar{\mathbf{A}}\bar{\mathbf{z}} - c\mathbf{t}^{(h)}`$; here $`\mathbf{t}^{(h)}`$ is the public share of that signer. The hash is programmed to $`c`$ afterwards, at the input of the request that the simulator guessed.

One further step is needed. In Nilas each nonce is multiplied by a monomial obtained from a hash. The challenge that the simulator fixed at the outset must be multiplied by that same monomial. The simulator sees to this by programming the stream SampleInBall reads. In all other respects the argument, which we give as a sketch, follows Nilas's, in the setting of static corruption and classical hash queries. From a forger the reduction builds an algorithm that breaks the MLWE or SelfTargetMSIS problem of ML-DSA-65, with a loss equal to that of Nilas multiplied by the number of requests the forger hashed.

## Security level

The reduction guesses the request whether or not there is a gadget. The two cases differ in which problem bears the loss that the guess causes.

- Where a gadget is used, the guess is made at the step hiding the trapdoor under the token's columns. The loss is borne by the MLWE instance of those columns, and designs can widen that instance.
- Without a gadget, as here, the guess is carried through to the end of the proof. SelfTargetMSIS bears its loss, and the verifier sets the size of that problem.

The security level of a proof is, in bits, the smallest ratio between an attacker's work and its success probability that the bound admits. An attacker that does more work also hashes more requests. Its work then appears twice in the bound, and that halves the level. In [gates](../../security/margins.md#five-cost-models), ML-DSA-65 is priced at 204 bits and a hash call at 18. The level is at most half of their sum, 111 bits, under NIST's 143 for category 1.

For SelfTargetMSIS this loss is genuine. Being public, the shift $`\mathbf{A}\mathbf{u}`$ can be removed again by an attacker. A [birthday search](../walls/rounds.md) among many requests then lets the attacker reuse the one honest response on a message that was never approved. For Schnorr, [Shoup, 2023](https://eprint.iacr.org/2023/1019) (section 2.5) removes a hashed public shift by the same means.

A secret column, one to a signer, blocks this search. The column is a further secret in the hands of each signer, and it does not vary from slot to slot. Its public image is fixed before any request comes in, and the request, hashed whole, also carries the sum of these images. Failing that, the search forges in spite of the column. In each slot the request is hashed, with the slot's number, to a factor that multiplies the column, in the manner of [two jointly secret nonces](../test-hidden/two-nonces.md). The target of the search must now also fix that factor, so the factor needs the 163 bits that it has there. The argument above never calls on the secrecy of the column, so the level it proves is still about half. Above that level, the only grounds for security with the column are [the known searches](../../proofs/lower-bounds/open-sessions.md#4-what-a-binding-factor-must-carry), and no reduction is known ([rung 4b](../ground/assumptions.md#the-rungs)).

## Costs and limitations

The design spares a round. After the message, signing needs one round and no gadget, and the traffic matches that of two rounds. Security level is where the design loses: under the same count, two-round Nilas keeps considerably more. Other limitations of the design:

- If the messages of a batch are all known together, one Merkle root can be signed for them, each message travelling with its path and the one signature on the root. That option is preferable in any setting where verifiers accept a path. Using one slot for each message makes sense only when each message must carry a standard signature.
- A batch never succeeds in part. One silent signer, or one refused message, spends the key, and no signature comes of it. The batch then waits on another certified key that has tokens ready. If signers could refuse some slots while answering others, the reduction would also have to guess which slot, if any, the forgery uses, a guess that brings in a further factor $`J + 1`$. The ledger would have to charge every slot in order, answered or refused. A cheater could also use this to void every slot, going unidentified and never falling silent, so a refused message would have to move over to a key in which the signers who refused it hold no share.
- The ledger limits the batch size, and slots that are not used are wasted. The root signs once per key, and when the batch is small, each message carries a large portion of that signature.
- The share and nonces are held nowhere but in memory and are erased before the answer leaves, or at a refusal: a second request uncovers the share. A host that cannot rule out a reset to an earlier state must also check and increase the count of Nilas when its signer opens its key share, publishes tokens and answers. Each time, the increase is the final step, taken after the reply is put together and before it goes out. If the increase came any earlier, one reset at the opening would leave a certified key with no honest share, and one at an answer would uncover the share. Any other end of the key, such as a refusal, an abort or its last date, [closes the count](../../proofs/resets-short-keys.md#9-the-hosts-count) from whatever value it holds, or a key that had ended would answer after one reset. No theorem stands behind these duties on the count.
- A verifier is unable to tell such a key from a Nilas key. A member list must therefore serve one form only, and a verifier gets the level of the weakest form among the lists it accepts. A key of this form refuses the signing steps of Nilas: separate sessions on its tokens would let a coalition [add responses up to a forgery](../../proofs/lower-bounds/open-sessions.md).

## Other approaches to one-round signing

A rewinding proof can answer requests under one key sequentially, with [one open session](../test-split/one-open-session.md) at a time. Instead of that ordering, the construction here certifies a key for each batch.

[ML-DSaaS](https://eprint.iacr.org/2026/814) signs under one key for up to six parties, in one round per attempt after the message arrives. The fresh salt is contributed by a client, or by a client and a relayer, so security assumes an honest party outside the signers.

## Prior work

The construction is patterned on the Schnorr protocol of [SPRINT](https://eprint.iacr.org/2023/427) (section 2.3, appendix G.3). That protocol hashes all messages and commitments of a batch into one public shift, which lets the reduction guess one query as opposed to one per message. Its simulator (appendix G.6) also draws challenges and responses up front. Its theorem applies to one batch only, a restriction stated by the authors (section 2.3) and by [Shoup, 2023](https://eprint.iacr.org/2023/1019) (section 4.2).

[Groth and Shoup, 2022](https://eprint.iacr.org/2021/1330) (section 1.1.3) shift an ECDSA presignature by a public value drawn when the request is made. They mention the hashed form and say they have not analyzed it formally. According to their section 8, their results could be adapted to it.

The gadget trapdoor is the one used in [MuSig-L](https://eprint.iacr.org/2022/1036) and [Ringtail](https://eprint.iacr.org/2024/1113). In section 3.2, Ringtail describes the simulator without a gadget and states the resulting loss. For one signing query the loss is the number of hash queries, and for $`k`$ signing queries it is the $`k`$-th power of that number.

The secret column does the job of the second nonce in [FROST](https://eprint.iacr.org/2020/852), which Shoup (section 4.4) combines with batches. [Jovanovic, Riva and Roy, 2026](https://eprint.iacr.org/2026/563) ask how many messages a set of Schnorr presignatures can serve.

In online/offline signatures, a long-term key certifies a short-lived key in advance. In [Even, Goldreich and Micali, 1989](https://link.springer.com/chapter/10.1007/0-387-34805-0_24) the long-term key signs a one-time key. In the threshold construction of [Crutchfield, Molnar, Turner and Wagner, 2006](https://eprint.iacr.org/2005/418), which is based on Shamir and Tauman, it signs a chameleon hash value. In [Albrecht, Gama, Howe and Narayanan, 2025](https://eprint.iacr.org/2025/117) it signs a few-time lattice key of a single signer.
