# One-round signing with two nonces

We outline how FROST's two nonces let a large group produce a standard ML-DSA signature with one round after the message. Each attempt adds one padded message and one dealt mask to the cost. The argument is a sketch, and it needs a one-more assumption that we formulate ourselves. The construction draws on [one-round signing with tokens](../test-split/one-round.md) and on [the two-round form of Moulin](moulin-two-rounds.md).

## FROST's two nonces on lattices

A FROST signer prepares its *token* before the message. The token is two nonces with their commitments. When the message is known, the request is hashed into a *binding factor* $`d`$, and every signer responds on the first commitment plus $`d`$ times the second. The result is one round after the message. FROST is proved secure by forking. The proof runs the forger twice from the same point, with different hash outputs each time, and so it has to answer the same token twice, at two values of $`d`$.

On lattices this approach fails if the second nonce is narrow, which it is in the [two-nonce token](../test-split/one-round.md#tokens). Hiding the key is the job of the first nonce, which is wide. When two responses come from the same token, they share that wide nonce. Subtracting one from the other cancels it, and what is left is part of the key. A few pairs of this kind determine the key completely, so no reduction could produce them.

Here the second nonce is made wide too. A nonce is *smooth* if it is wide enough for many short vectors to share its commitment, at which point the commitment stops determining the nonce. A real signer answers each token once, as before, but its response can now be described from public values only, without reference to the key or the nonces. A proof can then take two such responses from an oracle, specifically the one that the assumption [below](#the-assumption) defines.

## Protocol

The protocol starts from Moulin with an honest majority, taken in its two-round form. That form draws a coin after the message, and the coin sets a small public shift $`\mathbf{y}^+`$ of the nonce. Our protocol has no coin. Each token gets a second nonce, whose commitment $`\mathbf{w}^{(1)}`$ joins the first commitment $`\mathbf{w}^{(0)}`$, and both are opened before the message.

An *attempt* is one nonce combined with one challenge. Since ML-DSA rejects many attempts, a request covers a list of them. The signers hash the message, the signer set, the list and a digest of the batch, which holds both commitments of each attempt. For each listed attempt this hash gives two values:

- the binding factor $`d`$, a ternary polynomial with 31 nonzero coefficients, worth 163 bits;
- the public shift $`\mathbf{y}^+`$, which two-round Moulin takes from the coin.

We chose 163 bits with a [lower bound on rounds](../walls/rounds.md) in mind. If signers hash in the clear without outside help, they can sign in one round only with a binding factor of about 157 bits or more, or 155 bits when a hashed shift accompanies it, counted for one open session.

The challenge is computed from $`\mathbf{w}^{(0)} + d\mathbf{w}^{(1)} + \mathbf{A}\mathbf{y}^+`$. The rejection test is unchanged and reads only the first nonce. The second round of two-round Moulin becomes the only message. The response picks up an extra term, $`d`$ times the second nonce.

The shift adds no bytes. Its job is to make the challenge depend on the request as a whole. If the shift were omitted, a coordinator could first fix $`d`$ and find two messages with the same challenge under it. It could then change the list of attempts until the hash returns that $`d`$, and forge.

With no coin, this hash is what ties the honest answers together, and several rules follow. Each signer takes the commitments from its own record of the batch and never from the request. If they came from the request, or if the hash left out the second commitment or the message, the coordinator could fix the hashed point first, and a birthday search on the challenge alone would forge. The masks on a signer's message are derived from the hash, the challenges and the attempt, so that they cancel only among answers to one request. Masks that do not read these values reveal the key $`\Delta_g`$ of an honest garbler (a signer that makes the tables of two-round Moulin), and the signing key follows from it. Where a batch serves one signer set, the set also comes from the record, since a set taken from the request reveals $`\Delta_g`$ too. The weight of $`d`$ and the width of the second nonce come from a party's own setting, the second nonce is drawn once for each attempt under a mask of its own, and the batch serves no other online phase.

## Simulating a response from public values

The public shift is set aside for the moment. An accepted response is the first nonce plus $`c\mathbf{s}`$ plus $`d`$ times the second nonce. Rejection sampling has already made the contribution of the first nonce independent of the key.

The matrix $`\bar{\mathbf{A}} = [\mathbf{A} \mid \mathbf{I}]`$ acts on both halves of a response $`\bar{\mathbf{e}}`$ (one half for $`\mathbf{s}_1`$, the other for $`\mathbf{s}_2`$). Any response satisfies

$`\bar{\mathbf{A}}\bar{\mathbf{e}} = \mathbf{w}^{(0)} + d\mathbf{w}^{(1)} + c\mathbf{t}`$.

The solutions of this linear system make up a *coset* of a lattice. If the second nonce is smooth conditioned on the response, that response is a fresh sample from the coset, Gaussian about a centre drawn without the key when the commitments are uniform. No part of this description is secret. A response is handled the same way in MuSig-L ([Boschini, Takahashi and Tibouchi, 2022](https://eprint.iacr.org/2022/1036), Lemmas 3.1 and 4.4).

Making the second nonce wide costs little. First, since ML-DSA's bound on $`\mathbf{z}`$ has room to spare, most of its width is placed on that side. Second, no product of secrets is needed. If $`f`$ parties are corrupt, each of $`m \gt 2f`$ parties (the signers, or everyone who prepares when helpers join, or every party when all hold the prepared tokens) contributes a Gaussian sample, drawn locally, with $`1/(m-f)`$ of the variance. Between them, the honest samples are sufficient without the corrupt ones, and the total is less than twice what is required.

The setting is that of [two-round Moulin](moulin-two-rounds.md): $`T`$ of $`N`$ up to 128, static corruption and an untrusted coordinator. The design tolerates $`f \lt T/2`$, or $`f = T-1`$ if helpers join, when no fewer than $`2T-1`$ parties do the preprocessing.

## The assumption

A forking argument for this design would rest on a game, which we term *two coset samples*. The adversary is given a public key and asks for pairs of uniform targets. Each pair acts as the two commitments $`\mathbf{w}^{(0)}, \mathbf{w}^{(1)}`$ of a token. On each pair it may ask twice for a Gaussian sample from the coset above, with challenges $`c`$ that it chooses and two distinct factors $`d`$ from a list the game draws at random, in the way that the two forked runs would. It wins if it outputs a short preimage of $`c'\mathbf{t}`$, where $`c'`$ is a nonzero difference of two challenges, at the bounds of a forking proof for ML-DSA itself. A token has two targets and is good for two responses, and so, as in the one-more discrete logarithm problem, the adversary never holds a response that the tokens do not account for.

When the adversary commits to its queries before it sees the targets, a sketch reduces the game to ML-DSA-65's MLWE problem and to MSIS at those bounds (rung 3 in [our ordering of assumptions](../ground/assumptions.md)). It draws the responses first and solves for the targets afterwards, so it never reads the key. Without a reduction for the adaptive game, the design sits on rung 4b. What kinds of reduction could exist is the subject of [a separate page](../walls/coset-bound.md). One-more discrete logarithm, the assumption behind FROST, holds in the generic group model and has a falsifiable algebraic form that is enough for FROST3. Neither is true of this game.

A second weakness is that the forking argument covers only classical hash calls and is loose, its bound becoming trivial long before an attacker runs out of hash calls. The security level would be set by the best known attacks instead. One goes after an individual token. The other pools the responses of several open sessions. The bits of $`d`$ account for one session, and the width of the response makes up the rest against such combinations.

## Comparison with two-round Moulin

Relative to two-round Moulin with an honest majority, the design saves one round after the message. In exchange, each attempt needs one more padded message and one more dealt mask, with no product of secrets, and the assumption sits on rung 4b rather than rung 1 or 2.

Because any two signer sets have an honest party in common when $`N = 3f+1`$ and $`T = 2f+1`$, the prepared tokens can be held by all parties. Every signer then acts as a garbler: it records each attempt that it answers, refuses a set of fewer than $`T`$ distinct holders, and draws new tables each time an attempt is listed, since tables that serve two listings reveal its garbling key and with it the signing key. Preprocessing is thereby independent of both the message and the signer set, and a single message comes afterwards, mirroring the pattern of FROST.

The design lacks three of FROST's properties, namely tolerance of $`T-1`$ corruptions without helpers, a non-interactive first round, and an assumption studied by others.

Two-round signing's single-use rules remain in force. If two responses on one token share the same $`d`$, they differ only by the key multiplied by the difference of the challenges, which exposes the key immediately. Key exposure should also be assumed from a few pairs of responses on different values of $`d`$.

## Other one-round designs

We have two other designs that reach one round for a large group. The [gadget token on a joint nonce](garbled-hash.md) puts a trapdoor into its columns and assumes MLWE at other widths. In the [garbled tail](garbled-hash.md), the last part of the hash is evaluated as a circuit. Its proof models SHAKE as a circuit at one step and as an oracle at another, and apart from [a nonce from tables](one-round-on-seeds.md#rejection-test-with-a-padded-nonce) its rejection theorem remains open. The same two-nonce construction works [with seeds](one-round-on-seeds.md#two-nonces) too, under new instances of this game.

Published signers whose one-round signatures pass the standard verifier get around the lower bound on rounds by drawing on help from beyond the signers or by hashing under encryption. *[ML-DSaaS](../published/published-stock.md#testing-locally)* obtains a salt from an honest client or relay. The *[universal thresholdizer](../walls/generic.md)* computes the hash under encryption. *[THED](../published/published-stock.md#testing-in-secret-under-fully-homomorphic-encryption)* can carry out its first-round computation beforehand, but both of its rounds nonetheless come after the message. A close relative is [One-round Rime](../test-split/one-round.md#one-round-rime-with-and-without-a-stamp), whose rejection test also reads only a core of the nonce.

## Credit

The two nonces and the forking proof come from FROST. Treating a response as a Gaussian sample from a coset follows MuSig-L ([Boschini, Takahashi and Tibouchi, 2022](https://eprint.iacr.org/2022/1036)).
