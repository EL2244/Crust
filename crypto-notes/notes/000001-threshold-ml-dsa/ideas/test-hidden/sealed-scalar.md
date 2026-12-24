# Sealed attempts with Moulin's single-scalar test

We pair [sealed attempts](sealed-attempts.md) with [Moulin's single-scalar test](one-scalar-test.md). An offline dealer readies each attempt so that its outcome turns on one masked number, and only a genuine pass lets the response out. With one dealer, each party transmits fewer bytes than a signature contains, and the store is smaller by a wide margin than the one sealed attempts need with the standard's tests. The drawback is that the dealer holds the key. Alternatively, the key can be divided between two dealers, one of whom may be corrupt, and a committee of helpers can replace the single dealer.

## Setting

Under [sealed attempts](sealed-attempts.md), an offline dealer who knows the key prepares each *attempt* (one nonce matched with one challenge) before it is needed and leaves it sealed in a public *store*. Each secret of an attempt is split into shares held by the $`T`$ signers of a named set. A signer expands its share from a seed that the dealer issued to it, while the store carries one public correction, and the shares and the correction sum to the secret. During the online phase a coordinator carries messages back and forth, and the signers do no more than open what the dealer prepared. When the dealer seals the standard's rejection tests, each attempt is bulky in the store and only a fifth of attempts pass.

Here the dealer draws a Gaussian nonce, as Moulin does, so that Moulin's test looks at one number, $`\theta`$. The dealer hides $`\theta`$ under a random mask $`r`$ and writes a table with 120 cells, one of which the mask indexes. The signers open the masked number, the table maps it to a verdict, and [over half](../../code/calc/moulin/sealed-rates.py) of the attempts pass. An unaltered FIPS 204 verifier accepts the signature under one key.

## Sealing an attempt

The dealer carries out Moulin's preparation without help, on values that are fully known to it. For each attempt it seals four things:

- The masked number. The dealer draws the nonce and computes $`u`$, the product of nonce and key, which enters Moulin's test. It then draws noise $`E`$ and the mask $`r`$, and the signers are to open $`v = \theta + E + r`$. The dealer also gives the nonce one [dither](open-commitment.md#the-commitments-of-rejected-attempts), a Gaussian term that the test ignores.
- The commitment. The dealer takes the part of $`\mathbf{w}`$ that Moulin opens, the top 14 bits of each coefficient, and encrypts it under a key $`k_w`$. In the store go the ciphertext and a digest $`\mathsf{dg}`$ taken over $`k_w`$ and the ciphertext.
- The response. The dealer draws a *release key* $`\kappa`$, made up of five values modulo Moulin's 44-bit prime $`P`$, and deals the nonce masked by the pad $`G(\kappa)`$, with $`G`$ a hash. Anyone who does not learn $`\kappa`$ cannot read the response $`\mathbf{z}`$.
- The table. The dealer draws yet another shared secret, $`R`$, and writes $`\kappa - R`$ in the cell of $`r`$, with zeros in the remaining cells.

At signing time they are opened through the steps below.

1. **Open $`\mathbf{w}`$.** A request specifies the message, the attempt and a digest $`\mathsf{dg}'`$ that matches $`\mathsf{dg}`$ barring a lie. Each party logs the attempt as used in a persistent *record of used attempts* and retains the request in memory as its record of the open attempt. It sends its share of $`k_w`$, checks the key and ciphertext it gets back against $`\mathsf{dg}'`$, and derives the challenge $`c`$ by Moulin's procedure.
2. **Open the number.** The parties send their shares of $`v`$. The coordinator sums the shares and sends back $`v'`$, which could be false.
3. **Open the verdict.** Each party contributes its share of the *verdict sum*, defined below.
4. **Respond.** On request, which may come any time after step 1, a party sends its share of $`\mathbf{z} + G(\kappa)`$.

The verdict sum must come out as $`\kappa`$ on a true pass and must say nothing otherwise. The table takes care of the first requirement. With $`v'`$ in hand, the parties add up the table entries of the cells that $`v'`$ admits (the mask values for which $`v'`$ would indicate a pass). As the cell of $`r`$ is the only nonzero one, this sum is $`\kappa - R`$ if $`v'`$ admits that cell and 0 if not. We set $`b(v')`$ to 1 in the first case and 0 in the second. With $`R`$ added on, one gets $`\kappa`$ or $`R`$.

For the second requirement there are three MAC terms. Two of them involve shared keys $`\Delta`$ and $`\Delta'`$ that none of the parties knows. The term $`\Delta(v - v')`$ drops out only if the coordinator returned the true $`v`$, and the term $`\Delta'(\mathsf{dg} - \mathsf{dg}')`$ only if the request carried the dealer's digest. In the third, a party multiplies a hash of the request it holds by its share of zero, and this term drops out only if all parties hold the same request. Written out, the sum is

```math
R + (\kappa - R)\ b(v') + \Delta(v - v') + \Delta'(\mathsf{dg} - \mathsf{dg}') + \text{(zero if all parties hold one request)} .
```

The dealer deals the products of the keys with $`\mathsf{dg}`$ and with the parts of $`v`$ during preparation, so forming a share needs no interaction.

When all values are true, a passing attempt makes the sum $`\kappa`$, which the coordinator recognises through a public digest and then uses to strip the pad off the response. A failing one makes it $`R`$. Any lie leaves the sum uniform, and $`\kappa`$ stays secret. Leaving out the MAC terms would let a false $`v'`$, chosen to admit the cell of $`r`$, or a false commitment release $`\kappa`$.

The structure saves cost in three ways.

First, the store needs only one MAC key. A fresh $`\kappa`$ or $`R`$ covers the sum in all cases, leaving nothing about $`\Delta`$ visible in it. Were $`R`$ zero, one false $`v'`$ that does not admit the cell of $`r`$ would make the sum $`\Delta`$ times the known $`v - v'`$; $`\Delta`$ could be read off from that, and with it any rejected attempt opened. Since $`\Delta`$ outlives individual attempts, its product with the key's autocorrelation $`\Gamma`$ (a term of Moulin's number) is dealt once with each set, not anew with each attempt.

Second, there are no tags to check. The pad guards the response, so no party has to see $`\kappa`$ and the store carries no tags. What the store holds for an attempt does not grow with $`T`$. The coordinator can request the response after the verdict has been opened, or with the verdict, saving a round.

Third, the response is compact. Moulin's Gaussian $`\mathbf{z}`$ has coefficients that stay within 19 bits, a few exceptions aside; the parties work modulo $`2^{19}`$ and let the exceptions wrap. The coordinator locates them by trial and error, as any wrong guess scrambles $`\mathbf{A}\mathbf{z}`$.

A committee adds many dithers, but a dealer adds one, and that gap leaves room to shorten the response beyond this. The dealer puts a wider dither on the second part $`\mathbf{y}'`$ of the nonce, takes most of the dither off the first part $`\mathbf{y}`$, and narrows $`\mathbf{y}`$ threefold. With this *narrow parameter set*, each coefficient is even shorter, and passes become slightly rarer. For one party, the [compact signer](../ground/compact-signatures.md) pushes the same approach further.

## Security

The security argument is modelled on Moulin's. All forms of Moulin reduce to one [ideal signer](../../specs/moulin-signing.md#8-the-ideal-signing-functionality). That signer releases $`\mathbf{w}`$ first. It then releases $`v`$ for any challenge that passes a public filter, and $`\mathbf{z}`$ only for the true challenge and on a pass. All other openings here are uniform. This allows a simulator to run the four steps on top of that signer, programming $`G`$ to set both pads, the one on the commitment and the one on the response. Any forger can be converted into a [key-only forger](../../proofs/key-only.md) of ML-DSA-65. This grounds the design's security in the standards themselves, a PRG and a secure channel for seeds, with the hashes $`H`$ and $`G`$ programmed.

The argument is a sketch, in this model.

- A classical adversary statically corrupts $`T - 1`$ of the parties, the coordinator and the store.
- A lie causes the attempt to abort without identifying any cheater.
- A message is considered signed once all honest parties of a set have opened the verdict on it in the same attempt, even if that attempt was rejected.
- Strong unforgeability is not covered.

## Cost

With a lone dealer, a party spends [a few dozen bytes](../../code/calc/variants/sealed_scalar_costs.py) on each attempt. For each attempt, the store records the MAC on $`u`$, the table, the nonce and the commitment. A set's corrections are a one-off cost that goes into a header.

Under the narrow parameter set, the bytes a party sends for each signature are [fewer than a stock signature holds](../../code/calc/variants/sealed_scalar_costs.py). The [lower bound on a signer's bytes](../walls/signer-bytes.md) is no obstacle. Its row of 3,159 B concerns reductions to the stock signer that program no oracle after the message, but this argument does program $`H`$ and $`G`$, and the rows for key-free proofs lie below what a party sends here. [Nunatak by three helpers](../test-opened/nunatak-wider.md) places a substantially heavier load on a signer. However, it does not program $`H`$, and it trusts two helpers out of three instead of a dealer in possession of the key.

## Splitting the key between two dealers

Moulin opens its commitments in full, and a full commitment is additive, unlike the high bits that the standard uses. This makes it possible to divide the key between two dealers, of whom one may be corrupt. The construction instantiates [Rime](../test-split/rime.md) for two parties. Each party's online turn is sealed and passed on to the $`T`$ signers.

The only time the dealers talk to one another is key generation:

1. Each dealer generates its key part the way the standard generates a key, and starts over until the part passes Moulin's key test. Adding the two dealers' vectors gives the public vector $`\mathbf{t}`$.
2. $`\mathbf{A}`$ comes from a toss of committed coins.
3. Both dealers commit to their public vectors before either vector is opened. In this step and in the toss, a dealer tests that its own commitment and opening stand at its place in each list that it is shown; otherwise the network chooses $`\mathbf{A}`$ or all of $`\mathbf{t}`$.
4. A key takes effect once both dealers have named it over an authenticated channel.

At signing time, each dealer deals its attempts from its own seeds. A party confirms that the key, the set and the modulus named by the two dealers match, and that the two dealers are distinct: an honest dealer listed twice has one attempt in both places, and one verdict then reveals $`\Delta`$. The parties add up the two commitments and hash the sum once. They open the number and the verdict for each dealer separately, and each adds its two shares of the response before sending it. Both tests must pass.

A corrupt dealer knows its own $`k_w`$ and $`\kappa`$ and is free to deal as it pleases. Still, through the digest, the request binds that dealer's commitment before the honest dealer's commitment opens. The honest dealer's part of $`\mathbf{z}`$ opens only upon a true pass of that same dealer. No product involves both dealers, which is why one honest dealer is enough.

The argument, again a sketch, swaps the honest dealer's public vector for a uniform one and ends at ML-DSA-65's MLWE and SelfTargetMSIS, the lattice problems behind ML-DSA's proof. It loses a factor, the number of key generations that the honest dealer starts.

Splitting the key costs noise. The noise from both dealers accumulates, which means each dealer gets half the room of a lone dealer. Moulin's parameters for large committees accommodate this, with [approximately a quarter](../../code/calc/moulin/sealed-rates.py) of attempts ending in a signature. The same parameters also support three dealers, two of them corrupt, but at a much lower rate.

## Outside helpers that hold no key between batches

Helped Moulin replaces the dealer with a committee of helpers, a majority of whom are honest. For a single batch, signers load the key, masked, into the helpers' MPC. The helpers prepare attempts on Shamir shares and deliver them much as a dealer would. Each signer's share is a sum of pseudorandom streams that it and the helpers hold in common, while the single public correction goes to the coordinator.

Sealing, however, needs the dealer's two pads, namely the key $`k_w`$ on the commitment and the release key $`\kappa`$ on the response. Neither $`\mathbf{w}`$ nor $`\kappa`$ may be seen by any helper, and hashing inside MPC is costly. Hence, in *sealed attempts on outside helpers* with $`h`$ helpers corrupt, each of $`h + 1`$ helpers acts as a small dealer for the values it knows in the clear, which are its Shamir points. Among these small dealers, one is honest.

A small dealer substitutes a seed for $`k_w`$ and a token for $`\kappa`$, both held in shares by the signers. Its point of $`\mathbf{w}`$ is hidden under the seed, and the token's pad is added to its point of the nonce. The signers then open, in order:

1. the seeds;
2. the masked number $`v`$, after which the coordinator returns $`v'`$;
3. the check value $`\delta`$ of helped Moulin, masked;
4. each token plus a one-time secret multiple of $`\delta`$.

In $`\delta`$, the MAC checks on $`v'`$ and on the claim that the attempt passed occupy separate coordinates, so that they cannot cancel. Consequently a token becomes readable only if $`\delta = 0`$, which occurs after a true pass or through a guess of [the MAC key](moulin-helped.md#macs-prepared-by-the-majority), which succeeds with probability $`2^{-175}`$ per attempt. The variant is a sketch.

Before a batch is handed over, signers and helpers must agree on which variant it is for, because a signer that also runs helped Moulin's usual four rounds on such a batch reveals the key.

Beside the rules for [helpers from outside the group](moulin-helped.md#helpers-from-outside-the-group), the variant needs these.

- Each signer and each helper tests that the list of small dealers names $`h + 1`$ distinct helpers of the batch, with $`h`$ from the description that it approved. On a short or repeating list the padded response gives the key.
- A small dealer makes for each signer a tag on its seed, under a key that the two share and that names the attempt. The request carries these tags and the masked commitment, and a signer keeps both and stops unless the opened seeds fit the tags. Otherwise the challenge can be chosen after the commitment has opened.
- The mask on $`\delta`$ is fresh for each attempt, the secret multiplier is fresh for each attempt and each small dealer, and nobody knows either. A signer takes $`v'`$ as one value modulo $`P`$, forms the admitted cells itself, and makes the four openings once each and in order. Otherwise a rejected attempt opens.
- A helper hands a batch over once. A signer spends an attempt in the act that sends its shares of the seeds, on an approved message only, reads the message, the attempt and $`c`$ from its own record, and drops that record at a restart. Otherwise two responses on one nonce give the key.
- Online messages carry helped Moulin's zero-sum masks, keyed on a transcript that starts with the message and the masked commitment.

In this variant a message counts as signed once all honest signers have sent their shares of the seeds on it.

Because shares are taken modulo $`q`$ here, the response is longer than with a single dealer. A signer nonetheless sends [several times less](../../code/calc/moulin/sealed-helpers.py) than under Nunatak or [helped Gyre](../test-opened/gyre-helped.md) on such helpers. The helpers bear the cost, because drawing a Gaussian nonce in MPC is expensive: a helper sends about what a helper sends in helped Moulin. Where helpers are allowed to keep the key between batches, [Frazil for outside signers](outside-tables.md) demands much less of them and is preferable.

## Limitations

The key is held by the dealers. A single dealer has it, the two dealers of a split key have it between them, and $`h + 1`$ helpers have it jointly as well, counted over the lifetime of their stored keys. As with [sealed attempts](sealed-attempts.md#limits), a store is used by one signer set and then expires. Provided the dealer never colludes with a signer, [a half at the signers](offline-half.md) puts the key beyond the dealer's reach, assuming a trusted party that generates the key once.

The design relies on four rules. Ignoring any of the first three either exposes the key or allows the coordinator to collect a signature that was never approved. Ignoring the last would start to leak the key's autocorrelation.

1. The record of used attempts never rolls back. If one attempt receives two responses under the same pad, they differ by $`(c - c')\mathbf{s}_1`$, regardless of whether the attempt passed. For this reason a party rejects any request that names an attempt twice or names one at or below its record, and it checks and advances the record atomically. When there are two dealers, every signature combines an attempt from one with an attempt from the other, and the rule applies separately to the attempts of each dealer, since a single attempt used in two pairs reveals the key. Each seed has to come from its dealer and arrive a single time, because a replay that resets the records lets an attacker on the network recover the key. Parties have no way to check a seed against the public key, so an operator approves a single list of dealers per key, and every approval names the set along with its dealers. A party takes step 1 only on a message so approved. A set lists $`T`$ distinct members of the group, each with one seed and a channel key of its own, and a member that returns under a new key gives up its old place; otherwise corrupt parties read $`\mathbf{s}_1`$ from the header. A set has a name with a fresh identifier, which travels with the seed and enters each stream. A party takes a name once and keeps one record for each name, also after the set has ended. If it loses its records it discards its channel key, and a dealer never seals an old seed to a new key, so that no old seed can come back.
2. Each dealer operation runs once. Two versions of an attempt or of a set's header can show $`\Delta`$, and with it polynomials of the key, to any reader of the store. Shares and pads are drawn by rejection, because a biased pad leaks on rejected responses. No attempt is dealt twice on the same seeds, and no nonce is dealt twice on any seeds. The same holds for each step of key generation, because a dealer that rolls back after publishing its public vector allows the other dealer to choose the key. The argument takes the dealer to be honest and free of faults, since a fault that alters an attempt's number can reveal $`\Delta`$ even when every attempt is dealt once. An older file of records can be told apart from the latest only by a process that is still running. After a restart, records restored in full to an older state escape every test, whether they belong to a party or to a dealer.
3. Each verdict is opened a single time. A party takes steps 1 to 3 of an attempt once each and in order, and it tests the last step and moves it on atomically before the message leaves. Two answers to the verdict of one attempt reveal the MAC key $`\Delta`$, which unlocks the remainder of the store and after that the key. For that reason, the record of an open attempt is kept in a single process, and restarting terminates every open attempt. In addition, a party obtains the message, the attempt and $`\mathsf{dg}'`$ from the request as it recorded it, never from the reply carrying $`k_w`$ or a later message; otherwise the coordinator could collect a signature that was never approved, a response to a challenge chosen after $`\mathbf{w}`$ opened, or two responses on one nonce, which reveal $`\mathbf{s}_1`$.
4. The term in $`\Gamma`$ is retained. Moulin's number includes a term in the key's autocorrelation $`\Gamma`$, and this term prevents the pass rate from depending on $`\lVert c\mathbf{s}\rVert^2`$. Removing it would save a small amount of store per set, and the distribution of an accepted $`\mathbf{z}`$ would not change, yet the pass rate would become dependent on $`\lVert c\mathbf{s}\rVert^2`$. The removed part of [the score](one-scalar-test.md#linearity-in-the-shares-after-the-challenge), $`49\Gamma_0/2 + \sum_{j=1}^{127}(cc^\ast)_j\Gamma_j`$, does not involve the nonce, and as a result it scales the pass probability. The first term can be folded into $`E`$ by a dealer; the sum cannot. For $`\sigma_1 = 4\sigma_2 = 68{,}700`$ and a stock key, the sum has deviation $`\delta = 4187\sqrt{1171}/\sigma_1^2 = 3.0 \cdot 10^{-5}`$ before the filter, where $`4187^2 \approx 256(20/3)^2(5 + 6 \cdot 16^2)`$ and $`1171 \approx \binom{49}{2}254/255`$. Regressing the accept bits on the $`(cc^\ast)_j`$ reaches one deviation of each $`\Gamma_j`$ after $`127(1 - p)/(p\delta^2) \approx 2^{36.5}`$ attempts when the pass rate is $`p = 0.59`$. [Espitau et al., 2017](https://eprint.iacr.org/2017/505) (section 3.2) interpreted this norm, which a side channel in the rejection step of *BLISS* leaked, as linear equations in the autocorrelation.

The signatures are distributed differently from a stock signer's. A stock verifier accepts them, yet their $`\mathbf{z}`$ is Gaussian and narrower than in the standard, which makes them distinguishable. Roughly 1% of stock keys fail Moulin's key test and are unusable.<sup>[computed](../../code/calc/moulin/keys.py)</sup> The argument covers neither a stock key imported by the dealer nor a key that is used for two parameter sets or also signs in another form.

A set can be disabled by any attacker on the network path. A single request for the highest-numbered attempt advances a party's record of used attempts beyond every attempt, after which the set needs fresh seeds, unless parties reject such jumps. A corrupt dealer can sabotage a split key by supplying a public vector that has no short preimage.

## Related work

This page inherits the credits given in [sealed attempts](sealed-attempts.md#related-work) and in [the single-scalar test](one-scalar-test.md). The verdict sum coincides with the accept label of [tracked Moulin](moulin-tracked.md), down to the term that cancels only when every party holds the same view. Tracked Moulin maintains $`T`$ such labels, while a single one is enough in this design. The counterparts of Graupel's unlock key and approval check are a single key, known to no one, over the summed response, and a short key for $`\mathbf{w}`$.

Releasing a response under a key that opens on a pass has appeared before. *[Beskar](https://eprint.iacr.org/2026/3023)* and *[Triptych](../published/published-stock.md)* apply it to lattice responses. In sections 8 and 9 of [Garillot et al., 2021](https://eprint.iacr.org/2021/1055), the mask of a Schnorr share is released under the MAC of a true nonce commitment. Used in sealed attempts on the standard's tests, the same pad would save a tag.

The observation that a MAC key can be long-lived when its check opens without revealing it is due to [Damgård et al., 2013](https://eprint.iacr.org/2012/642) (section 5.1). According to [Kyster et al., 2025](https://eprint.iacr.org/2025/789), such a key can leak under concurrent checks, and in this design $`R`$ keeps it hidden. [Helped Gyre's lock](../test-opened/gyre-helped.md) is another design that holds on to one key throughout its lifetime.

Precedents for the short modulus are [Pornin, 2022](https://eprint.iacr.org/2022/938), which recovers omitted bits of a signature by trying candidates against its verification, and [Bonawitz et al., 2019](https://arxiv.org/abs/1912.00131) (sections II.C and II.E), which sum masked values modulo a number at which the tails may wrap.

The two dealers each run their own rejection test, as do the parties of [El Bansarkhani and Sturm, 2016](https://doi.org/10.1007/978-3-319-48965-0_9) and [Damgård et al., 2021](https://eprint.iacr.org/2020/1110). The second paper keeps each commitment closed until its test passes, whereas here commitments are opened in full. The [warded signer](../test-split/warded-signer.md) splits the key between a committee and one online helper.
