# Frazil for large groups with absent and misbehaving holders

Below is a modification of [Frazil for large groups](large-groups.md), in which about a hundred *holders* of a shared ML-DSA-65 key sign for the stock verifier (unmodified FIPS 204). The modified design continues to sign when some holders are absent and identifies holders that send false messages, for groups of $`3f + 1`$ or more. It brings together three changes:

1. The signing key is stored as an unpacked sharing. Each batch copies it onto as many slots as the parties in that batch can fill.
2. Now that batches no longer read the key, a failed batch can be opened, and the coordinator can replay each party's messages to find the one that lied.
3. Once the message is known, shared values are opened only after a quorum of holders has agreed to retire the attempt.

The online rounds borrow their tags from [robust Frazil](../test-hidden/frazil-robust.md). For concreteness, the example used below has 100 holders, $`f = 33`$ of them (a third) corrupt, and any 67 of them able to sign.

## Background

Four parts of Frazil for large groups come into play here.

- **Pair keys and pads.** Each pair of holders shares a *pair key*, set up once. Both holders derive *pads* from it: masks over what a holder sends to the coordinator, which cancel when the coordinator sums the messages.
- **Batches.** Before the message, the holders run *batches*, joint computations on shares that prepare many *attempts* (in an attempt, one nonce meets one challenge). Each attempt comes with a *kit*: the shared material it will need later to be signed.
- **Lists.** After the message, the coordinator places one attempt and its kit on a *list* for a set of signers. A test computes a shared *verdict bit* from a shared *masked number*.
- **Release.** On a pass, each signer opens its keys for the response, and the response becomes visible. A refusal leaves these keys shut.

That design is limited in two ways: each round of a batch waits for an answer from every holder, and one cheater can sink a batch without being identified. Both have their origin in how the signing key is handled. It is stored in a packed form made for one particular number of parties, which rules out any absent holder. And because every batch reads it, a failed batch cannot be opened to locate the false message without revealing the key.

## Model

The group has $`N \ge 3f + 1`$ holders. A static adversary corrupts $`f`$ of them and possibly the coordinator. Preparation is done by any $`T`$ or more holders and signing by any $`T`$ of them, where $`2f \lt T \le N - f`$ and $`2T - N \gt f`$. Progress requires an honest coordinator on timely links.

## Loading the key into a batch

In Shamir sharing of degree $`f`$, a secret is the value of a polynomial at one point, called its *slot*, while each holder receives the value at a point assigned to that holder. Any $`f`$ of these points reveal nothing about the secret. Packed sharing lifts the degree to $`f + \kappa - 1`$. The polynomial then holds $`\kappa`$ secrets in $`\kappa`$ slots, and one computation on it does the work of $`\kappa`$.

A batch multiplies shared values. The product of two such polynomials is of degree $`2(f + \kappa - 1)`$, and the parties of the batch must hold enough points to determine it. The number of slots is thus governed by how many parties take part. At $`f = 33`$, 100 parties fill 17 slots, 92 fill 13, and 67 fill one.

The key's one appearance in a batch is in the product $`u`$ of the nonce and the key. Because products act slot by slot and the nonces fill all slots, each coefficient of the key must be present in every slot too. Stored packed for 100 parties, the key would fit only a batch of 100.

Instead, the key is stored on single-slot polynomials of degree $`f`$, and these suit any set of preparers. A batch *loads* the key onto its slots with one masked opening:

1. The parties draw a shared mask with an equal value in all slots of this batch.
2. They open the key minus the mask to the coordinator. Being random, the mask hides the key.
3. Each party receives from the coordinator its point of this difference.
4. Each party adds its point of the mask. The sum is the key, in every slot.

One point carries several coefficients of the key, and that keeps the load short. The product $`u`$ is computed modulo a power of two. In that setting a point among 100 parties is itself a polynomial of degree under eight, whose coefficients are taken modulo the same power. One point holds four coefficients of the nonce, at degree three, and another holds five of the key, in reverse order, at degree four. At degree seven their product does not wrap, and each of its eight coefficients is a part of $`u`$.

## Identifying cheaters in batches

A party's messages in a batch follow entirely from its pair keys and the replies it has received. If these keys are revealed after a batch fails, the coordinator can rerun each party's code and find the first false message, the method used in [majority Moulin](../test-hidden/moulin-majority-identify.md). Before this can work, three obstacles must be cleared. First, a pair key is the same for every batch, so revealing it would lay every batch bare. Second, opening a batch would reveal the signing key, since the batch multiplies by it. Third, a batch whose attempts will be signed must never be opened.

### Subkeys

The pads of a batch, and of every later step, are derived from a *subkey* of the pair key. A subkey can be revealed while the pair key stays secret.

When the two ends of a pair reveal different subkeys, one end is lying. Each end signs a hash of its own subkey, as its pair key gives it, under its ML-DSA-87 key. The signed string also names the set-up, both ends and the batch or step that the subkey serves. An end reveals the pair key itself only when it holds a signature by the other end, for this same set-up, pair and subkey, on a hash that does not match its own. At set-up both ends signed a hash that the pair key must match. From the pair key, anyone can derive the true subkey, and that settles who lied. Between two honest ends the revealed subkeys always agree, so no complaint arises and their pair key is never revealed. A pair key that is revealed has a corrupt end, so the adversary holds it already ([Lemma 1 of the proof](../../proofs/tables-large-robust.md#1-setting-and-tools)).

### Removing the key from the batch

The batch draws a random vector $`\mathbf{a}`$, loads it in place of the key $`\mathbf{s}`$, and multiplies the nonce $`\mathbf{x}`$ by $`\mathbf{a}`$. No part of the key enters the batch, so a batch that fails can be opened.

When the batch passes its check, $`\mathbf{e} = \mathbf{s} - \mathbf{a}`$ is opened, a step familiar from [Beaver](../../references.md#beaver) triples. The product with the key splits as

$`\mathbf{x}\mathbf{s} = \mathbf{x}\mathbf{a} + \mathbf{x}\mathbf{e}`$,

and the batch has computed only the first term. Since $`\mathbf{e}`$ is public, the missing term $`\mathbf{x}\mathbf{e}`$ is linear in the shared nonce. A brief *second run* of the batch computes this term and adds it in.

### Closing the two parts of a batch

After $`\mathbf{e}`$ becomes public, $`\mathbf{a}`$ needs the same protection as the key, so nothing that handled $`\mathbf{a}`$ may be opened later. Identifying a false message in the second run must stay possible, and this requires the messages that handle the nonces. This is why the batch is split into two parts that share no subkeys. The first covers $`\mathbf{a}`$ and the check, and the second covers the nonces.

A party reveals the subkeys of a part from memory only, and never derives them again from the pair key to reveal them. A party that has opened a part never closes a part of this batch. To *close* a part, the party erases those subkeys and reveals a string whose hash it sent earlier. By comparing the string with that hash, the other parties can verify that the part is closed. After that, nothing in it can be opened.

A batch runs through these steps.

1. The batch and its check both run. When a test fails, both parts are opened and replayed by the coordinator.
2. When its check passes, a party closes the first part. It begins the second run, where $`\mathbf{e}`$ is opened, only after all parties have closed that part.
3. Between the two closings no commitment has gone out yet. A false message in the second run therefore still causes the second part, and with it the nonces, to be opened. The audit runs in this window too, opening a few attempts to check the noise contributed by each party. An audited attempt is never signed.
4. When its second run passes, a party closes the second part. It sends its commitment only after all parties have closed that part.

## Online signing

After the message, a list executes the three rounds of Frazil for large groups. Two changes make false messages detectable within those three rounds.

**A common polynomial.** The coordinator gives each signer the whole polynomial of the masked number, with the pad key under which that signer's point of it was sent. The signer checks that the key belongs to it and that its point lies on the polynomial. After these checks it hashes the polynomial into its next pads. The pads cancel only if all honest signers hold the same polynomial, and that polynomial, passing through their points, is then the correct one. No MAC is needed. When the coordinator is honest, a further property holds: a cheater cannot make a test fail at one party and not at the others.

**Tags.** Each signer sends a tag on each of its keys, as in robust Frazil, and the tags convince the coordinator that a pass is genuine. A refusal is attested by one short sum: a hidden blind times the verdict bit, which is zero on a refusal.

## Disputes

If a key misses its tag, the points do not fit one polynomial, or the release shows neither a pass nor a refusal, the coordinator initiates a *dispute*. The coin, the blinds, the masked number and the verdict bit each lie on a polynomial of degree $`f`$ with one slot. If all $`2f + 1`$ honest holders send their points, including any that are not signers, each of these polynomials can be decoded and each false point located.

A premature point, however, is fatal. The $`f`$ corrupt points of the coin and one honest point make $`f + 1`$ points and so determine the coin. The coin must stay secret if another list may still sign this attempt.

To guard against this, a dispute begins by retiring the attempt. The list has two *items*: the attempt and its kit. A holder *retires* both items before it sends any point. To retire them, it marks them, on one digest of its view of the dispute, as never to be listed again, and reports this to all others with a MAC. It never retires an item twice, and it takes no further step of a list whose items it has retired. Attempts, kits and the marks on them are kept in memory only, so none comes back after a restart.

A holder does not send points until a *quorum* of $`N - f`$ holders, 67 of 100, has retired the items on the same digest. Two quorums of 67 overlap in at least 34 holders, which is more than $`f`$. So some holder in the overlap is honest, and only one view is opened. The same holds between a quorum and any signer set: they intersect in an honest holder, so no other list on these items completes.

The values opened depend on how far the list has progressed.

- *Before the release,* the coin, blinds and masked number may all be opened. A signer retires the items for such a dispute only if it has not sent its release. So the quorum has an honest signer among its members that retired the items before its release and will never release.
- *After the release,* a holder that has not sent a release retires the items only on the MACs of $`f + 1`$ signers that have, and only if its point lies on the polynomial of the masked number. The verdict is the first value opened. The rest of the values, and the response with them, are opened only if a second quorum has seen a pass.

The subkeys of the opened rounds are revealed too. From them the coordinator replays the signers' messages of these rounds and identifies who lied.

### Decoding the response

The response is computed with a packed copy of $`\mathbf{s}_1`$, prepared by a separate batch after key generation. Among 100 holders, each polynomial of the response packs eight coefficients and so has degree $`f + 7 = 40`$. At that degree, 33 false points exceed half the minimum distance of this code, the limit of unique decoding.

When the test passes but the verifier rejects the signature, the holders that did not sign join in with their points. Such a holder sends only on the MACs of $`f + 1`$ signers, each of which gives its MAC only after it has been shown its own key of the release, so an honest signer attests the pass. It spends the attempt as it sends. The coordinator runs the algorithm of [Guruswami and Sudan](../../references.md#gs99) to list all polynomials that agree with 67 of the points, and the verifier finds the signature among these candidates.

Of its 67 points, a false candidate shares at most 40 with the true one, so the remaining 27 must be false. Producing one therefore takes 27 colluding cheaters. The coalition costs two rounds but no signature. It is not identified until seven of the 33 have been excluded, and the 26 left are too few.

## Repair and refresh

**Repair.** A holder that was absent from key generation or from a refresh is missing its points of the key. It gets them by the same method a batch uses to load the key. A small batch draws a mask; the others open the key minus the mask; the newcomer adds its point of the mask to its point of this difference.

**Refresh.** A standard refresh adds a sharing of zero to every point of the key. If that sharing travels under new pair keys, nothing is renewed, because a party that later reads those keys recovers the old points from the coordinator's record. Instead, masks are drawn with the new pair keys, and nothing is opened but the key minus the mask, in the form of sums under pads from the old and new pair keys alike. Each new point equals a point of the mask plus this opened value. The method needs $`2f + 1`$ machines that remain and hold both kinds of keys.

With this refresh the bound $`f`$ is meant to apply to each period separately, but no theorem here covers the refresh. The idea depends on four conditions. New keys and approvals must come over an authentic channel that depends on no secret from an earlier period, with one key for each seat and one approved list of keys for each period. The cap on attempts must hold across all periods. Outside the refresh, old keys and points must be kept separate from new ones and erased. The exposed holders must be fixed when a period's keys are listed. [A move on rows](../test-hidden/seed-key-moves.md) is a different way to transfer a key, and it is proved for signers that use seeds alone. If a message in a refresh is false, no cheater is identified and the old shares stay in use.

A refresh also requires the checks below, and for each one a toy simulates its omission (for the count of machines, jointly with the engine's built-in test on batch size).<sup>[measured](../../code/calc/variants/tables_absent_inputs.py)</sup>

- *Authentic old points.* Before anything is opened, the remaining machines jointly check the form of the points they store, under MACs on both old and new keys. Without this check, with two corrupt newcomers among seven, a single point planted by an earlier intruder alters the key.
- *A true opened value.* It is taken once. The key minus the mask minus this value is then tested for zero under a random blind, with weights hashed from the value. The sum of this test is also taken once and hashed into a last list, in which each new holder tests its own point and the MACs of all others, and it stores only after it has passed the batch and this test. Otherwise a false value passes and all store a false key.
- *Correct periods.* Each approval states the old period. The new period has a higher number but the same parameters and public key, and every seat identifies its period. The sums are taken from $`2f + 1`$ distinct machines. Each of them drew its new key while still holding its old share and has passed both batches. The sums are under pads that identify their ring.
- *Erasure.* When a machine sees a report of a later period signed under the key, it erases everything it holds of the earlier period, including pair keys and open refreshes. It does this again after a restart, and from then on it accepts no key, share or repair belonging to the earlier period. It records the public key on disk before sending its last key-generation message and on joining a repair, handles a single key, and erases its link to a dealer.
- *No early erasure.* The report is signed only once all listed holders have written the new points and confirmed it with MACs, and in a domain that callers cannot approve. Otherwise the key is lost.

Without a check of the third or fourth kind, $`f`$ early reads and late reads of up to two machines gave the key or sums on it, or a false key was stored.

## Security

The argument is a reduction to key-only forgery of ML-DSA-65 with $`\mathbf{t}_0`$ public and the hash programmed, for static corruption and classical queries, and it relies on nothing beyond the standards. The bound also contains terms for ML-DSA-87 unforgeability and ML-KEM security, and a PRF and hashes are modelled as random oracles. For the bound to hold, attempts must be capped. Each holder takes part in at most $`2^{64}`$ attempts under one key, counted over all restarts, and enforces this limit with a stored count or a rate. Under that cap the reduction loses less than one bit, apart from a factor for the number of key generations, and adds $`2^{-100}`$ per key ([proof](../../proofs/tables-large-robust.md#4-the-theorems)).

The simulator proceeds closing by closing. Up to the point where the last honest party has closed a part, it runs that part's honest code with keys it chose itself, which lets it open anything a dispute requests. It picks $`\mathbf{e}`$ at random at the first closing and substitutes ideal outputs for the real ones at the second. Everything a dispute reveals is either a value of a retired item, which leads to no verdict and no response, or a value that the real run reveals anyway.

Progress is argued under an honest coordinator and links that are timely from the start. Under these conditions every batch and every list finishes the way an honest run does, or with a signature, or with a cheater that is identified or counted as late. That last outcome can happen no more than $`f`$ times. False noise is caught only by the audit, and the expected number of releases it spoils is at most $`f`$ times the ratio of unaudited to audited attempts in a batch. [Theorems 5 and 6 of the proof](../../proofs/tables-large-robust.md#4-the-theorems) state these results. The bound for progress and names is weaker than the one for forgery. It has $`2^{-127}`$ for each hash call and $`2^{-128}`$ for each refusal, so $`2^{-64}`$ over $`2^{64}`$ refusals, and [decoding the response](#decoding-the-response) $`2^{64}`$ times adds under $`2^{-111}`$ among 100 holders and about $`2^{-12}`$ among 200 ([limit 4](../../proofs/tables-large-robust.md#8-what-dropped-rules-give-away-and-limits)).

Cheater identification in key generation, in repairs and in batches that pack the key is given as [a sketch](../../proofs/tables-large-robust.md#6-keys-turns-and-repairs).

## Cost

Relative to [Frazil for large groups](large-groups.md), this form tolerates absent holders and identifies cheaters. When every holder responds, its traffic is roughly the same, because identifying cheaters adds a small amount and the changes for absent holders save a similar amount. Every holder excluded from the batches cuts the number of slots, and with a full $`f`$ excluded the traffic is three to seven times larger by [our counts](../../code/calc/variants/tables_robust_costs.py). Groups in which fewer than a third are corrupt do better.

Each identified cheater adds the expense of a dispute, and one that lies before the message wastes an entire batch.

Compared with [robust Frazil](../test-hidden/frazil-robust.md), whose preparation uses seeds, this form needs much more traffic in small groups but much less computation per signature. With seeds, each party holds a seed for every set of $`f`$ parties that excludes it, $`\binom{N - 1}{f}`$ altogether. That comes to 735,471 among 25 holders with $`f = 8`$ and 4.7 million among 28 with $`f = 9`$. From a few dozen holders upward, the form on pair keys is therefore the better choice.

## Limitations

The key can be recovered by:

- **any $`f + 1`$ holders** between two refreshes;
- **$`f`$ cheaters with one cloned party;**
- **$`f`$ cheaters in further ways:** with a clone made before either closing, with a clone that retires items on two views, or with a holder's source of random bytes that they knew when it drew its own key and still know in the batch, which gives them its closing strings ahead of time;
- **$`f`$ cheaters with an honest holder's ML-DSA-87 key,** as that key opens all of this holder's pair keys. Keeping that key secret matters as much as keeping the holder's share secret.

Progress requires:

- **a clock, an honest coordinator with hidden coins,** and all honest holders online whenever a release fails or a list is disputed. With $`f`$ cheaters, one late honest holder is enough to block progress and can get other honest holders named. Silence cannot be certified;
- **deterministic code whose results agree bit for bit.** A fault has the same effect as a false message and can open a pair key permanently, after which this party is one of the $`f`$;
- **tolerance of false noise.** Detection comes only from the audit, and a cheater can spoil a number of releases before being caught.

Cheaters are not identified during the set-up of pair keys, the first batch for the packed copy of $`\mathbf{s}_1`$ (unless a dealer provides this copy) or a refresh.

## Credits

[Beaver](../../references.md#beaver) triples provide the random stand-in for the key and the second run. Decoding beyond half the distance uses [Guruswami–Sudan](../../references.md#gs99) list decoding. Replay is taken from [majority Moulin](../test-hidden/moulin-majority-identify.md), and the tags from [robust Frazil](../test-hidden/frazil-robust.md). Credit for the subkeys, the retiring quorums, replay and decoding is given in [names and progress](../../proofs/tables-large-robust.md#credit), and credit for the load and repair is given in [absent holders](../../proofs/tables-large-absent.md#credit). Share refresh follows [Herzberg et al.](../../references.md#proactive-resharing), who adapt it from Ostrovsky and Yung and count a party that is corrupt during the update in both periods. The zero test under a blind is due to [Chida et al.](../../references.md#chida18).

See also: [Frazil for large groups](large-groups.md), [absent holders and repair](../../proofs/tables-large-absent.md), [few signers beside many helpers](large-few-signers.md).
