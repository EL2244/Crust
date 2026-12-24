# Identifiable abort in unaided Moulin

An optional extension, described on this page, adds identifiable abort toward an honest coordinator to [unaided Moulin](moulin-unaided.md). With it, the coordinator identifies cheaters and shuts them out, and signing goes on until fewer than $`T`$ honest parties are left.

## Motivation

In unaided Moulin a failed attempt points to no one: one cheater can spoil every batch it joins and stay unidentified. With eight cheaters at 17 of 25, only one signer set in a million is free of them, and the group would have no way to find that set except by trying.

[ROAST](https://eprint.iacr.org/2022/550) deals with this in another way. Its coordinator, on learning who spoiled a session, drops that party and starts over, and the group loses one session per cheater. Convincing the coordinator is all the verdict must do. The extension brings verdicts of this kind to unaided Moulin.

## Relevant parts of unaided Moulin

An attempt is one nonce used with one challenge, and signers prepare attempts in batches. The [preprocessing](preprocessing-engine.md) computes on random masks, not on the signing key. Its *final check* proves in one go that each value opened so far was correct. Loading the key waits for this check: each party brings its key share in under the masks, which hide it from then on.

Each party's message consists of its share plus pads, streams that cancel in the sum across all signers. Every pair of parties holds a stored key and derives from it pad keys for each run, none of which is used outside its run. Parties echo the messages they receive. In unaided Moulin these echoes are tagged under pairwise keys.

The nonce is generated modulo a 44-bit prime $`P`$. For the move to $`q`$, each party [scales its share, adds its dither and rounds](nonce-from-signs.md#modulus-switching-on-additive-shares). The dither is noise that a party keeps secret and adds to its part of each nonce. The rejection test outputs a hidden accept bit $`b`$. In the last round each party sends its share of the response $`\mathbf{z}`$ under [conditional release](cover.md), a MAC-built mask that vanishes on a true pass and not otherwise.

Two features stand in the way of identifying a culprit. One is conditional release, under which a failed attempt comes out as noise, whether the test rejected it or a lying cheater spoiled it. The other is that no share of $`\mathbf{z}`$ is covered by a MAC.

## Signed messages

A tag under a pairwise key can be checked by its receiver only, leaving a coordinator unable to tell a false tag from a false complaint. The extension answers this with signatures: each party holds an ML-DSA-87 key for each committee and uses it to sign its echoes, the hashes of its pad keys and the entries defined below. The coordinator records a signature only after verifying it. The reason for taking the larger parameter set is that the argument loses a factor in the number of honest keys, of which there is one per party and committee. A signing key that has leaked counts as a corruption.

## Structure

The final check divides each run in two. With the key not yet involved before the check, a failed run can be opened and replayed. After the check the key lies under the masks, so no opening is allowed, and each party must instead be able to prove what it sent.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/moulin-identify-dark.svg">
  <img src="../../figures/moulin-identify.svg" width="640" alt="The two halves of identifiable abort in unaided Moulin. Before the final check a run has not touched the key, so after a failure each party opens its replay seed, and the coordinator replays each party. At the check a party signs and erases its seed. After it no seed opens: an attempt gives a signature, a rejection that a second check value confirms, or an audit in which each party proves that its messages fit its committed shares.">
</picture>

**Figure 1.** Replay resolves a failure before the final check, and proofs resolve it after.

### Replay before the final check

All the coins a party uses in its preprocessing are derived from one *replay seed*. When the run begins, hashes bind the seed and the run's pad keys.

On a failed check, every party sends its seed and its pad keys. The coordinator reruns each party, with the messages that party received as input. The first message that does not match its replay identifies who sent it.

The seed is subject to three rules.

- It is tied to the session. The derivation of the seed includes the session identifier, which keeps a replay from opening anything in another session.
- It cannot be chosen. Even in an honest run, the checks a party makes on its own values occasionally fail, and a replay confirms such a failure without blaming anyone. It must be impossible for a cheater to select a seed under which its own checks fail. An extra round prevents this: after the hash of the seed has been sent, the coordinator sends a coin in that round, and every coin of the party depends on it.
- It is kept apart from the key. The seed determines the masks, which will later conceal the key. No party ever both opens its seed and signs the last echo of the final check. Before a party opens its seed, all parties of the session must have signed that they abandon the run. A party signs either this abort or that last echo, never both, and when it signs the last echo, it erases its seed. Without all those signatures the key is not loaded, so a disclosed mask and the key are never combined.

A key generation involves no earlier secret. An added empty echo comes just before storage and takes the place of the last echo of the final check in these rules, so the run can be replayed up to that echo and never after it.

### Proofs after the final check

In a batch, a party commits to every value it will keep. These are its shares of masks, of MAC keys and of products, and its dithers. On receiving its shares of the signing key, it committed to them the same way. Lattice commitments are used for all of these. A party sends just the hashes of the commitments, and produces the commitments themselves when asked.

For masks, MAC keys and products, the commitments are tied to the run by sums. From every such block, a random combination of its values is opened under a mask that has no other use, and the final check verifies that these sums are correct. Once every party has later proved that its share of such a sum matches its commitment, the committed shares add up to the correct values. The commitments on the signing key's shares are tied by the checks of the session that created those shares. The seed behind them is as secret as the share and is erased with it. A party keeps the record of that session (the hashes of these commitments and of the pair keys) from its own run alone, and before it loads the key it forms its commitments again and stops unless they meet the recorded hashes. Commitments under different records on one seed give linear equations on the share, and a foreign record makes honest peers open true pair keys. The dithers are tied by no sum.

For an attempt after the final check that fails and has to be explained, the coordinator issues an *audit*. An audit specifies either the loading of the key or a set of attempts, and carries the hashes of two fresh coins of the coordinator. The first coin gives random weights, common to all parties wherever a pad enters, and the second gives the challenge of the proof. The coordinator opens them in turn, and each party tests each coin against its hash. Every party responds with its commitments and a zero-knowledge proof that the weighted sum of its messages is equal to the same weighted sum of its committed values. A party is excluded if its proof fails.

Shares are covered by that proof; pads are not. Pads are handled through *entries*. For every peer, a party states an entry: the weighted sum of the pair's pad streams under a one-time mask that only those two parties know. Each party signs its list of entries, and both members of a pair are expected to state the same entry. If the two entries disagree, the key stored for the pair indicates which one is false. A party opens that key only upon being shown its peer's signature on a false entry for that same audit, or on a false hash of their pad key for that same run. Two honest parties agree on their entries, having signed the same audit, and false entries between two cheaters cancel in the sum and hide nothing.

## Issues specific to ML-DSA

### Distinguishing honest rejections from lies

In conditional release the check value is zero only if the opened values were all correct and $`b`$ was 1. The extension introduces a second check value, $`\delta_0`$, built by the same recipe for the opposite claim. This value is zero only if the values were correct and $`b`$ was 0. Each party sends its share of $`\delta_0`$ in the final round of the attempt.

If an attempt reaches that round and no signature comes of it, the coordinator sorts it into one of three classes.

- A zero $`\delta_0`$ marks the attempt as a *rejection*, and the coordinator issues no audit. The shares of $`\delta_0`$ travel under pads and the coordinator tells their sum to nobody, so a lie could pass for a rejection only if the cheaters guessed a MAC key.
- A nonzero $`\delta_0`$ together with a response that is far off leads to an immediate audit.
- Attempts outside these two cases are *suspect*. Such an attempt results from a lie by someone, or else from a test that accepted, followed by a response that came out too long or needed too many hints. Nothing short of an audit tells these cases apart. An audit excludes a cheater or clears the attempt, and after a clearance the batch proceeds.

### Rounding

Switching to modulus $`q`$ includes a rounding step, and no linear proof can follow it. In an audit the party also discloses the residue cut off by its rounding. The switch is thereby reduced to one linear relation modulo $`P`$ and one modulo $`q`$. With a dither much wider than the rounding step, the residue is almost uniform and discloses nothing about the share.

A second rounding needs attention. Each party rounds its part of $`\mathbf{w}`$ to 14 bits, and the errors of honest parties cancel on average. An audit ties the sum of the committed shares to the correct values but says nothing about the individual shares. Cheaters could rebalance shares within their coalition until their parts all round the same way. Such alignment widens the gap between the rounded $`\mathbf{w}`$ and the verifier's value, and uses up hints. Public offsets that are drawn after the commitments and cancel out in the sum restore a uniform distribution to the shares. With the offsets applied, an attempt on correct values and correct dithers has the distribution of an honest one.

### Dithers

The dither is not authenticated by any MAC. As audits establish linear relations only, a cheater could commit to a non-Gaussian dither. Proving each dither short would not suffice. Cheaters could keep their dithers at honest length but align them, so that the sum widens by a factor of $`f`$ as opposed to $`\sqrt{f}`$, where $`f`$ is the number of cheaters. They could also put all the length into one coordinate.

Each party commits to four dither sets, each generated from a seed it committed to at the outset. The coordinator opens three, picked at random, and the unopened fourth is the one used. A party sends the three seeds once, and the fourth leaves only in a replay: with it, audits of accepted attempts give equations on the stored share. A false set is used with probability 1/4, and in that event it can spoil the whole batch with no verdict reached.

A [resharing](moulin-keys.md) that converts shares to modulus $`q`$ masks the key with wide integers drawn independently by each party. The same four-set procedure governs these masks.

### Rules of an audit

A corrupt coordinator issues audits at will. For that reason a party observes the first five rules below, and an honest coordinator observes the sixth. [A toy](../../code/calc/variants/moulin_late_inputs.py) tries the moves against these rules, including the case where a party tests consent only in the final round.

- The shares of $`\delta_0`$ travel in the last round and no earlier. Their sum shows $`b`$.
- An audit may refer only to attempts for which the party has sent the last round, and a request that stops sooner has its check shares and responses erased. Where these limits are broken, an early audit puts into the coordinator's hands the value that cancels the mask of conditional release. A rejected response then opens, or a message gets signed although consent to it was never given.
- An attempt receives one audit, and if that audit fails the attempt carries its mark from then on. A party waits to show residue and response until its own values appear in what the coordinator returns and the shares of the check value add up to zero. Skip either check and a rejected response becomes visible. The party answers the challenge of its proof one time only, because two answers open its committed shares.
- The audited equations are derived by the party itself, from the audit and its own messages, and the party tests that the listed digests all equal its own. It opens a stored pair key only against its peer's valid signature, on the digest that it signed itself, and against an entry that this key demonstrates to be false. With any one of these tests absent, the coordinator obtains the key of two honest parties. A pair that has no entry in the audit, such as two new parties of a resharing, opens no key, and a dispute on the hash of a pad key is open to pairs of signers only.
- An audit belongs to one batch or resharing, each of its steps refuses the state of another session or party, and it targets either the loading or attempts, never both. A signer acts on an audit of the loading only after its final check, while waiting for the reply to an echo of opened values, and a party that receives a share acts on it only after that check and before it stores. The audit closes the run, and a party repeats the test of its digests before it answers. These limits force the two sides of a pair to agree on the equations, and any disagreement between them opens the pair's key.
- The coordinator goes on with a request only when all signers have told it of their consent, and it uses these consents up with the request. Otherwise an honest refusal counts as absence.

## Guarantees and cost

The guarantees that follow are given as a sketch. Signing continues when up to $`\min(N - T, T - 1)`$ parties cheat (8 at 17 of 25). Each cheater wastes one session, and there is no need to search over sets of signers. For classical adversaries that corrupt statically, and with respect to an honest coordinator, an honest party can be found guilty only through a hash collision, a guessed coin, a failed decapsulation or signing, or a random draw cut short. A false proof is accepted only if the random weights or the challenge of the audit is guessed, and the coordinator opens these after the values that they test have been bound.

Before the message, the extension costs one extra round. After the message, its only additions are audits of suspect attempts, and the coordinator decides how soon to run them. Honest suspect attempts being rare, audits are sparse across a batch. Most of the work falls on the coordinator. It recomputes three of each party's dither sets in each batch, runs the code of one party to carry out its checks, and in a replay does one batch's work for each party.

### Unforgeability

Seed requests and audits must both be harmless, since a corrupt coordinator can issue either at will. A seed is opened before any key is loaded, and only once all parties have signed to abandon the run. A party reveals its residue and response only when all signers have signed the audit on equal views and it has seen for itself that the shares of the attempt's conditional-release check value sum to zero. These rules restrict opening to accepted attempts on correct values. The only information in $`\delta_0`$ is $`b`$, and the round in which it appears releases $`b`$ in any case.

Under these rules the argument, a sketch, gives unforgeability against the coordinator together with $`T - 1`$ corrupt parties, matching unaided Moulin. The claim is for the standard key and dithers and for classical adversaries. It is for static corruption, and reaches adaptive corruption by a guess of the corrupt set, for keys stored by a party that is never corrupted. Honest parties are assumed to run one program without faults. On top of these conditions come three assumptions:

- ML-DSA-87 for the signatures (a standardised scheme);
- ring-LWE in degree 8,192 for the commitments (another studied problem);
- the PRF, modelled as a random oracle.

## Limitations

### Scope of a verdict

A verdict has only local weight. It convinces an honest coordinator with authentic private links, fresh coins and deadlines; ROAST, for its part, needs no clock. A third party is given no reason to believe it. The goal of [a sketch with certificates](moulin-unaided-named.md) is to convince third parties, except where silence is concerned.

There is no verdict for silence or for refusal. A cheater can go quiet without leaving evidence. Each party must give the coordinator its consent to the message before a request. The identity of a party that withholds consent, or turns down a session at its start, is known, but an honest party may do the same. That is how a cheater can waste batches, or block a key generation or a resharing.

The extension cannot work without $`T`$ honest holders of the key. Both progress and verdicts on lies about a stored share survive $`f \le \min(N - T, T - 1)`$ cheaters, where $`f`$ includes, besides cheaters, any honest parties that leave a session. Findings that implicate $`T`$ or more parties at once produce no verdict, because the corrupt parties number at most $`T - 1`$. One consequence is that if $`T - 1`$ cheaters fall silent each time the one honest signer leaves, no party is excluded and the number of false dither sets that escape detection has no bound. A signer running on the coordinator's machine is counted in the $`T`$, because it is the only party still present when a link is cut. A restart of the coordinator ends its sessions without a verdict.

### Undetected misbehaviour

The probability that a false dither set gets used is 1/4. When batches run one at a time, $`f`$ cheaters end at most $`f`$ batches by being excluded, and on average at most $`f/3`$ more escape detection. Both figures increase with the number of batches run concurrently. As soon as audits have cleared more attempts than honest chance accounts for, the coordinator abandons the batch. The sketch with certificates uses [a public random rotation](moulin-unaided-named.md#forcing-the-dither) after the commitment, and a proof after a failure, to close this gap to within a slack whose bound is loose for large sets.

A cheater can nudge its part of $`\mathbf{w}`$ during loading. The affected attempt fails the way an unlucky honest one does, and a coordinator that holds off auditing until four attempts look suspect loses up to three attempts per batch without the cheating being detected.

### Wrongful exclusion

An honest party that is late or restarts is handled as absent; one whose program behaves differently on a rare input is convicted by a replay. An exclusion is permanent, since a cheater could also claim a restart. The coordinator stores each exclusion durably before it opens a further session and never loads an older image of this store, which would readmit a cheater. Where $`N - T`$ cheaters take part, wrongly excluding one honest party leaves too few parties. In a key generation or resharing, the exclusion of a party due to receive a share forces a new committee.

### Faults and cloned state

A random source that repeats, or a process that is cloned, causes a party's seeds to recur. On condition that a second honest signer's random source does not repeat and its process is not cloned, the recurring seeds are kept closed by echoes, committed coins and the signed abort. This argument is a sketch, and four rules underpin it: the session identifier is an input to the seeds, the seeds of the three opened sets are released only after an echo on the choice of sets, hashes bind both coins of an audit when it starts, and a replay seed is sent only after all parties have signed the abort. [The attacks these rules counter](../../security/randomness-other.md#unaided-moulin-with-identifiable-abort) explain why each one is necessary. A fault can also cause harm of another sort. One wrong bit in an honest party's signed entry is enough to make that party's peer send the pair's stored key to a coordinator that may be corrupt.

### Adaptive corruption

An audit puts each party's residue and response in the open, and [unaided Moulin's adaptive proof](../../proofs/adaptive-moulin-unaided.md) has no way to explain them after the fact. In its described form the extension reaches adaptive corruption only through [guessing the corrupt set](../../proofs/adaptive-tools.md#3-guessing-the-set). Each committee requires that guess, and it serves only keys stored by a party that is never corrupted. When the extension is not added, unaided Moulin has no need of that guess. Two changes are meant to remove it. The first restores, this time under a commitment, the pad that unaided Moulin places on the nonce and that the extension drops. It also equips each share of a check value in an audit with a pad stream unique to that share. The second makes an audit the final step of its session, and a party shows its commitments only in the step that erases their openings. Once the pad is in place, the values an audit shows no longer settle a party's share of the nonce. After the erasure, a later corruption finds nothing that can open a commitment already shown. These two changes are only sketched, and they are aimed at corruptions that reveal a party's current memory and nothing more.

### Other forms of Moulin

The extension does not work for [blocks](block-sessions.md) or for [a long-lived preprocessing key](moulin-lasting.md). In the second case, the seeds of a replay would give equations on that key.

## Related designs

An honest majority spares [majority Moulin](moulin-majority-identify.md) both commitments to shares and proofs. Each later message being a Shamir share, a lie is an error in a Reed-Solomon codeword; decoding locates the error once enough parties participate.

Two designs that tolerate $`T - 1`$ corrupt parties identify cheaters to third parties as well as to the coordinator. These are [forced draws](../test-split/rime-forced.md) and [Glaze on samples with names](glaze-lasting-forced.md), which use ML-DSA-87's verifier with a narrower key (ML-DSA's lattice problems at other parameters) and record silence on a public bulletin board.

The page on [cheaters](../across/cheaters.md) weighs these approaches against one another.

## Prior work

Blame by replay is patterned on [Ishai, Ostrovsky and Zikas, 2014](https://eprint.iacr.org/2015/325) and on the vindicating release of [Cohen et al., 2024](https://eprint.iacr.org/2023/1136). The commitments on SPDZ shares are those of [Cunningham, Fuller and Yakoubov, 2017](https://eprint.iacr.org/2016/611), in the lattice form given by [Rivinius et al., 2022](https://eprint.iacr.org/2022/436). [ROAST](https://eprint.iacr.org/2022/550) had the idea of excluding an identified cheater and restarting. The pairwise authentication of [Baum, Orsini and Scholl, 2016](https://eprint.iacr.org/2016/187) and [Baum, Melissaris, Rachuri and Scholl, 2024](https://eprint.iacr.org/2023/1548) is another route, which gives agreement among all honest parties.
