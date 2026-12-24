# Yedoma in fewer rounds

Below we show how [Yedoma](yedoma.md) can run with fewer rounds after the message by sending values early, under encryption, rather than withholding them until a consistency check has finished. Familiarity with Yedoma and with [the bound on rounds](../walls/rounds.md) is taken for granted.

A group of parties running Yedoma outputs one signature, with at most $`f`$ of them cheating. When every party follows the protocol and none aborts, the signature is distributed as the standard's, with an error of at most $`2^{-70}`$ for a typical matrix and at the usual pass rate, which is [a premise](yedoma.md). The hash is not programmed in the proof. The reduction is to the standard signer, for every hash function $`H`$ and a typical matrix, and the proof's assumptions are the standards themselves (rung 1).

Yedoma needs extra rounds after the message to obtain this property, and there are two reasons:

- The rejection test accepts only about a fifth of attempts; the failures follow one after another, and each occupies its own rounds.
- A successful attempt is then held up two further times, each time by a check that no party has deviated.

Both kinds of wait disappear in the design that follows:

- Several attempts are grouped into a *block* and run in parallel. Chaining them ensures that none is opened except the first to pass.
- A value is no longer held back until its check completes. The value is sent straight away, encrypted under a key that the check releases only when it passes.

At best, a block that signs is done four rounds after the message, and one that fails after two. The rest is unchanged from Yedoma: $`2f + 1`$ or more parties stay online, and the proof arrives at Yedoma's conclusion.

## Locked openings

Each Yedoma attempt commits to $`\mathbf{w} = \mathbf{A}\mathbf{y}`$, where $`\mathbf{y}`$ is a shared nonce. The first opening reveals the high bits of $`\mathbf{w}`$, which set the challenge $`c`$. The rejection test follows and asks, coefficient by coefficient, whether each is within its range.

The test is arranged in *slots*. A slot fetches the coefficient at a secret position and opens it behind a mask. A second opening by the slot reveals its *verdict*, pass or reject. Verdicts on the low part of $`\mathbf{w}`$ precede those on the nonce. Two further openings follow a full set of passing verdicts:

1. the low part of $`\mathbf{w}`$, masked so that its value stays hidden while the parties can still count the hints carried by the signature;
2. the response.

Neither of the two is released until a *check* is done. A check is a shared value $`\delta`$ that is computed from what the parties sent and vanishes if every party followed the protocol. Within $`\delta`$, each value under test, across all slots and attempts, carries a separate weight that is fixed only after the replies the check tests; otherwise cheaters could arrange for their deviations to cancel and release a response that fails the test. A verdict answers whether a coefficient is in range, a check whether anyone cheated.

These waits are avoided by designating $`f + 1`$ parties as *keepers*. Since at most $`f`$ parties cheat, at least one keeper is honest, and the security argument is built around that keeper.

At every check, each keeper generates a fresh key $`k`$ from the seeds. No other party knows $`k`$, though every party holds a Shamir share of it. The coordinator receives a joint opening of $`k + \lambda\delta`$ from the parties, in which the *blind* $`\lambda`$ is a hidden random value that differs between keepers. With $`\delta`$ zero, the coordinator learns $`k`$; with $`\delta`$ nonzero, it learns a random value instead.

During that same round, each keeper sends its share of the next opening, encrypted under its $`k`$. Once it has a keeper's key, the coordinator can decrypt that keeper's share. The opening is impossible without the shares of all $`f + 1`$ keepers, and the honest keeper's share is one the cheaters do not have. The result is that the opening is revealed only if the check passed.

The word *lock* will denote this construction. [Pingo](pingo.md#conditional-release-of-the-response) opens its response by this mechanism. Sending an opening *with* its check means sending it in the same round as that check, under a lock on it.

- The low part is sent with the check covering every test of its attempt. That check passes only if no party deviated and every verdict was a pass.
- The response is sent with the check that covers the low part.

## Refusal keys and chained blocks

A lock releases a key when its check passes. On a rejection the design needs a key too, so that the coordinator can proceed to the next attempt without waiting a round.

The verdicts of all slots of a test are combined into one field element $`m`$, which is zero on a pass. Each keeper holds another fresh key $`k'`$, and the parties open the product $`k'm`$. The coordinator knows $`m`$, as the verdicts open in the same round. After a rejection it recovers $`k'`$ by dividing by $`m`$. After a pass the product is zero and carries no information. We name $`k'`$ a *refusal key*.

Refusal keys tie the attempts of a block into a chain. From round 3 onward, whatever is sent for an attempt (its verdicts, its locks and its low part) is encrypted under the refusal keys of the attempts that came before it. Verdicts, high bits and the values $`k + \lambda\delta`$ are opened as sums in which each sender supplies a term under pairwise masks. To encrypt one of these sums, all online parties send their terms and each keeper encrypts its own; if the honest keeper's term is missing, the sum is random. With this arrangement a block that signs runs over four rounds:

1. The high bits of all its attempts open, after which each attempt has its challenge.
2. The slots of all attempts open their masked coefficients.
3. The verdicts open, and the low part of each attempt is sent with them.
4. The passing attempt's response is sent with the check on its low part.

Say a block has three attempts, of which the first fails and the second passes. In round 3 the coordinator receives the refusal keys of the first attempt, decrypts with them what was sent for the second, and so learns the second attempt's low part without a further round. Everything sent for the third attempt stays encrypted, as a pass produces no refusal key. One mask for the low part suffices for the whole block, since only one low part is ever opened.

Refusal keys are put to two more uses.

- *Saving nonces.* An attempt that fails on its low part never had its nonce tested, and Yedoma sets aside three polynomials of that nonce for later. Here the whole test runs in one round, so the verdicts are divided into two groups:
  - The verdicts on the low part get a distinct refusal key.
  - The verdicts on the nonce, and their product with the key that chains the block, open only if the low part passes.

  Each keeper also sends the chain key encrypted under the low part's refusal key. This way a rejection of either kind makes the chain key known. A keeper later shown its refusal key for the low part can infer that the nonce's verdicts stayed encrypted. The three polynomials are then reusable under new masks.
- *Hiding the next block.* In round 3 the high bits of the next block go out, encrypted under the refusal keys of all attempts in the current block. They open only if all these attempts fail. After such a failure the next block begins at its round 2, which puts the cost of a failing block at two rounds.

A few cases add a round:

- Behind its mask, the low part locates the count of hints only within a range. If the count is uncertain, the mask is first opened on the coefficients in doubt, and the block lasts five rounds.
- A count over 55 ends the run, and no signature is produced.
- The last attempts of a block may withhold their low part until one attempt is selected. This saves bytes but adds a round.

## With fewer parties online

The four rounds above require either $`3f + 1`$ parties online or a step performed in advance (described below). It comes down to how much a single lock can test.

Because a slot obtains its coefficient and its verdict from products of shared values, a check is quadratic in the shares. When $`3f + 1`$ parties are online, shares may lie on a polynomial of degree $`3f`$. This leaves room for a blind multiplied by such products, and one lock then covers an entire check. When $`2f + 1`$ parties are online, the degree leaves room for no more than a blind multiplied by one shared value, which forces $`\delta`$ to be linear in the shares. This can be achieved in either of the following ways.

- First, a two-round *short check* reduces the products to a few linear values. With it, a block that signs needs [between six and eight rounds](../../proofs/exact-fewer-rounds.md#2-the-steps-that-change), provided the count of hints is not in doubt. A block that fails needs two rounds. It needs one more if the next block's high bits are not sent ahead under refusal keys, and a further one if fetching the coefficients requires a separate round.
- A batch carries out the work in advance of the message. Each coefficient of $`c\mathbf{s}_1`$ or $`c\mathbf{s}_2`$ is an inner product of $`c`$ with a rotated copy of a single polynomial from the signing key. The batch produces shares of that rotated copy at the secret position of each slot, which makes a slot's fetch linear once $`c`$ is public. Its values are also arranged to make the verdicts linear. We refer to this as a *full turn* of the key. This preserves the four rounds but adds bytes to every attempt.

## Security

For static corruption, the argument follows that of Yedoma.

A lock reveals one bit, namely whether it opened. The cheaters already know that bit, whether from how they deviated or from the verdicts. While a lock is closed, the message of the honest keeper is random. A refusal key reveals nothing beyond the verdicts, and Yedoma already keeps those harmless after a deviation. Since the check on an attempt reads the same verdicts as its refusal keys, its low part and its refusal keys are never both revealed.

A *run* means the rounds that follow one request. It follows that a run reveals no more than Yedoma's simulation. There the reduction calls the standard signer at most once per attempt, and programs no oracle.

Reuse is where the key is at risk. The material that may be used again consists of:

- kept nonce polynomials whose verdicts stayed encrypted;
- the attempts of a next block whose high bits stayed encrypted.

A keeper releases such material only when the coordinator presents it with one of that keeper's keys, as proof of what happened:

- A low part's refusal key shows that the verdicts of the nonce stayed encrypted.
- The key of a lock opened by an earlier pass shows that the block ended before the next one was opened.

Until that happens, the keeper does not use this material in any batch or in any other run. As a result, nothing is used twice without the honest keeper.

This step is governed by the following rules:

1. A keeper accepts such a proof only after closing the run, i.e. after it has stopped sending in it. If not, a slot's mask could be paired with two challenges.
2. A proof is valid only for this run. Otherwise an old key could free an attempt whose high bits have been opened.
3. Every online party sends the high bits of the next block. With fewer senders, the set of senders might not include the honest keeper, in which case the bits would be opened.

Each rule stops an attack with one cheater, which succeeds in [a toy](../../code/calc/variants/exact_rounds_inputs.py) when the rule is removed ([Table 2 of the proof](../../proofs/exact-fewer-rounds.md#6-what-dropped-rules-give-away-and-limits)):

- The attack on the first rule also needs two tests on an attempt's state removed.
- Attacking the second rule requires an additional item that waits for the earlier run.
- The attack on the third rule also needs the requirement removed that all keepers be among the senders. It succeeds when the smaller sender set leaves out the honest keeper.

Once its high bits have been opened, an attempt never signs another message, because knowing the high bits enables [the birthday search](../walls/rounds.md#the-collision-search).

## Packed locked openings

In the preprocessing mechanism, several values may be packed into one message, each party adding a share to it. So far in the design, the keepers send the low part and the response whole, keys being held by keepers only.

A message packing $`\kappa`$ values is concealed while $`\kappa`$ honest shares are missing. For this reason $`f + \kappa`$ parties, termed the *guards*, encrypt their shares:

- A guard that is also a keeper uses its keys as a keeper.
- Non-keeper guards use short words, derived afresh for each lock and each round from keys that they share pairwise with the keepers. A word used again under a different lock would open the guard's share under that lock, bringing a refused low part with it. Each keeper sends those words under its lock.

The low part and the high bits sent under locks then occupy less room.

The proof covers messages that are not packed, and the packed form is [a sketch](../../proofs/exact-fewer-rounds.md#4-rows-costs-and-locks-on-slots). Packing introduces its own conditions:

- Which parties will be online must be declared before the message. If fewer parties are online than prepared the batch, packed messages need a further family of keys from the set-up. With $`T`$ parties online, a run packs only if $`2\kappa - 1 \le T - f`$, and packs products only if also $`\kappa \le T - 2f`$. Beyond the first bound, two halves of the honest parties can each open a message, [on two views and under one mask](../../proofs/seed-engine-packed.md#1-slots-and-covers).
- Any packed message that more than half of the honest parties have sent counts as opened, even if the honest keeper has yet to send it. That is why guards also hold back the attempts whose high bits went out under locks, until they have been shown a proof. These high bits, and whatever later blocks send from round 3 onward, must wait as well for one lock on all the masked coefficients of the block they travel with. Absent this lock, a false reply on those coefficients can open them.
- A deviation on one attempt spends the entire block containing that attempt.
- The first high bits may also be packed, after a round of approval or if $`f + \kappa`$ or more parties must approve. They open once all but $`\kappa - 1`$ honest parties have sent, and with fewer approvers these senders might include no honest approver. With no round of approval a message counts as signed after fewer honest approvals.

## Costs and comparison

Larger blocks save rounds and add bytes. In configurations where Yedoma already runs many attempts in parallel, at many bytes, locks spare it many rounds. In Yedoma's configurations with the fewest bytes, locks gain little, if anything. [A count](../../code/calc/variants/exact_rounds_costs.py) sets the two side by side.

The mean tends toward four rounds only for large blocks. An attempt whose high bits have been opened is spent. At a pass rate of about one attempt in five, a first block needs at least eleven attempts to sign nine times in ten. It follows that fewer rounds spend more attempts, with downloads and computation increasing along with them.

[Frazil](frazil.md) improves on both counts, bytes and rounds. After a pass it reclaims the attempts with a coin, drawn after the message, that shifts each commitment. A proof for a [late shift](moulin-two-rounds.md#public-commitment-with-a-random-shift) must program the hash. The present design targets proofs in which the hash is not programmed.

For three parties, [tests on cells](../test-opened/exact-on-cells.md) reach the standard's distribution with a public test. The authors of the published [*Quorus 2.0*](../../references.md#quorus-2) report that it preserves the exact distribution, spending four rounds on every attempt.

## Lower round counts

A proof of Yedoma's kind is impossible in one round. Unless strong unforgeability fails, a classical black-box proof that holds on to the key and programs no oracle [cannot cover one round](../walls/rung-one-costs.md#one-round-signing) in a setting where the coordinator and one of two or more signers may be corrupt. This applies to signers that query the hash, as a random oracle, on fresh messages. Garbled labels map a masked value to its verdict without another round, letting the count approach two:

- [Two rounds on garbled labels](stock-two-rounds.md) is given as a sketch.
- [Yedoma in two rounds](exact-two-rounds.md) averages slightly more than two rounds by means of seeds and a fixed online set.

It seems that three rounds can be reached without garbled labels. The argument below is a sketch.

The low part is held back for the verdicts, the reason being that it must stay hidden until the test has passed. A uniform low part could be opened immediately. [Gyre's second test](../../tour.md#6-testing-in-public) indicates how it can be made uniform.

Scaled by 16, the low part of $`\mathbf{w} - c\mathbf{s}_2`$ passes once through the range modulo $`q`$, in steps of 16. Between consecutive steps, a hidden digit less than 16 fills the gap. The digit must be [exact](../test-opened/exact-on-cells.md#three-changes), in the sense that each residue occurs once for any fixed value of the high bits.

Accordingly, a fresh 14-bit mask replaces Yedoma's. Its four low bits carry such a digit, with ten more bits above them. One value is left over by the steps, and it fails the test for any challenge. At that value, the batch sets the high bits to the digit. If the commitment is uniform, the masked low part is uniform under any key. But the real $`\mathbf{A}\mathbf{y}`$ is not uniform, and the ten upper bits must bridge that gap in each attempt, even the rejected ones.

The masked low part and the slots' masked coefficients are then opened in round 2. Verdicts of individual slots are not opened. Round 3 carries the response, under a lock on the joint verdict. This form has no chain and reuses no nonces, and for that reason several attempts of one block may each give a signature. [Yedoma in three rounds](exact-three-rounds.md) extends it with a chain and with slower attempts at the end of a block, and sketches its security argument.

## Limitations

To Yedoma's limitations, which remain, this design adds the following.

- Cloning or resetting a keeper frees the same nonces and attempts twice. One such copy is enough for $`f`$ cheaters to compute the key. Because the keys of locks do not vary with the view, a reset keeper sends its low part and response on a second challenge under keys that a true run has already made public, and [the key follows from the two pairs](../../code/calc/variants/exact_rounds_limits.py). A cloned or reset guard, perhaps the sole honest guard among the senders, frees each attempt it holds twice.
- A coordinator that stops early spends a whole block. As there is no round of approval, one request can spend every block that it names. No party is identified, and since no honest party sees a verdict after the message, none can count deviations or raise an alarm.
- [The theorems](../../proofs/exact-fewer-rounds.md#3-the-theorem) cover static corruption, classical oracles and messages that are not packed. Yedoma's results on adaptive corruption and quantum queries do not include locks, and streams from AES add a term that grows with the attempts for each signature.
- The other parties send less than keepers do.
- Only if the online set is fixed in advance may the next block's high bits be sent under locks.
- The bytes of a signature must not be used as a seed, an identifier or a cache key, because the coordinator sees all challenges of a block before it selects one.

## Credits

[The proof](../../proofs/exact-fewer-rounds.md#7-credit) cites the sources of locks, refusal keys, blocks and the short check, and points to the closest related constructions. The design builds on [Yedoma](yedoma.md). [Pingo](pingo.md) uses the lock to open its response. The uniform low part of the three-round sketch comes from [Gyre's second test](../../tour.md#6-testing-in-public).
