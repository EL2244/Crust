# Pingo in three rounds

Here we sketch a variant of [Pingo](pingo.md) that sends short proofs with the scores. A group with an honest majority can then usually sign in three rounds after the message rather than four.

## Pingo's signing rounds

Before the message, the signers of [Pingo](pingo.md) prepare a pool of *blocks*. A block holds several attempts, each a nonce to which every signer has committed. After the message, Pingo needs four rounds:

1. The signers open their commitments.
2. Each signer sends a *score* for each attempt, which is its masked part of the joint rejection test. The coordinator adds up the scores and *calls* one attempt whose sum lies in the *window*, the range in which the test passes.
3. Each signer proves that its scores for the called attempt were honest.
4. Each signer answers with its response.

The third round is needed only because a prover waits to learn which attempt passed. Since a proof in Pingo is short and reveals nothing, the prover can instead prove the first attempts of a block right away and send those proofs alongside its scores. Afterwards the coordinator forwards only the proofs it needs, which saves one round. These attempts are termed *eager*, and the block's remaining attempts *lazy*.

## Proving before the call

[Glaze](glaze.md) cannot do the same. Its proofs are large, which limits them to the released attempt. A proof also opens the attempt's *leaf*, the entry of its commitment that holds the direction the signer committed to. Because one mask hides all leaves of a block, opening a second leaf would expose the difference of two directions.

Pingo derives a mask from seeds, with no message needed. Hence every eager attempt receives a separate mask, and opening its leaf discloses nothing about the others. The lazy attempts share one mask, as in Pingo.

## Protocol

After the message there are three rounds, Reveal, Score and Answer:

1. *Pool, Commit and Reveal* follow Pingo, except that every eager leaf has a separate mask. Because the name of the pool fixes which attempts are eager, up to a cap, all signers agree on them beforehand.
2. *Score.* Each signer sends its scores and, for every eager attempt, a proof. In each proof the masks are derived from the seeds and the attempt's index. Otherwise a few proofs from one block would make their owner's scores known, and with enough releases the key would follow.
3. *Answer.* The coordinator calls an eager attempt whose summed score lies in the window and forwards that attempt's proofs. Each signer checks them on shares, tests lengths, paths and the window itself, and sends its part of the keys with its masked response. It answers an attempt at most once. Each call has a view of its own, which names the attempt and fixes the masks of the responses, since two calls on one view would show the difference of two honest responses.
4. *Fall back.* A summed response that misses the verifier's bounds means one extra round, to call another eager attempt that passed. With the eager attempts used up, a lazy attempt is proved and answered over two rounds. A signer takes this step once for a block, also if a test refuses it, since a second lazy leaf would open under the same mask. No attempt proved as eager is proved a second time as lazy. Otherwise its masks would repeat and let an observer deduce the signer's score almost exactly, at which point the rejection test would no longer protect that signer's share in released responses.

In the usual case signing ends after three rounds. Consider seven signers, all active, where an attempt passes with probability $`e^{-1.15} \approx 0.32`$ at the level of [Pingo's row for 7 of 10](../../proofs/pingo.md#7-rows-and-costs). Six eager attempts all fail with probability $`0.68^6`$, roughly one in ten. Hence nine blocks in ten contain an eager attempt that passes, and these sign in three rounds unless the summed response misses the verifier's bounds. Most of the remaining blocks are covered in four rounds by the lazy attempts behind the eager ones.

### Opening leaves before the message

Nothing in the opening of a leaf depends on the challenge, so a signer may choose to send that opening to the coordinator before the message. This step needs no approval, and the reduction loses more with each opened leaf; for this reason a signer may hold at most four blocks of a pool in this way. A signer that drops a block unused does not free that block's place among the four.

## Security

The argument is a sketch. It follows the one for [Pingo's plain form](../../proofs/pingo.md#6-the-theorem) and does not bring eager attempts under Pingo's bound or default form. It is for static corruption, classical queries and ordinary unforgeability. Pingo's reduction replaces each honest proof with masks alone before it examines scores or calls. The reduction is sound only if each mask is opened once and each nonce answers once. Pingo secures both with one call per block. Here both hold attempt by attempt, and each block has one lazy proof. For this a signer keeps in memory each proof that it sent, one mark for each attempt and a count of answers for each block, and a block that it drops stays used up. A block may now release several responses, but no two of them share a nonce, so the losses that the reduction takes on with each release multiply as before.

For a block that signers approve, the masks now have many proofs to hide. In response, the key caps a block at 8 to 24 eager attempts on a ramp key, according to the size of the group, and at eight answers. [The cost model](../../code/calc/variants/eager_proofs_costs.py) computes how much the reduction loses with and without these caps.

Three rules cannot be dropped:

- *Each eager leaf has a mask of its own.* Two leaves under one mask reveal the difference between two directions, and the nonce summed over a few signers then leans along a direction of the key.
- *The last round tests the window.* Each signer tests it on the list of scores that its view hashes, and its pairwise masks read this view. If the test is left out, valid proofs open any attempt, passed or failed.
- *No copy is ever made of a signer's state.* A copy that scores twice proves each eager attempt twice without a call, and the repeated proofs reveal differences of entries. Enough of these attempts expose the shape of the signer's share, which bounds its short remainder, and enough copied blocks, with releases added, then yield the remainder itself. On stock pieces at 5 of 5 with both cheaters active, 1,800 such attempts gave all of the shape<sup>measured</sup>, and roughly a million releases, from around 750,000 copied blocks, give the remainder<sup>estimated</sup> ([leaks](../../code/calc/variants/three_rounds_leaks.py), [regression](../../code/calc/variants/three_rounds_regress.py)). One copy of a signer covers every block awaiting Score.

Pingo's other limits are not lifted. Two concurrent calls may now both sign, and a coordinator can obtain as many as eight signatures from each approved block. With one corruption beyond what the design tolerates, it gets up to eight releases from each approved block.

## Cost and comparison

The variant saves rounds at the expense of bytes. Fewer rounds entail more eager attempts, each with a proof attached. On a ramp key, a signer averaging 3.5 rounds sends close to twice what Pingo sends at [its mean of five](pingo.md#costs) (four when the first block signs), and around two to three times as much at a mean of 3.2. It receives less than half as much again ([cost model](../../code/calc/variants/eager_proofs_costs.py)). Large sizes bring one more drawback: the proofs add work after the message. The round saved is worth having only when rounds are slow.

Local tests, the approach taken by [Rime on a ramp](../test-split/rime-wider.md), are the obvious point of comparison, and they run in three rounds by nature. [The same cost model](../../code/calc/variants/eager_proofs_costs.py) has local tests sending about as little as this variant or less for up to seven signers, and more from nine signers on, because their attempts then grow in number faster than our proofs ([count of bytes](../../code/calc/variants/eager_proofs_costs.py)). [Packed responses, a grid and second listings](../test-split/packed-responses.md) move this crossover. With them in place, local tests send less than this variant on the smaller groups, groups of nine signers included ([costs](../../code/calc/variants/packed_responses_costs.py)). [Frazil](frazil.md), a seed-based design that depends only on the standards, sends less from nine signers on if all key holders do the preprocessing ([its costs](../../proofs/frazil.md#6-rows-and-costs)).

The technique only works with masks that need no message and are each tied to one attempt. It therefore does not, as it stands, apply to [helpers that leave early](pingo-helpers-ahead.md) or to [dealt masks](pingo-wider-check.md).

## Related work

It is common practice to pay for several attempts so that one of them passes in a single pass. [Damgård et al.](../../references.md#dott) and [Mithril](../../references.md#mithril) answer many attempts in one batch. [Quorus](../../references.md#quorus) and [THED](../../references.md#thed) run attempts in parallel and open the first one to pass. [Beskar](../../references.md#beskar) works with an honest majority and precomputed tables, and each of its attempts takes three rounds. The variant described here prepays only the proof.

For $`T - 1`$ cheaters, [Glaze's joint test on samples](../test-split/corner-rounds.md#the-joint-test-with-preprocessed-coins-and-early-proofs) also proves eager attempts, and leaves room in each attempt for one proof.
