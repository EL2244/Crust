# Rime in turns

The subject here is Rime in turns, a way to divide the work of [Rime](rime.md) among the signers when at most $`f`$ parties can be corrupt. It extends the form of Rime with [accept bits first](rime-shorter.md#accept-bits-before-responses), in which each signer announces whether its response passes before sending it. Signatures are checked by an unaltered ML-DSA-65 verifier under one long-term key, and the assumptions are those of Rime. [A separate file](../../proofs/rime-in-turns.md) gives the full protocol and its proof.

In Rime the key is split into short pieces, each held by several parties. The cost climbs steeply with the number of signers, since each signer sends commitments and tests the response it computed. Yet Rime's proof goes through with as few as one honest signer in a session. When at most $`f`$ parties can be corrupt, any group of $`f + 1`$ parties contains an honest one. Rime in turns hands the running of Rime to $`f + 1`$ of the signers, the *workers*. The other signers, the *approvers*, merely consent to the message. The set of workers varies from one message to the next.

The key's threshold is $`f + 1`$: any set of workers holds every piece. The number of signers, $`T`$, is a count of approvals and contributes nothing to secrecy, and one corruption beyond $`f`$ surrenders the key in its entirety. A ramp key degrades more gracefully.

## Approval check

Start with a small case: three signers out of five parties, one of them corrupt, with Rime's key for 2 of 5. For one message the workers are parties 1 and 2, and party 3 approves. For the next, the workers are parties 2 and 3, and for the one after that, parties 1 and 3. Each party works on two of every three messages.

Between them the two workers hold every piece of the key, and they could sign with no help from party 3. If one of them is corrupt, the decision would lie entirely with the other worker. The group set the bar at three approvals, and when one party is corrupt, three approvals are sure to include two honest ones. To keep that guarantee, an honest worker has to hold its session back until its approver has agreed.

Rime has a natural waiting point. A Rime signer sends its commitments hidden under a *pad*, a mask expanded from a short seed, and the session can go no further until the signer releases that seed. Rime in turns puts an *approval check* in front of the worker's seed:

- During key generation, each pair of an approver and a worker obtains a shared *pair key*. Both derive from it a 32-byte *approval key*, under a label that encodes the message and records the approver as sender.
- The worker masks its pad's seed with a hash over the session and the approval keys of all its approvers, then sends the result.
- An approver signals agreement by sending its approval key. Until every approver has done so, the coordinator, which relays and combines messages the way it does in Rime, is unable to remove the mask and open the worker's commitments.

An approver answers in the round in which workers reveal their seeds, so no round is added. It reads the message but none of the commitments, uses no randomness and keeps no state. Signing has three steps:

1. Commit, before the message. As in Rime, parties send rounded commitments under a pad.
2. Approve and reveal. The coordinator announces $`T`$ signers, and $`f + 1`$ workers among them. Each approver tests that its host (the machine or program, with its store and all processes on that store, that runs it) approved the message under this key, and then sends one approval key for each worker. Each worker tests that its own host approved the message, that the workers form a set that may work, and that the signer set holds them and has $`T`$ distinct parties of the group, with $`T`$ read from the group's description. The quorum of approvals rests on these tests: without the one on the signer set, the coordinator names fewer approvers and forges. The worker then binds, as in Rime, the message, the workers, and the digests and padded sum of the commitments, and sends its masked seed.
3. Test and respond, as in Rime with accept bits first.

## Share length and covering designs

Only the workers need the key. That leaves the key free to have fewer pieces, so that every worker holds a shorter share.

The unit of a worker's share is one piece. A piece that the worker carries without any co-worker is worth 1. Split evenly among $`k`$ workers, a piece gives each of them $`1/k`$, and $`1/k^2`$ goes into the squared length. The contributions add up to $`m`$. The exponent in Rime's number of attempts rises with the square root of $`m`$, so a smaller $`m`$ makes for fewer attempts.

An example has seven parties, two of them corrupt, and so three workers. Rime's key for 3 of 7 has 21 pieces, matched to the 21 pairs of parties, and each piece is missing from its pair. A worker carries one piece with no co-worker, eight that it splits with one co-worker and six that it splits with both, for a total of $`m = 1 + 8/4 + 6/9 = 3.67`$. Every triple can work with that key. Rime in turns is less demanding. Each signer set only has to contain many triples that can work.

The *block* of a piece is the set of parties that lack it. A family of blocks is fit for the purpose when two conditions hold:

- It is a *covering design*, as the proof needs: every set of $`f`$ parties is contained in some block, and so the corrupt parties always lack at least one piece.
- No block may contain a set of workers: the workers as a group need every piece.

Both hold for the Fano plane. The seven parties go on its seven points, and its seven lines, with three points on each, are the blocks (Figure 1). Three lines pass through a party, and the party lacks their three pieces. Any two points are joined by a line; two corrupt parties both lack that line's piece. Three non-collinear points make a *triangle*, and every triangle can work.

In a triangle, the side opposite a worker is the line through the other two workers. Both of them lack its piece, and so the opposite worker carries it with no co-worker. Two more pieces it splits with one co-worker each, and with both it splits the piece of the line that passes through none of the three. The sum is $`m = 1 + 2/4 + 1/9 = 1.61`$, less than half of Rime's 3.67. On any five points, the triangles can be given weights that make every party work in three fifths of the turns.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/side-fano-turns-dark.svg">
  <img src="../../figures/side-fano-turns.svg" width="640" alt="Seven parties stand on the points of the Fano plane, and its seven lines are the blocks. Workers 1, 2 and 3 form a triangle. Workers 2 and 3 are corrupt and lie on one line, so they lack its piece and worker 1 carries all of it. Worker 1 also carries half of two pieces and a third of one, and lacks three. Below, each part is a square with that side, so the area is the squared length of the share: 1.61 on the plane against 3.67 on Rime's key for 3 of 7.">
</picture>

Figure 1. Every party lacks the pieces of the lines through it. For two corrupt workers this means the piece of their line is missing, and the third worker carries that piece with no co-worker. Underneath, each part of a piece carried by the worker is drawn as a square with that part as its side (1, 1/2 or 1/3), and the squares have total area $`m`$.

A group of 25 reuses this plane and puts a *team* of parties on every point, four teams of four and three teams of three. Team members hold the same pieces, but their seeds and pair keys are not shared. Two corrupt parties occupy at most two points and are still left without some piece.

An *even* load is one in which every signer works equally often. The workers in a turn form a triangle, and no line passes through more than two of a triangle's points, so an even load is possible only if no line holds more than two thirds of the signers. When the three small teams lie on one line, every other line meets it in one point and holds 3 + 4 + 4 = 11 parties, under two thirds of 17, and any 17 parties can [split the work evenly](../../code/calc/variants/rime_turns_rows.py).

The approval keys are derived from the pair keys, and these must be created at key generation. Rime's form with [share estimates](rime-shorter.md#share-estimates) hashes them from the seeds of the pieces. On teams and on smaller covering designs, that breaks the approval check. There the piece of one block may be the only one the corrupt parties lack. An honest party in that block also lacks it, so the corrupt parties hold every seed of that party. They could compute its approval keys and open its check with no help from it.

## Security

The argument tracks Rime's, except that one step is placed elsewhere. For a message that fewer than $`T`$ parties approved, counting corrupt ones, a forgery is bounded as in Rime's weak notion; Rime's released and strong notions hold with their bounds intact ([Theorem 1](../../proofs/rime-in-turns.md#3-the-model-and-the-theorems)). Putting the accept bits first makes an attempt count as released the moment it is announced.

Rime's reduction keeps hidden the piece of a block that holds all corrupt parties. Its simulation of signing programs the hash at the point where the last honest worker opens its pad. Approval checks delay that point until each honest approver of that worker has sent its key, and up to then the worker's masked seed is a uniform string. For a message approved by fewer than $`T`$ parties, corrupt parties included, no programming ever takes place, and a forgery solves SelfTargetMSIS, the same problem on which the proof of ML-DSA is built. A term $`Q_h 2^{-256}`$ accounts for approval keys guessed in $`Q_h`$ hash queries, and adaptive corruption forces a guess of which $`f`$ parties are corrupted.

An approval key does not name a session and has no need to, as it guards no nonce: the worker's binding in step 2 already ties the session. Its sender, though, must be named, because a pair key is symmetric. Without that, the coordinator could ask the honest worker to approve for another pair, and the reply would open the check that protects that very worker.

## Copied workers and bound turns

A worker cloned between rounds can answer two challenges on one nonce, and with help from corrupt co-workers this makes Rime lose the key. In *bound turns*, a sketch that follows Rime's [bound sessions](../../specs/rime.md#8-a-signing-session), the approvers can prevent it.

Before the message is known, each approver issues a fresh *handle*, a public string that the workers hash into their nonces. The approver stores the handle in memory and binds it to one session: its reply names that session and consumes the handle. Commitments name both the signer set and the workers. For a nonce to open on a second session, each honest party in the signer set, approvers included, must then bind its handle twice. Any set of $`T`$ signers contains at least $`T - f`$ honest parties, so the key is secure unless $`T - f`$ or more honest parties are at some point cloned or repeat their random bytes in signing. Cloning during key generation falls outside this guarantee.

A few rules underlie the claim. The group's description fixes the form for the life of the key, and no request names it. Workers tag and mask one another's seeds in the manner of bound sessions. To each worker an approver sends a tag and a mask in place of the approval key, still only on a message that its host approved. Both are derived from the pair key that the two share, with the approver as sender and under a label computed by hashing the key's identifier, the message, the session, the signer set, the workers and all $`T`$ handles. A worker's seed goes out under all the masks, and the worker replies only after testing a tag from each of the other signers. Until these tests pass it keeps secret its seed, its pad and commitments, the masks on its seed and the tags that it expects, and an approver likewise keeps its masks and tags secret. An approver spends its handle before running any other test, checks that the handle appears at its own rank in the list, and discards its reply and its states if its next handle is the one that it served. It repeats a reply only as stored bytes and only to the same request. A worker applies the same rank check to its handle. Into its nonces it hashes the signer set, the workers, the handles, the number of attempts and fresh bytes, holding on to these values, and into the session's name it hashes both sets and the handles. It runs the tests of step 2 on both sets at Commit, and at Reveal it tests that they are the kept ones. In [a toy model](../../code/calc/variants/rime_turns_toy.py), a cloned worker discloses the piece that the corrupt party is missing, and with it the key, if any of the following happens: an approver leaves out one of its three rules or its tag; the label omits the session, the signer set or the handles; the nonces omit the signer set or the handles; or the worker adopts a new signer set after Commit. Leaving the message out of the label leads to a forgery.

## Cost

The advantage shows in the *load*: the fraction of messages on which the busiest signer works, for the worst signer set. Rime in turns divides the load without reducing the total: summed over all signers, the traffic equals what $`f + 1`$ signers of Rime send. For any one signature, a worker carries the full cost of Rime, unless sessions for several sets of workers run concurrently. With nothing keeping count of turns, a coordinator may also load any party of its choice.

[Theorem 1](../../proofs/rime-in-turns.md#3-the-model-and-the-theorems) covers up to four corrupt parties. Using the scheme makes sense with two or fewer, and with three when $`T`$ greatly exceeds $`2f`$. The chief alternative is [Rime on a ramp](rime-wider.md#a-ramp-key-under-an-honest-majority), in which all signers work and the key is hidden by several honest nonces in combination.

There are two kinds of piece. *Stock pieces* are secure under the lattice problems underlying ML-DSA-65 (rung 2). [Gaussian pieces](rime-shorter.md#rebalanced-key) reshape the key by moving width from $`\mathbf{s}_2`$ to $`\mathbf{s}_1`$ and send less, but they assume MLWE at another distribution (rung 3). According to [a cost model](../../code/calc/variants/rime_turns_costs.py), with four rounds and two corrupt parties or fewer, the busiest signer on Gaussian pieces sends less than on the ramp, or about as much. Stock pieces, in the same model, often send more than the ramp does, and for $`T = 2f + 1`$ with at least three corrupt parties the ramp is cheaper.

Using a shared seed, a pair of signers can also act as one signer. At four rounds this is the poorer choice: a pair can test only the pieces held by both of its parties. Pairs are worth it under [one joint test](../test-hidden/glaze-committees.md) when a pool of secret coins has been prepared in advance, and, with one corrupt party and about three rounds, in [Ogive](../test-hidden/ogive.md), which hands back unused commitments so that they do not go to waste.

## Limitations

- A cloned worker leaks its share, unless the group takes bound turns (a sketch).
- One approval can produce several signatures on its message.
- Like Rime, the scheme identifies no party after an abort and supports neither refresh nor resharing.
- For the 5-of-5 key whose covering design has four blocks, two corrupt holders of a piece can [spoil the key](rime-keys.md#attacks-by-corrupt-parties-on-key-generation) during its generation. With one copy of an honest dealer's key-generation run, they can also plant their own key.

## Related work

Workers that act only after approvals arrive are a case of [gated servers](../test-opened/stateless-helpers.md#servers-behind-an-approval-check). This pattern is known, and [Lindell](../../references.md#lindell19) identifies its weakness: a breach of all workers bypasses the approvers. The same weakness applies to this design.

Two other designs rely on the same approvals. [Two halves](two-halves.md) puts the approval check on two fixed servers and has a variant in which one holder works in turn. [Graupel by turns](../test-hidden/graupel-turns.md#active-sets-under-an-honest-majority) puts it on the check that Graupel already has.

Rime in turns has workers drawn from any signer set, an approval check that adds no round and keeps the bound of Rime's weak notion, and covering designs chosen for short shares. [Del Pino et al.](../../references.md#depnp25) put short shares on a ramp, in a signature that has a custom verifier instead of the standard one.

[Our security notion](../../proofs/rime-in-turns.md#3-the-model-and-the-theorems) implies that of [Shoup, 2000](https://doi.org/10.1007/3-540-45539-6_15) (section 1), in which $`T - f`$ honest parties must approve. It has the same structure as TS-UF-1, the notion of [Bellare, Tessaro and Zhu](../../references.md#btz22), which allows up to $`T - 1`$ corrupt parties while ours allows $`f`$. Shoup shares the key at threshold $`T`$; ours has threshold $`f + 1`$.

The idea of placing pieces on the complements of a covering design is due to [Micali and Sidney](../../references.md#ms95). [Benhamouda et al.](../../references.md#gprss) use covering designs to cut the number of seeds. The load follows the definition that [Naor and Wool](https://www.wisdom.weizmann.ac.il/~naor/PAPERS/quor.pdf) give for quorum systems. Teams on the plane resemble the constructions of [Malkhi, Reiter and Wool](https://arxiv.org/abs/cs/9908011) (section 6). Short replicated pieces with local rejection originate in [*Finally!*](../../references.md#finally) and [*Mithril*](../../references.md#mithril). The masked seed of the approval check reuses the mechanism of Rime's bound sessions. [Committee signers](committee-signers.md) also cover the corrupt sets. In that design, however, several parties derive one nonce from a shared seed, while in this one the workers rotate.
