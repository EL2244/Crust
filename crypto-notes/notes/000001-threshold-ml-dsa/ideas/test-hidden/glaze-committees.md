# Glaze on committees: a joint rejection test for three signers without proofs of scores

The variant of [Glaze](glaze.md) set out here is for three signers, at most one of them corrupt. Like Glaze, it runs a single joint rejection test. Glaze's proofs give way to comparisons between pairs of signers, and each signer sends only half of each message. [Ogive](ogive.md) descends from this design.

Signatures are meant for the ML-DSA-65 verifier of FIPS 204, with no modification, under one long-term key. Any three of the $`N`$ parties can form a signing set. The corruption budget is one party among all $`N`$, plus the coordinator.

## Background

An ML-DSA signer draws a nonce and answers a challenge, and the response goes out only if a test on it passes. One nonce and one challenge, taken as a pair, form an attempt. Where the key is shared among several parties, each holds a part of the nonce and a part of the response, and no part can be left out of the test.

Rime and Glaze part ways here. Rime has each signer test its own part. Glaze assigns each part a score, the logarithm of the ratio that Gaussian rejection sampling tests, evaluated on that part. The signers then run one test on the sum of the scores. Fewer attempts are needed for one joint test than for several local ones, and Glaze's saving comes with a proof from each signer that its score is an honest draw.

For three signers of whom at most one is corrupt, comparisons can do the work of these proofs. Each pair of signers draws a piece of the nonce from coins the two have in common. That way every score is known to at least one honest signer, who detects a false score by comparing. The replication has a second benefit, less communication: every piece has two holders, so a signer sends only half of a commitment and half of a response.

## Key and nonce shares

The key is the one Rime uses for 2 of $`N`$. It is the sum of $`N`$ pieces $`\mathbf{p}_1, \dots, \mathbf{p}_N`$, and party $`u`$ holds all of them but $`\mathbf{p}_u`$.

Every pair among the three signers makes up a group. The group without signer $`m`$ is given $`\mathbf{p}_m`$, a piece its two members both hold. Pieces belonging to non-signing parties are split three ways, a third to each group. If parties 1, 2 and 3 of five sign, group 12 is given $`\mathbf{p}_3 + (\mathbf{p}_4 + \mathbf{p}_5)/3`$, and the shares of the three groups sum to the key. Either member of a group can compute the group's share, and the two expand its nonce from one stream.

A corrupt signer, if there is one, is a member of two groups, whose nonces and scores it knows. The group it is not in is formed by the two honest signers. That group's values are hidden from the adversary, and that group is given, in full, the piece the corrupt signer lacks.

Two scores in the adversary's hands are harmless, provided both are honest draws. The signers see to this with a joint random label. They produce it by a commit-and-open coin toss and feed it into every stream as an input. In addition, every stream that an honest party shares, it expands itself.

Pools work as in Glaze: attempts are prepared in them ahead of use. A corrupt party is not stopped from dropping pools and attempts it dislikes, so the proof counts every prepared attempt. The coin toss for the nonces is the final opening. Because of this, no attempt counts until the work of its pool is over.

## Coded halves

At two points in a session the coordinator needs a sum of three vectors with one from each group. This happens first for the rounded commitments and later for the responses. The vectors of groups 12, 23 and 31 are written $`a`$, $`b`$ and $`d`$, and each of them is divided into a half I and a half II. Each signer knows two of the three vectors, and sends one sum of halves of those two:

| Signer | Sends | Enters the sum of half |
|-|-|-|
| 1 | $`a^{\rm I} + d^{\rm I} - d^{\rm II}`$ | I |
| 2 | $`a^{\rm II} + b^{\rm II} - b^{\rm I}`$ | II |
| 3 | $`b^{\rm I} + d^{\rm II}`$ | I and II |

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/side-coded-halves-dark.svg">
  <img src="../../figures/side-coded-halves.svg" width="640" alt="Three signers stand at the corners of a triangle, and each side carries the vector that its two ends know, cut in halves I and II. Each signer sends one sum of halves that it knows, half a vector long. Signers 1 and 3 add up to half I of a + b + d, since half II of d cancels. Signers 2 and 3 add up to half II, since half I of b cancels.">
</picture>

**Figure 1.** Each message is half a vector long and is a sum of halves that its sender knows. Signer 3's message goes into both sums. The masks are not shown.

When the messages of signers 1 and 3 are added, $`d^{\rm II}`$ drops out and the result is $`a^{\rm I} + b^{\rm I} + d^{\rm I}`$. The messages of signers 2 and 3 add up to the corresponding sum for half II, since in their case $`b^{\rm I}`$ cancels. The coded halves need no division, so they work the same way on responses modulo $`q`$ and on rounded commitments modulo 1,024. In total the three messages are one and a half vectors long. By comparison, the two signers of Rime send two whole vectors.

The three messages tell half a vector more than the sum does. A corrupt signer knows that half already. On responses, the three signers share a mask, and it shields that half from a corrupt party outside the signer set.

## The rejection test on a grid

Like Glaze, we pad the score of each group: the pad makes its deviation equal to a public value $`B`$. After padding, the score has a distribution that does not vary with the key, so it may be revealed in an attempt that is not released. The symbol $`\hat\theta`$ means a padded score, and $`\Lambda`$ is the level against which the scores are measured once summed. The test compares the sum with a secret exponential variable and accepts with probability $`e^{\sum \hat\theta - \Lambda}`$.

Glaze makes that variable out of a solved table. Our comparison instead runs on a grid of step $`\ln 2/32`$, and each group deals locally with the part finer than one step. Working in steps, a group subtracts its padded score from a third of the level, adds a random fraction of a step and rounds down. The integer so found is the group's count. The random fraction is drawn as one minus an exponential variable truncated to one step. With this choice, the rounding leaves the mean of $`e^{\hat\theta}`$ exactly as it was. Both members of a group compute the count with [one integer program](../../proofs/glaze-committees-integers.md#3-what-it-serves) and agree bit for bit; the theorem assumes this program, and an error in it leaves no trace in signatures.

The secret variable is $`E`$, a geometric integer of nine bits (ten on stock pieces from $`N = 13`$). Up to the maximum of $`E`$, every 32 additional steps halve the probability that $`E`$ reaches them. The signers open $`E`$ less the three counts, and an attempt passes if the opened value is at least zero and below a public bound. The geometric distribution is memoryless, and on a pass the opened number is accordingly geometric again. It reveals nothing about the counts unless they sum to less than zero.

## Generating the secret variable

The three signers precompute $`E`$ by multiparty computation on replicated bits, with two of them holding each bit. A multiplication costs each signer one bit. The low five bits of $`E`$ are drawn with an alias table (a sampler for a distribution given as a list, which picks an index and tosses one biased coin), and the high bits with a chain of fair bits. After sampling, adders add the mask of each group. $`E`$ is thereby opened under the three masks, and the count of each group is later sent under the same group mask. Every party proves its bits to the other two by means of [Nunatak's check](../test-opened/nunatak.md#secure-addition-of-the-indices). A pool stores 16 to 4,096 of these numbers and is reserved for one signer set.

## Signing

One round of a session precedes the message, and three follow it.

1. Commitment (before the message). The signers each send their coded half of the rounded commitments, masked, and a hash that commits to the seed of the mask.
2. Reveal. If a signer approves the message, it binds the message and the masked sum of commitments together. It sends the seed of its mask under gates. These are keys from the other two signers, and each of those two reveals its keys only when it binds the same session. The gates ensure that the commitment $`\mathbf{w}`$ is opened only after three approvals, with a corrupt signer counting toward the three. Each of the other two signers also receives from it a tag on the session.
3. Scores. A signer checks the two tags it received, and that each of the three seeds, its own too, opens its commitment; otherwise one nonce can meet two challenges. It then derives the challenges. Within each group one member, the leader, sends the group's count under the group's mask, nine or ten bits per attempt. Because $`E`$ was opened by the pool under those same three masks, the leaders' values give $`E`$ minus the three counts.
4. Response. The coordinator picks an attempt and sends the list of its three numbers. A signer can compute two of the numbers itself. It matches these against the list and confirms that the sum passes. It sends its coded half of the response under two seals, which are masks whose keys the other two signers send, and attaches its keys for the seals of those two. All keys are derived from the three numbers, so unless every honest signer accepted the same numbers, nothing is opened.

Glaze's proofs are replaced by the comparison in step 4 and the seals.

## Security

Like the one for Rime, [the reduction](../../proofs/glaze-committees.md#4-the-model-and-the-theorem) hides one piece. The counts known to the corrupt signer, which are those of its two groups, are held fixed. If the attempt passes, the probability masses of the opened number and the hidden response do not exceed the ideal masses, and those are independent of the key. If it does not pass, the opened number follows a padded score with a key-independent distribution.

The two cases can together have mass greater than one, and a weight bounds that total. Unless the known counts nearly pass on their own, the weight is near one. Those counts are forced to be honest draws by the coin toss for the label. With the counts drawn honestly, the product of the weights over all prepared attempts has bounded expectation, no matter what the corrupt signer drops. A bound follows from this by Hölder's inequality.

Given this bound, a forgery on a message that fewer than three signers approved (counting a corrupt signer as approving) breaks MLWE or SelfTargetMSIS. On stock pieces, these are the problems underlying ML-DSA-65 (rung 2 in [the ranking of assumptions](../ground/assumptions.md)). Gaussian pieces change the assumption to MLWE at rebalanced widths (rung 3). The machinery is Rime's (rung 1). The bound is for [ten parameter sets](../../proofs/glaze-committees.md#6-rows) up to $`N = 25`$, classical random oracles and at most $`2^{70}`$ prepared attempts, used or not, and each doubling of the runs of key generation costs a bit. Allowing adaptive corruption loses a factor $`N + 1`$.

## Comparison with Rime in turns

The closest alternative is [Rime in turns](../test-split/rime-in-turns.md), in which two of the three signers run Rime, each testing its own part, and the third only approves. Rime in turns can also use [shaped nonces](../test-split/rime-shorter.md#further-optimisations), which make it shorter still but have no proof under gates. The joint test of Glaze on committees needs more attempts than the two local tests of Rime in turns on shaped nonces, so all of the advantage of Glaze on committees comes from the coded halves.

In [a cost model](../../code/calc/variants/committees_costs.py), Glaze on committees sends slightly less at 3 of 3 and on Gaussian pieces, and it comes out ahead in any setting where the load on the busiest signer matters. Once both designs use [a grid](../test-split/packed-responses.md) and Rime in turns packs its responses, the lead at 3 of 3 disappears at five rounds, and at 3.2 rounds it is a deficit (as modelled for [committees](../../code/calc/variants/ogive_costs.py) and for [turns](../../code/calc/variants/small_groups_costs.py)). That setup also moves the lead on Gaussian pieces at 3 of 5, averaged over the signers, to Rime in turns on a key of couples (described below). In the other direction, Glaze on committees receives more. Totalling the bytes in both directions makes Rime in turns the cheaper one on stock pieces, and it can sign in fewer rounds.

Rime in turns pulls further ahead on a key of couples, which puts the parties into pairs whose two members lack the same piece. If a signer set consists of one couple and one single signer, however, that single signer ends up working on every signature.

## Extensions

In outline, the idea stretches to larger committees divided into $`n`$ groups with $`f`$ corrupt parties. No $`f`$ parties may have members in all the groups, for then between them they would hold all of the key. In any group, $`f + 1`$ or more members must take part. If fewer do, the corrupt holders could report a false count unaided, and a rejected response would open. A piece divided among groups means the responses must carry masks summing to zero over those groups, like the shared mask for three signers. The number of attempts has an exponent that grows like $`n`$ for one joint test and like $`n^{3/2}`$ for local tests. [An estimate](../../code/calc/variants/committees_costs.py) finds a gain from this on stock pieces for three or more disjoint groups. For overlapping groups, Rime in turns is the cheaper of the two as soon as there are four or more signers.

[Ogive](ogive.md) is the main design descended from this one. It adds a late coin and withdraws the commitments behind a pass, halving the bytes at three rounds.

## Limitations

- Two parties between them hold the key. The threshold of three is a rule that honest parties observe, and corrupting a second party, at any time, reveals the key.
- Pools are one-time state. The key is revealed if all honest signers answer one attempt twice. A copy of a signer made during the generation of a pool can reveal bits of $`E`$. A party that repeats the random bytes a pool was generated from can do the same together with the corrupt party. After the pool is complete, the tags are designed to withstand copies of all honest signers but one; the argument for this is [a sketch](../../proofs/glaze-committees.md#4-the-model-and-the-theorem). Without tags, restoring one signer from a copy is enough for a forgery. A pool belongs to one signer set and is gone after a restart.
- The pad on scores is expensive. A hidden verdict, in which the accept bit is the one value opened, would do away with the pad, but it has no proof. Ogive opens verdicts alone, keeps the pad and [sketches its removal](../../proofs/ogive.md#5-a-grid-other-options-and-roads-that-lose).
- Cheaters are not identified, a session may output several signatures on its message, and strong unforgeability and quantum queries are out of scope.

## Related work

The joint test on padded scores is Glaze's, and its sources are the ones Glaze gives. The grid is based on the independence of the integer part and the fractional part of an exponential variable ([Devroye](../../references.md#devroye86), Lemma IV.2.1).

- Groups. In [Mohassel, Rosulek and Zhang, 2015](../../references.md#mrz15) (sections 3.1 and 3.4), two parties hold one seed, their messages are compared, and each sends a half. Nonces from seeds held by several parties are modelled on [Arctic](../../references.md#arctic) and [Cramer, Damgård and Ishai](../../references.md#pw-prss), and the short replicated pieces on [del Pino et al.](../../references.md#depnp25), [Finally!](../../references.md#finally) and [Mithril](../../references.md#mithril).
- Coded halves. They apply the conversion of replicated shares of [Fosli et al., 2022](https://arxiv.org/abs/2111.10126) (Theorem 2) to the parity code, and their rate is the optimal one for private schemes (Theorem 7 for linear ones, Lemma 3 for all). Gradient coding works with such sums, minus the privacy ([Ye and Abbe, 2018](https://arxiv.org/abs/1802.03475)), and in [SPRINT](../../references.md#sprint) packed shares shrink a signer's part.
- The pool. One bit per multiplication is credited to [Araki et al., 2016](https://eprint.iacr.org/2016/768), and the check on it to [Boneh et al., 2019](../../references.md#bbcgi19) and [Boyle et al., 2019](../../references.md#bgin19). The alias table is due to [Walker, 1977](https://doi.org/10.1145/355744.355749) and the chain of fair bits to [Dwork et al., 2006](../../references.md#dkmmn06) (section 4). The biased coin is folklore ([Champion et al., 2019](https://eprint.iacr.org/2019/823), section 1). [Meisingseth et al., 2025](https://eprint.iacr.org/2025/805) draw noise from tables on three-party replicated shares.
- The session. The gates and tags are those of Rime's bound sessions, and the seals are patterned on the committee signer's [release sealed between two holders](../test-split/committee-signers.md#limits). [Beskar](../../references.md#beskar) also releases $`\mathbf{z}`$ under keys that open only on a pass.
