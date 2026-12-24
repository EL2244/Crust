# Handed-on nonces

Here we describe a threshold signer for a small group in which fewer than a third of the members are corrupt. It keeps the three signing rounds of [Frazil](frazil.md) and the cheap local nonces of [Pingo](pingo.md). The reader is assumed to know both.

Frazil needs three rounds to sign and never wastes a nonce. It tries its prepared attempts in order, stopping at the first that passes the rejection test and returning the rest. Its nonces are all drawn jointly from secret-shared random bits. This is expensive, and in a small group there are few spare parties over which to spread the expense. In Pingo each nonce is drawn locally and at little expense. Each nonce's owner, however, has to remain online after the message, both to compute that nonce's contribution to the rejection test and to prove that it computed that contribution honestly.

The design below shifts Pingo's local work to the time before the message. In each pool of attempts, a few parties, more than can be corrupt and referred to as the *active* ones, draw Pingo's nonces early and distribute them as shares to all parties that take part in preprocessing. After that no local work is pending, and any $`T \ge 2f + 1`$ of the $`M`$ preprocessing parties, identified together with the message, can sign in Frazil's three rounds; here $`f`$ is the number of corrupt parties. Like Frazil, the design needs $`2T - M \gt f`$, which guarantees that any two signer sets overlap in an honest party. Without this overlap, one attempt could be answered under two challenges, and the two answers would expose the key.

## Sharing the test value

Each nonce's contribution to the test has to be shareable before the challenge $`c`$ is known. Party $`i`$'s contribution depends on its nonce only through a vector $`\mathbf{g}_i`$ of 256 numbers, the same as in [Glaze](glaze.md), and its value is

$`-\langle\kappa_ic, \mathbf{g}_i\rangle - \lVert\kappa_ic\rVert^2/2`$,

with $`\kappa_i`$ a ring element bounding the size of party $`i`$'s part of the key.

Frazil's test is applied to the sum $`\theta`$ of all contributions, and, once $`c`$ is public, it needs $`\theta`$ to be linear in values that are already shared. Because $`\kappa_i^\ast = \kappa_i`$, with $`^\ast`$ the ring's conjugation, every $`\kappa_i`$ may be moved across to the other side of its inner products. [Section 5 of the tour](../../tour.md#5-testing-in-secret) uses the same move. Rewritten this way, the sum is

```math
\theta = -\langle c, \mathbf{U}\rangle - \langle cc^\ast, \mathsf{H}\rangle/2, \qquad \mathbf{U} = \sum_i \kappa_i\mathbf{g}_i, \qquad \mathsf{H} = \sum_i \kappa_i^2 .
```

The challenge $`c`$ appears in neither the vector $`\mathbf{U}`$ nor the ring element $`\mathsf{H}`$. Because of this, the group shares both during preprocessing, and after $`c`$ is made public the test is a linear function of those shares.

An active party uses Pingo's method to input values. Each value goes out under a mask expanded from seeds. Since every preprocessing party holds a share of that mask, the value ends up secret-shared. An active party has three inputs:

- its part of the key, input a single time for hundreds of attempts: $`\kappa`$, $`\kappa^2`$ (which sum to $`\mathsf{H}`$) and its share of $`\mathbf{s}_1`$, needed for the response;
- per attempt, a vector $`\mathbf{a}`$ of small integers. Later a public random rotation $`\mathbf{O}`$ is chosen, and $`\mathbf{g}`$ equals $`\mathbf{O}\mathbf{a}`$ scaled by a fixed factor. Linearity of the rotation lets each party get its share of $`\mathbf{U}`$ by rotating its shares of $`\mathbf{a}`$, multiplying them by its shares of $`\kappa`$ and summing over the active parties;
- the rest of the nonce, namely its wide part $`\mathbf{y}`$. With its mask known before the draw, the active party draws $`\mathbf{y}`$ from the [class](../test-split/packed-responses.md) of integers that cancel most of the mask, and sends only the remainder.

Before the message, the active parties also commit and open, following [Rime](../test-split/rime.md). For this reason the challenge is made fresh by a coin tossed after the message, a step Frazil also takes.

## Fixing the summary vectors

A corrupt active party would like its vector $`\mathbf{g}`$ to be long and aligned with $`\kappa c`$, since the test would then move the most. Two public coin tosses deprive it of both choices, and the order in which they fall is important:

1. Each active party inputs its $`\kappa`$ and, as in Pingo, one number $`u`$ per attempt.
2. The first toss shifts $`u`$, and the shifted value marks out an interval where the norm of $`\mathbf{a}`$ must lie.
3. The active party then inputs $`\mathbf{a}`$ and proves, on shares, that its norm is at most the upper end of that interval. The same proof shows, once for the pool, that its input for $`\kappa^2`$ is the square of its $`\kappa`$ and that $`\kappa c`$ is short for every challenge that signers admit. Without this part a corrupt party could raise the sum at will, and rejected responses would open.
4. The second toss, from which the rotations are drawn, happens only when every $`\mathbf{a}`$ has already been input.

The interval caps the length of $`\mathbf{g}`$, and the rotation, chosen afterwards, leaves its direction no freedom, so after the second toss a corrupt active party has nothing left to decide about its contribution. The rotation and the challenge are absent from the proved equations, and one short proof takes care of a whole pool.

By [a count of bytes](../../code/calc/variants/handed_costs.py), the rotation pays from two corrupt active parties upwards. Against one corrupt active party with a vector of bounded length, a fresh challenge does the job without any rotation. Things differ for $`f`$ corrupt active parties. They could all input the same vector, and their contributions would then stack up like one contribution $`f`$ times the size. When the vectors are rotated separately, the sum spreads only $`\sqrt{f}`$ times as wide as one contribution.

## Checking the opened test value

After the message, the signers open their shares of the masked test value for the coordinator to add up. The sum it reports might be false.

Frazil counters this with the first $`f + 1`$ signers, whose keys encrypt the response. The signers open such a key as a sum, folding into it a hidden blind times the difference between the true and the reported value. Unless that difference is zero, the opened key is wrong. In Frazil the value is shared at degree $`f`$, its product with the blind has degree $`2f`$, and $`2f + 1`$ signers can open it.

Here the method cannot be copied as it stands. Being a product of two shared values, $`\mathbf{U}`$ (the sum of the $`\kappa_i`$ times rotated vectors $`\mathbf{a}_i`$) starts out at degree $`2f`$. A blind multiplied in at the end would raise the requirement to $`3f + 1`$ signers.

The blind now enters earlier, in preprocessing. Each party that might eventually hold one of these keys has a secret-shared long-term blind $`\lambda`$ for the pool. During preprocessing the parties compute shares of $`\lambda\kappa`$ and check them with a random linear combination. Given $`\lambda\kappa`$ instead of $`\kappa`$ as input, the computation of $`\mathbf{U}`$ outputs $`\lambda\mathbf{U}`$, and its degree is unchanged at $`2f`$. As a result, a false report shifts a fresh key by $`\lambda`$ times a known difference. All attempts of a round fall under one key, and for that reason the differences are summed with weights hashed from the reports; unweighted, two false reports cancel and a rejected response opens. A guess at the key tests only one value of $`\lambda`$, which lets all signer sets on the pool share one blind.

The third round has each signer send its share of the response for every attempt, the passing one being unknown to anyone at that stage. An optional fourth round follows, and in it the signers send the share for the passing attempt and no other. A signer sends it only when shown the key that a true pass opens.

## Sharing the key among teams

A short key is possible if all $`N`$ holders take part in preprocessing. The holders form $`n \gt f`$ disjoint [teams](../test-split/packed-responses.md), and each team holds one piece of the key. In each team one member is active, and the active role passes among the members from one pool to the next. Corrupt parties reach at most $`f`$ teams, and the other teams, at least $`n - f`$ of them, keep their pieces hidden. For pieces drawn in ML-DSA's manner, $`n = f + 1`$. Gaussian pieces leave room to arrange the teams so that two pieces stay hidden, and the pieces are then each drawn at half the variance.

Teams work in Pingo only if a member of each is online after the message. In this design the active members have passed on their part before the message.

## Security

The rounds after the message are Frazil's. An attempt is answered under one challenge at most, and no response is opened except on a true pass. The inputs are as in Pingo, with masks hiding them. After a pool has passed its checks, two quantities that the tosses fix bound the contribution of a corrupt active party: the interval that caps its norm, and the angle between $`\kappa c`$ and its rotated vector.

Nothing in Frazil's rules on lists changes: a signer set is made up of $`T`$ distinct preprocessing parties, each signer computes the hash of the message that it approved as well as the challenge itself, and an attempt once spent never appears on a list again. In addition, a list names attempts of one pool, or of pools on the same blinds, and its digest hashes whether it runs in three rounds or four. Five additional rules protect the key in the phase before the message.

- No mask is used twice. A pool's name is a hash of the key, the seed set-up, the active set and fresh bytes from all preprocessing parties. A party checks that its bytes appear in the name, and runs the steps under one name in order and each once, also when a test fails, so that an active party commits only after the checks of the pool have passed at it. Reusing a name reuses the masks, and the key can then be computed from their differences. A pool takes over the blinds only of an earlier one that passed its checks at this party and is still in its memory. It has the same key, set-up and active set, and its name hashes a digest of that pool.
- Seed set-up runs among all $`N`$ holders of the key and is done for that key's $`f`$, and a party uses the set-up that it stored beside the key, never one that a request names. With a set-up for a smaller $`f`$ or for different holders, the corrupt parties hold all seeds of a mask and read an honest share.
- Each party tests what bounds the contributions. It accepts only constants of the test that were checked for these sizes and this kind of key, and computes the intervals from them. It accepts only an active set that the key allows, and refuses inputs above their fixed lengths, which could wrap around the field of the proof. It tests the final value of the proof, and that of the check of $`\lambda\kappa`$, by adding its own term, which it never sends, to the sum of the others. Otherwise a sum toward a corrupt party reads $`\kappa`$ and $`\mathbf{a}`$ under no mask, vectors beyond their bound pass, a rejected response opens, or a response reads only a part of the key.
- When a sum is opened, each party's term travels masked by pads from pairwise keys, labelled with that party's view of the pool, so that only the complete sum is visible. Individual terms would expose forms in $`\lambda`$ and $`\kappa`$.
- Every toss returns a polynomial. A party checks that it has exactly $`f + 1`$ coefficients, each under the modulus, and that its own point lies on it, and makes the same tests on the polynomial opened in the check of $`\lambda\kappa`$. Without the test on the degree, a polynomial passes through all honest points for any outcome that the coordinator picks. The party derives shifts and rotations on its own, and an attempt with a rotation that [Pingo's test](../../proofs/pingo.md#3-the-protocol) finds void is never listed. Even so, the coordinator can present a false second toss to up to $`f`$ honest parties. Each active party therefore tags the commitments, together with its toss, for each other preprocessing party, with both endpoints identified in the tag, and an attempt becomes usable only after these tags pass and each commitment opens. Otherwise a nonce follows one rotation and the test another, and the response leans along the secret shift.

At the first toss the simulator draws the challenge, which it keeps to itself. It plans intervals and angles jointly. At the second toss it draws rotations that achieve those angles for any input the corrupt parties make in between. Rarely, an attempt has corrupt contributions so high that, summed with the honest ones, they may rise above the level of the test. For such attempts the simulator adds weight, the way [Glaze's tilted draw](../../proofs/glaze.md#the-tilted-draw) does. This is a sketch, which follows the arguments for Frazil and Pingo and assumes static corruption, classical oracles and exact sampling.

## Cost

The setting is a small group whose holders all take part in preprocessing, but only $`T`$ are online after the message. There, [a count of messages](../../code/calc/variants/handed_costs.py) on large pools gives it fewer bytes sent than Frazil. Two things account for the saving. After the message no party computes a contribution to the test, and thanks to the teams the key pieces are short.

The downsides are these.

- One more assumption. With Gaussian pieces the design is based on MLWE with continuous errors (rung 3). Frazil, by contrast, needs only the standards (rung 1). If the pieces are drawn the way ML-DSA draws them, the design is based on the same lattice problems as ML-DSA-65 (rung 2), but its lead then ends at smaller groups. In either form the lead ends as the group grows, and for large groups an optimised Frazil wins.
- The long-term blinds cost a lot to set up. They repay that cost only if each set of active parties gets several hundred attempts out of them, in one pool or across several pools whose blinds stay in memory until a restart ends them.
- Downloads are bigger than in Pingo, which puts the design behind in most cases once traffic is counted in both directions.
- Computation. In each attempt, each party computes a rotation for each active party. Frazil does no such work.

When just one party is corrupt, [Ogive](ogive.md) is the better choice.

## Limitations

- Together, the stored shares of any $`f + 1`$ parties suffice to reconstruct the key; if an entire team is lost, the key is lost with it.
- Each pool requires a response from every preprocessing party. A single corrupt party can cause a pool to fail or stall signing while remaining unidentified.
- Signer state resides in memory. Restoring one signer from old state lets $`f`$ corrupt parties recover the key, a weakness that Frazil shares. Cloning a signer has that effect too. If an active party is cloned before it commits, the clone needs no message and no corrupt party: it draws new nonces under the same masks, and one run recovered the direction of the secret part of its share at each root from 64 attempts, with cosine above 0.99.<sup>[measured](../../code/calc/security/randomness-handed-copies.py)</sup> Additional attempts make this hint sharper and the lattice problem that hides the key easier.
- The argument caps the pools and attempts under one key. Each host therefore counts both on disk, raises the counts before its first messages in a pool leave, and stops at its share of the caps.
- A mistake by an honest party, whether in its part of the key or in a rotation, goes undetected by every check, and responses released after it expose the party's key part.

## Related work

The long-term blind is the MAC key from [SPDZ](../../references.md#spdz); [Chida et al., 2018](../../references.md#chida18) rely on it in the honest-majority setting and, in their main protocol, open it at the check. [Kao's scheme](../../references.md#kao) and [TALUS](../../references.md#talus), two threshold ML-DSA schemes, also secret-share pieces of a nonce before the message is known, and TALUS checks a bound on each piece while it is still secret-shared. See also the related designs [Pingo in two rounds](pingo-two-rounds.md), [Pingo in three rounds](pingo-three-rounds.md) and [Pingo with helpers ahead](pingo-helpers-ahead.md). For the cases in which this design would send less than Frazil, see [the page on small groups](../across/small-groups.md#variants-and-sketches-that-move-cells).
