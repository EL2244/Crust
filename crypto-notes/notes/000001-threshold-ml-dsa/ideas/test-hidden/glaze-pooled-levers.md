# Fewer rounds for the pooled pick

The pooled pick, one way of hiding ML-DSA's rejection test, is shortened on this page: it can run in fewer rounds and send fewer bytes with the same components. Read [the pooled pick](glaze-pooled-pick.md) and [the narrower key](glaze-narrower-key.md) before this page.

The pooled pick lets a signature call on a pool of two to six prepared nonces. For a nonce, the group scores several candidate challenges and then, depending on where a secret point falls, chooses one of them or none. Only a nonce that passes produces a response. Because all values are secret and computed jointly, a comparison has to be checked before the next step uses it, and each check costs one round. The pick is economical in bytes, but the checks make it long in rounds.

One principle guides the changes below: no step waits for more than it needs. In practice this means:

- there is no need to open a verdict that protects nothing;
- where little precision is needed, the test may be coarse;
- a check may travel with the value it tests.

Applied to the steps, the principle gives four changes that remove rounds. A fifth change, along with three choices of parameters, saves bytes. The construction is given in sketch form.

## The signing path

The changes all act on the part of the protocol that runs after the message is known.

1. *Scores.* The parties score every candidate challenge. Placed end to end on a line, the scores make consecutive intervals.
2. *First test.* A secret point lies on the line. If it is beyond the last interval, the parties discard the nonce and try the next one in the pool.
3. *Search.* Otherwise the parties compare the point against prefix sums of the scores, level by level, until they reach the interval containing it, which identifies the challenge.
4. *Exact test.* A final test on that challenge gives a hidden bit $`b`$, which is one if the nonce may be used.
5. *Checks and verdict.* A round of checks comes next. Then $`b`$ is opened as the verdict, and if it is one the parties send their responses.

This path is protected in two ways. First, each opened value has a MAC attached, and because the checks compare MACs, a false opening reported by a coordinator is detected. Second, signers send their responses under conditional release. A response is masked by a value built from a short list of values that are derived from the MACs. These values are all zero, and the mask vanishes, on a genuine pass and in no other case. A pass is genuine when every opening was honest and $`b = 1`$. In every other case the response stays hidden.

## Removing rounds

### Unopened verdict

Opening $`b`$ guards nothing. A dishonest coordinator could report $`b = 1`$ regardless of its value, a case that conditional release already prevents. After each exact test, then, the parties send their masked responses without regard to $`b`$, and the verdict round is dropped.

### Coarse first test

The first test throws out something like half of the nonces or more, as [the line](../../proofs/glaze-pooled-pick.md#envelopes) is in the region of two to four times as long as the number of challenges, which is why the test should cost little. It does not have to locate the end of the last interval precisely. It reads eight bits of its mask with one opening. For a comparison in the search it is sixteen bits over two openings. The checks of the first test travel with the masked value, and this keeps the test at two rounds rather than four. After the last interval comes a public gap at least as long as the test's largest error (which is larger on the fourfold circle below). The gap takes up that error, and nothing is cut from the last interval. Any point that falls in the gap and passes the first test is dealt with as though the last challenge had been rejected.

### Response directly after the exact test

In the usual arrangement, a round of checks sits between the last opening of the exact test and the responses. Here, instead, that last opening goes out with two checks, one over all the openings of the nonce before it, under weights hashed after the last of them was reported, and one over the opening itself. A party refuses a last opening that is reported as zero. Seven values now go into conditional release, and on a genuine pass all seven are zero. The first check contributes four of them, the second two, and $`b - 1`$ one. The values occupy separate positions, which stops one error from cancelling another. The bit $`b`$ is never opened but kept in shares, with the last test hiding it under a secret bit of the same search. In the release, the seven values are extended to six more points than there are signers and folded through a matrix. With $`T`$ signers, any $`T`$ of its columns are independent. A point fewer, or dependent columns, would open a rejected response. The second check, and each copy of a value that the release needs in the pool, is masked with a mask used for nothing else, because a mask used twice leaks the MAC key or the verdicts of shifted tests. These copies open before the pool's final check, so that this check catches a shifted copy of the secret bit. Opened any later, such a copy opens rejected responses. These attacks can be tried in [a toy](../../code/calc/variants/pooled_levers_inputs_toy.py). Overall, a round is saved and a handful of bytes are added.

### Larger modulus instead of a wrap check

Comparisons actually take place on a circle, since distances are computed modulo the prime. A prefix sum of intervals that wrapped around the circle would seem small and mislead the search, and the wrap check exists to catch it. The circle is normally double the length of the line. If it is instead four times the length of the line, wraps become so unlikely as to be negligible on those parameter sets whose long sums are rare enough. According to [a model of the line](../../code/calc/variants/pooled_levers_costs.py), the narrower key's sets on pairs or with no shared seed miss the bound that a set needs, namely that the sum of all intervals passes 1.95 times the line with probability below $`2^{-141}`$ per nonce, and this bound holds on the sets of the narrower key on replicated pieces at 17 of 25 and on 7 of 10 on ML-DSA-65. For sets that meet it, the wrap check can be dropped and the first test combined with the first level of the search. The combination is not allowed anywhere else. On the usual circle, or on other sets, out-of-order verdicts appear on an honest run, and how often each pattern occurs betrays the key. A combined level ends the nonce if its verdicts are out of order or if it places the point beyond the last interval, and it is always followed by another level. Boundaries of the level never share keys, and the check that travels with a boundary has a mask that no other boundary uses. With shared keys, a difference of two tests becomes visible, and a shared mask lets the MAC key be computed on an honest run. A combined level tests the end of the last interval at full precision and adds no gap. A unit of this circle is twice as long against the line, so the margin in the refusing segment of each interval doubles. The exact test is rescaled to the longer cell of this circle, because an exact test at the old scale would pass all points in the cell of the weight or reject points a cell under it.

### Round count

Three optimisations of this kind are already [options of the pooled pick](../../proofs/glaze-pooled-pick.md#fewer-rounds), namely checks sent with an opening, a wider search and a tree in the exact test. Once the first three changes above are added too, a signature whose first nonce passes every test needs these rounds:

- three rounds to compute the scores;
- two for the first test;
- three per level of the search;
- six for everything else.

That makes 17 rounds with two levels of search, or 14 with one. Every nonce discarded at the first test adds five rounds, three for scores and two for the test. Testing two or three nonces in parallel avoids these extra rounds but uses more bytes. One round required by the security argument is not included in the count (see Limitations).

## Reducing bytes

### MACs of products from one factor

A comparison in the search multiplies a secret factor $`x`$ by each bit $`r_j`$ of a mask. Each of these products must carry a MAC, in other words its multiple by the MAC key $`\Delta`$. The MAC equals $`(\Delta x)r_j`$, which lets the same value $`\Delta x`$ be reused for several bits. The MPC protocol evaluating the pick limits the number of products in which any one value may appear. To stay within this limit, $`\Delta x`$ is supplied as several masked copies, with each copy good for four bits under the protocol's layout rule. No two copies share a mask, because $`\Delta`$ can be recovered from two copies under the same mask. The copies are all opened during preparation of the pool, prior to that protocol's final check. Opened any later, a false copy goes untested and leaks bits of a mask.

### Keeping more candidates

From the candidate challenges, the pick retains the ones requiring the fewest hints on $`\mathbf{t}_0`$, which is the low part of the public key dropped by ML-DSA. All challenges are ranked against one and the same $`\mathbf{t}_0`$, and as a result those retained have a component in common. Corrupt signers can line up their latents (the contributions each of them makes to a nonce) with that component, and the line has to be long enough to allow for this. If the pick retains the best half or quarter rather than the best eighth, the line can be shorter and less hashing is needed. The downside is that responses satisfy the verifier's bounds slightly less often.

### More offsets

Every commitment is steered by the best of 4,096 offsets, which are public shifts of the nonce. Four times as many offsets save a few percent of the bytes and quadruple the cost of the search over offsets. The pick stays with 4,096.

### The narrower key

ML-DSA-87's verifier accepts this key, but its estimated security level is that of ML-DSA-65, not that of category 5. It [halves the variance of a score](../../code/calc/variants/pooled_levers_costs.py), so sixteen challenges now do the work of 32. The variance cannot fall much further: [Lemma 5 of the pick](../../proofs/glaze-pooled-pick.md#lemmas) needs a variance of about 0.0025 for each signer, and the dealer fills the mean of the spectrum up to this floor where a set lies under it. A long share becomes a minor expense, and [keys on a few seeds](glaze-group-keys.md) approach keys on replicated pieces.

## Security

The setting is that of the pooled pick, unchanged: at most 17 signers, all but one of whom may be statically corrupted; a dealt key; an on-disk counter of pool starts that is never rolled back; pools kept in memory. The MPC protocol must accept a larger layout. The signature assumes MLWE with a Gaussian secret (rung 3, MLWE under a distribution that differs from the standard's; the narrower key is a distinct instance) and SelfTargetMSIS, and the machinery assumes ring-LWE, module-LWE and random oracles.

Our expectation is that the argument for the pooled pick goes through here. The unopened verdict and the coarse first test are covered by [two lemmas](../../proofs/glaze-pooled-levers.md). The remainder is a sketch, built from two observations and from [exact checks](../../code/calc/variants/pooled_levers_lemmas.py) of the longer circle, the travelling checks and the copies of MACs. A value revealing a verdict is, as before, withheld until all the coordinator reports it depends on have been checked. Each shift of a boundary that the changes introduce, the public gap included, is known to the corrupt signers and independent of the key. A deviation of any kind results in an abort, or in a run that cannot be told apart from a rejection. Cheaters are not named. The theorems here say nothing about keys on seeds for small groups or about keys on blocks.

## Comparison with Glaze

For any key, the configurations run from a slow one using the fewest bytes to faster ones with wider search levels and nonces tested in parallel. Bytes and rounds for the configurations of the pick are tallied by [a cost model](../../code/calc/variants/pooled_levers_costs.py). When shares are long (as with wider keys, seeds for small groups and many signers), the pick in its slower configurations is expected to come out ahead of [Glaze](glaze-joined.md) in bytes sent and received.


With the narrower key and replicated pieces shares are short, so Glaze needs few attempts, and [a tossed proof](glaze-tossed-proof.md) cuts what it sends. The pick's advantage there lies in bytes received. Glaze checks its inputs with proofs that all signers must receive after the message. In the pick, by contrast, no proof comes after the message.

Glaze wins on rounds everywhere. It signs in a handful of them, and the pick, even after these changes, uses several times that number. Its shortest path above takes 14 rounds. A variant, [the mirrored pick](glaze-mirrored-pick.md), alters the search so that on the narrower key it fits into fewer.

## Limitations

- *Undetected veto.* With no verdict opened, an error a signer adds blindly is indistinguishable from a rejection. That lets one signer drain a pool without being detected. A rejected response sits on the wire under its seed. This is why a signer, while answering, erases the seed, the random bytes it was made from, the nonce and all of its shares of the first test and of the search. If any of them survived, a later read would open the rejected response or bring the point and the scores to light.
- *Omitted round.* The argument needs conditional release on the exponential inside the exact test, and that costs each search one round. Two ideas, both still at the sketch stage, might save that round: opening the exponential under the mask that already guards the last level of the search, or letting a check travel with each test of that level and keying the opening on it.
- *No complete parameter set.* We give no integer coefficients for an envelope under all of these changes together, and no layout rule for most configurations.
- *More masks.* High-radix search levels slightly raise both the reduction's loss and the probability of a forged check.
- *Preparation.* The dealer enumerates the signer sets up front, checks each set and issues each party an entry for it, and a pool is prepared for one specific signer set.
- *Latent size.* The latent is still the biggest item. Whether a ring-LWE-based MAC on the latent itself could shrink it is an open problem.

## Changes that do not help

Two other changes seem promising, but they raise the overall cost.

- *Scoring in stages.* The parties begin by scoring a subset of the challenges. If the point is inside their intervals, the rest need not be scored, and scoring goes on only when the point is above the running sum. The byte saving is slight, and three or four rounds are added to each nonce.
- *Degree 4 in one round.* The envelope comes from two squarings, taking a round apiece. Doing both in one round doubles what each challenge costs, and that is worthwhile only with sixteen challenges or fewer.

*Credit:* obtaining a product's MAC from the MAC of one factor follows [Chida et al. 2018](../../references.md#chida18), section 4, and [Hasler et al. 2023](../../references.md#overdrive), section 5.3.

*See also:* [the pooled pick](glaze-pooled-pick.md) · [the narrower key](glaze-narrower-key.md) · [joined Glaze](glaze-joined.md) · [a tossed proof](glaze-tossed-proof.md) · [steps and lemmas](../../proofs/glaze-pooled-levers.md)
