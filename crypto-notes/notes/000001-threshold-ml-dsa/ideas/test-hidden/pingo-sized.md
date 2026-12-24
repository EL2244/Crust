# Pingo limited to $`2^{44}`$ attempts per party

We sketch a variant of [Pingo](pingo.md) whose test is sized for only $`2^{44}`$ attempts per party. Its levels and costs are computed; the security argument is a sketch of how Pingo's proofs would count attempts. It follows [the corresponding variant of Glaze](glaze-sized.md). The final sections discuss what the same change offers the other designs.

## Attempts and the level of the test

Like an ML-DSA signature, a Pingo signature requires several attempts. An attempt pairs one nonce with one challenge, and most attempts are discarded by the rejection test. Each attempt in Pingo passes with probability roughly $`e^{-\Lambda}`$, which means a signature needs about $`e^{\Lambda}`$ attempts on average. We refer to $`\Lambda`$ as the *level* of the test. The quantity $`e^{\Lambda}`$ corresponds to the usual repetition rate.

The test clips a tail of the response distribution, and the proof must account for the clipped part once for each attempt. The more attempts the proof must cover, the higher the level must be. [Pingo's proof](../../proofs/pingo.md#6-the-theorem) covers $`2^{72}`$ attempts.

In the limited variant, the level is set for $`2^{44}`$ attempts per party. The count is a quantity within the argument, and no party keeps track of it. Since a long-term key is proved for $`2^{60}`$ attempts or more, the limited variant's key is not long-term. Its lifetime is shorter, and once the count is exhausted the argument ends.

The level is the main change. Pingo's keys, nonce widths and steps stay as they are, and narrower masks are [an option](#mask-widths). On most parameter sets, the secret coin behind the joint test is also built from a shorter chain of secret bits. At 17 of 25 with eight corrupt parties, the level falls from 2.02 to 1.56, and a signature takes about five attempts instead of eight ([script](../../code/calc/variants/sized_pingo_rows.py)).

## Counting attempts

The count requires a rule stating when an attempt is counted, and against which party. The rule draws on three features of Pingo:

- Signers prepare attempts in *pools*.
- The preprocessing protocol is run once per pool, and through it the signers jointly generate that pool's secret coins.
- The corrupt parties gain information from a pool at its *toss*, when they see how high their scores can reach.

A toss opens only after an honest signer has passed the last test of the preprocessing protocol. No honest signer passes that test until all honest signers have sent the last message of the protocol. Accordingly, the argument counts a pool against a party when that party sends this message.

Of the $`N = 25`$ parties, at most $`f = 8`$ are corrupt, leaving seventeen honest. Each honest party has a count of $`2^{44}`$ attempts. Since a pool is worked by $`T = 17`$ signers, at least $`T - f = 9`$ of them are honest, and the pool is counted once against each of them. As a result, each tossed attempt draws down the counts of at least nine honest parties. The honest parties together cover at most $`17/9`$ times $`2^{44}`$ attempts (roughly $`2^{44.9}`$), and 1.56 is the level sized for this number.

Under static corruption the argument follows [Pingo's proof](../../proofs/pingo.md#6-the-theorem), with this sum as the number of attempts. In [the late-binding forms](../../proofs/pingo-adaptive.md#6-the-theorem), which include the default form, it follows the proof for adaptive corruption, with the sum taken over the parties that are never corrupted. Both assume that processes are not cloned.

## Cloning and the second level

If processes can be cloned or reset, the sum above breaks down. A clone that already holds a pool's coins can re-toss the pool without rerunning the preprocessing protocol, and each fresh toss puts new attempts in front of the corrupt parties. When cloning is allowed, the argument follows [the proof for bound pools](../../proofs/resets-glaze.md#1-pingo-with-bound-pools), on [Pingo's bound forms](pingo.md#limits), and its unit of count is the toss: at a party, a pool is counted one time for each toss to which one of that party's processes sends its point. It takes just one honest point to open a toss, so the sum is not divided. The level must now allow for $`N`$ times $`2^{44}`$ attempts, which pushes it up slightly, to 1.63 at 17 of 25 by [a script](../../code/calc/variants/sized_pingo_rows.py).

Two levels result. Keys whose processes are never cloned use the *first level* (1.56). For a key that must survive cloning, the choice is one of Pingo's bound forms at the *second level* (1.63).

## Mask widths

Proofs check each signer's inputs in Pingo, and integer masks hide those proofs. How wide a mask needs to be goes as the square root of the number of proofs it hides. [Pingo's theorem](../../proofs/pingo.md#6-the-theorem) covers $`2^{64}`$ blocks, and at 17 of 25 with eight cheaters a block has nine honest provers, so its masks are sized for about $`2^{67}`$ honest proofs. The count of the first level allows $`2^{44}`$ for each of 25 parties, fewer than $`2^{49}`$. The two figures differ by a factor of $`2^{18}`$, whose square root is $`2^9`$, so nine bits can come off the width of the masks.

Narrower masks raise the terms for masks in [Game 5 of Pingo's proof](../../proofs/pingo.md#game-5-masks-alone), and these terms grow with the count. At the first level they cost [a fraction of a bit](../../code/calc/variants/sized_pingo_rows.py). Under cloning, narrow masks carry no claim.

## Enforcing the count

The protocol leaves the count unenforced, given that a pool needs no approval. It is possible to push a party beyond $`2^{44}`$ attempts, and past that mark the loss climbs fast until the bound becomes meaningless. Each key must be guarded against this, and there are two guards.

### The allowance

[Glaze's allowance](glaze-sized.md#allowance-tied-to-approvals) is the first guard, with smaller values here. Each party keeps it in memory as one integer:

- A start sets the integer to $`2^{12}`$ attempts. A start is the first load of the key into a process, which the host makes and no request can, and later loads leave the integer as it is.
- Each pool is deducted from it, with all its attempts, when the party sends the last message of the preprocessing protocol. If the integer does not cover the pool, the pool ends. Test, deduction and message are one act over all sessions of the process, and nothing is returned.
- Refills add at most 64 attempts each, up to a ceiling of $`2^{13}`$. They come from one local source, which the host names once, at the first load: either each message that the party's application approves, as in Glaze, or each tick of the host's clock, which no message sets and whose jump gives one refill.

A party is then allowed $`2^{31}`$ starts, worth $`2^{31} \cdot 2^{12} = 2^{43}`$ attempts, and $`2^{37}`$ refills, worth $`2^{37} \cdot 2^{6} = 2^{43}`$ more. The sum is $`2^{44}`$. With refills tied to approvals, the count covers $`2^{37}`$ signatures. A second integer numbers the refills, and the numbering makes each refill count once per start under which it is taken.

### The ration

A ration is the second guard. Two roles take part in it:

- The program that runs a party's code is its *caller*.
- Any entity that convenes the signers and asks them for pools is a *coordinator*.

The caller must permit a pool before it can start. A permission names the key, the signer set and the sizes, and it serves one request. The caller allots a *quota* of the count to each coordinator on a list that it fixes, by the identity that it authenticates and not by link. It charges each request to its coordinator's quota with all its attempts, and nothing is returned. Test, charge and permission are one act over all processes of the party. A quota takes one of two forms: a fixed sum, or a rate that ends with a fixed lifetime of the key. The caller holds quotas either on a record that restores cannot set back or on a clock that never runs backwards, and in either case neither a new link nor a restart of either end adds anything to a quota. All fixed sums, with all rates times the lifetime, stay under the count, and the caller permits no pool outside this lifetime.

## Other forms of Pingo

Pingo's other forms undergo the same change. Each of them counts a pool at a message of its own, in most forms one that many honest parties send before the toss opens. This count assumes static corruption and no cloning. The allowance carries to some forms only, among them [three rounds](pingo-three-rounds.md), and refills by approvals do not serve a helper, which approves nothing. In the other forms the callers ration pools. With [nonces handed on](handed-nonces.md) the count is a cap, which each host keeps on disk and at which it stops. [A script](../../code/calc/variants/sized_pingo_helped.py) sizes the levels for the forms with helpers. The biggest saving comes in forms with a high level, in which most of the bytes go to repeated attempts.

## Other designs

Lowering the level saves attempts, so what a smaller count is worth to a design depends on how many attempts its test throws away.

- **Single-scalar test on a joint nonce.** In [Moulin](moulin-unaided.md), [Frazil](frazil.md) and [Graupel](graupel.md) the test looks at [one scalar](../../tour.md#5-testing-in-secret), computed from a nonce the signers share. Measured against the spread of the whole nonce, the key moves this scalar very little. That is why about one attempt in two or three already signs, and little is left to save.
- **Tests from the standard.** [Yedoma](yedoma.md) uses the tests of the standard, with their fixed bounds. The change would touch only its sizing for values near a bound.
- **Public tests.** In Nunatak with leaders, a form of [Nunatak](../test-opened/nunatak-wider.md), the test is narrowed by the masks. Fewer attempts may then allow narrower masks, and so a wider test, by estimates for classical attackers only. [Nunatak on cores](../test-opened/nunatak-cores.md) uses [preprocessed digit values](../../tour.md#8-preprocessing-with-pseudorandom-secret-sharing), made in advance by a majority, to round the commitment. There the masks do not make the test narrower, and nothing changes.
- **Local tests.** In these designs a signer tests the piece of the key it holds. Tests of this kind take many attempts, and they benefit just as Pingo does. [Rime on a ramp](../test-split/rime-wider.md) benefits most, and [Ogive](ogive.md) benefits too.

## Comparison

The limited variant leads no cell of [the map](../../map.md#conventions), which ranks designs by setting and group size. Designs with local tests also gain from the same count, which leaves unchanged how the two kinds scale. The attempts Pingo needs grow as $`\exp(T)`$ ([B31](../../map.md#b31)), whereas those of designs with local tests grow as $`\exp(T^{1.5})`$ ([B6](../../map.md#b6)). With eight corrupt parties at 17 of 25, Frazil requires all 25 parties in preprocessing. When all of them join, [Frazil](../../benchmarks/designs/frazil.md) sends less in roughly three rounds than [this variant](../../code/calc/variants/sized_pingo_rows.py) does in five. Frazil assumes nothing beyond the standards.

The same count does not mean the same lifetime. How many attempts a signature takes differs from design to design, and $`2^{44}`$ attempts make fewer signatures for Pingo than for Frazil, whose test passes more often.

## Limits

- **The allowance can stall a party.** If the caller admits a coordinator's requests, that coordinator can drain a party's integer on pools that never sign. A corrupt party that goes silent has the same power. The drained party then stalls in all the signer sets that contain it. The starts and approvals that refill the integer are uncapped, so the allowance fails wherever each stall triggers a new start or a new approval.
- **The ration can end the key.** An honest coordinator's quota is also spent by a corrupt party that falls silent. With its fixed sum spent, a coordinator loses the use of the key. In a group of only $`2f + 1`$ parties each pool needs them all, and the key ends as soon as the fixed-sum quotas at some party are all spent. Fixed sums are charged at request time. That means $`2^{28}`$ requests for pools of $`2^{16}`$ attempts exhaust the whole count with the preprocessing protocol never having run, and a coordinator that holds all of it can end the key single-handedly.
- **Clones raise the count without preprocessing.** A clone already holding a pool's coins adds all of that pool with each new toss. Resuming the same pool of $`2^{16}`$ attempts about $`2^{28}`$ times takes the count past $`2^{44}`$. The second level is sized for this count of tosses, which neither guard bounds. Pingo's own levels should stay in place wherever snapshots can be resumed at will.
- **A search among tosses gets cheaper.** Which tossed attempts get called is up to the coordinator, so it can pick those on which the corrupt parties' contributions are most to their advantage. The responses then lean more heavily on the honest part of the key. At a lower level, this uncovers that part in many fewer attempts than at Pingo's own levels.
- **What a party receives shrinks less than what it sends,** as its partners' proofs make up most of what comes in.
- **The limits of Pingo remain.** [Pingo's limits](pingo.md#limits) hold here too, though some of their arguments do not. The argument above is classical, and it leaves out later corruption on top of cloning and a seed that several groups share.

**Credit.** The count, the allowance and the shape of the argument are patterned on [the limited variant of Glaze](glaze-sized.md) and [earned responses](../test-split/rime-earned.md).

For more, see [Pingo](pingo.md), [Pingo's proof](../../proofs/pingo.md) and [the limited variant of Glaze](glaze-sized.md).
