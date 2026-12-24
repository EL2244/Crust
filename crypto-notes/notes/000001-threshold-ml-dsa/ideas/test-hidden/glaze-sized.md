# Glaze with a bound of $`2^{44}`$ attempts per party

We size Glaze's joint rejection test here for a proof that covers only $`2^{44}`$ attempts by each party. We also explain why storing an integer in a signer's memory brings only a small gain in this setting. The material draws on [the joined form](glaze-joined.md) of Glaze and on [Rime with earned responses](../test-split/rime-earned.md).

## Setting

In Glaze the signers each contribute a *score* to one joint test. An *attempt* pairs one nonce with one challenge. The test has a *level* $`\Lambda`$ and passes an attempt with probability about $`e^{-\Lambda}`$, which makes the number of attempts exponential in the level.

The proof sets the level. During the key's lifetime the corrupt parties get to see many attempts, and now and then the total of their scores reaches far into the tail. The largest of these totals must fall short of the level. The more attempts the proof has to take on, the further out that total moves. [The joined form](glaze-joined.md) combines Glaze's savings under a long-term key. Its [proof](../../proofs/glaze-joined.md#7-the-theorem) holds for $`2^{72}`$ attempts and places the level nine standard deviations out.

The variants here run the protocol as it is, changing none of its steps, and size the level for a mere $`2^{44}`$ attempts by each party. A level [about seven standard deviations](../../code/calc/variants/glaze_sized_rows.py) out is then sufficient. The test passes more often ([the levels](../../proofs/glaze-sized.md#3-rows), beside [those of the joined form](../../proofs/glaze-joined.md#8-the-rows)), the signers make fewer attempts, and each of them transmits many fewer bytes. These gains come with a weaker goal: a count of $`2^{44}`$ named in the theorem and kept by no party guarantees less than a long-term key.

## Sources of the saving

### Number of attempts

The count accounts for most of the gain. Each signer set has a *pool*, in which Glaze prepares attempts before the message comes in. The members fix the pool in a joint *toss*, for which each of them opens its secrets. The proof counts a pool as soon as all honest members of its signer set have opened their secrets for the toss. A pool with $`h`$ honest members is counted $`h`$ times, once on behalf of each of them.

A set with one honest signer, where a pool is counted only once, is the best case for the corrupt parties. In a 17-of-25 setting a coalition of 16 leaves nine parties honest. Each of the nine can be the only honest signer in $`2^{44}`$ attempts that count against it. In total the level must account for $`9 \cdot 2^{44}`$ attempts, which is still well below $`2^{72}`$.

The count-dependent parts of the proof shrink along with it. Each score is accompanied by a proof using two challenges, which the joined form computes from a hash. The *tossed* option has the signers toss the challenges over two more rounds. Its error accrues with each attempt, so under the smaller count it opens [seven positions](../../code/calc/variants/glaze_sized_rows.py) of its tree instead of ten.

### Key widths

The key comes in two parts. Their widths are the standard deviations that each part still has after taking into account what the proof reveals to the corrupt parties. [A centred row](glaze-centred.md) makes room for a wider second part of the nonce, which takes pressure off the second part of the key. For ML-DSA-65 the first part of the key gets narrower and the second gets wider, going from $`(7.2, 1.475)`$ to $`(5.14, 1.70)`$. The new widths make for a different MLWE instance, on rung 3 of [the ranking of assumptions](../ground/assumptions.md) (MLWE at other distributions). It is [estimated](../../proofs/glaze-sized.md#3-rows) to be about as hard as the instance at the earlier widths.

### Parallel small blocks

The attempts in a *block* end in a single response. A response may pass the joint test while exceeding the verifier's bounds on its size. When the coordinator binds several small blocks to the message within one round, a response that fails those bounds gets replaced by a passing attempt from the next block, without an extra round. The gain is modest, and it requires some additional computation.

## Cost

[Rime with earned responses](../test-split/rime-earned.md) is another variant with a bounded number of attempts. In Rime every signer tests its piece, the short nonce part that no one else knows. Earned responses need neither a pool nor proofs, and a signer receives roughly as much as it sends. A Glaze signer, by contrast, downloads $`T - 1`$ proofs.

Small groups are better served by earned responses, as their local tests need only a few attempts. The joint test becomes more attractive the larger the threshold, because [the exponent of its attempts](glaze.md#the-joint-rejection-test) scales as $`T`$ while that of local tests scales as $`T^{1.5}`$.

On ML-DSA-87 the form also runs on Glaze's [*narrower key*](glaze-narrower-key.md). Its smaller widths yield ML-DSA-65's level under the verifier of ML-DSA-87. This key and the *wider* key of widths $`(1.0, 0.663)`$ from [Glaze under ML-DSA-87's verifier](glaze-87.md#two-keys) resemble category 5 keys without providing category 5 security.

## Why a credit does not help

Earned responses maintain a *credit*, an integer held in memory that keeps the ratio of passing responses to attempts small. Rime depends on it, as every signature involves hundreds of local pass-or-fail decisions. With a joint test the ratio is built in. A block produces a single response, and does so only if all scores pass together.

A large part of the charge in Glaze's proof falls on rare passing attempts, in which the summed scores of the corrupt parties lie far out in the tail while the honest part is low. Since a coordinator can call those attempts under any ratio, a credit saves almost nothing.

## Allowance tied to approvals

Because a toss does not require an approved message, an adversary can inflate the count. The allowance inverts the credit's role, with approved messages earning attempts.

Each process holds an *allowance*, a single integer in memory for each key and party, which no store or parent process gives. At a *start*, meaning that the host (the machine with one store that runs the party), and never a request, loads the key into a process without it, the allowance is set to $`2^{16}`$ attempts. Each approval of a message, which the application gives on a local call, adds at most $`2^{10}`$ to it, once. A toss subtracts from it the number of attempts in its pool, a pool needing more than what is left is refused before its toss, and nothing returns when a pool fails. In other words, the allowance is a token bucket that approvals refill.

As a result, quantities controlled by the host and the application bound the count. With $`2^{27}`$ starts and $`2^{33}`$ approvals, each counted once for every start under which it is taken, a party stays within $`2^{44}`$. The allowance does not reduce bytes. Because starts make up half of the count, the proof covers fewer signatures.

## Per-set counts cannot be kept in memory

[The counted form](glaze-counted.md) gives each signer set its own pool and count; an early mark, written to disk before a party reveals its secret for the pool's coin, holds its attempts to about $`2^{33}`$, which saves bytes. Each signature of such a set is then a noisy observation of the key, and observations accumulate, so each set needs a mark on disk that is never rolled back. Without the marks, [a sketched attack with estimated counts](../../proofs/lower-bounds/memory-rules.md#3-the-attack-on-counted-rows-with-no-marks) breaks a counted key at 17 of 25 after $`2^{31}`$ to $`2^{35}`$ attempts of each party.

Suppose that a set may keep signing alone at about the mean number of attempts for each release, that processes may be started at will, and that there is no clock. Then, for linear Gaussian sharings with real weights, with releases treated as observations under fresh normal noise at the mean precision, no rule held in memory can take the place of the marks. The corrupt parties restart an honest party, which forgets what it has revealed, and they gather observations until the key could keep the width the proof assumes only if the part its tests leave uncovered were zero ([the argument](../../proofs/lower-bounds/memory-rules.md)). If starts are bounded, or there is a clock with an end date, memory can hold the marks. This last claim is [a sketch](../../proofs/lower-bounds/memory-rules.md#4-where-the-bound-stops).

## Other forms at this count

Four further forms work to the same count. None of them uses the allowance, and in each of them the count is an assumption of the theorem with nothing to enforce it.

- [On a lasting engine key](glaze-lasting-pool.md), all parties first join in a setup, and later a set prepares its part of the test as the message arrives.
- With [commitments by one sample](glaze-lasting-samples.md), a proof is sent to all partners in one go. This shrinks the download of proofs. The setup of this form is [46 MB](../../benchmarks/designs/glaze-lasting-levers.md#bytes-setup-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1-generated1).
- For one nonce, [the pooled pick](glaze-pooled-pick.md) chooses among many challenges.
- [The mirrored pick](glaze-mirrored-pick.md) draws a secret sign nonce by nonce.

The first two forms keep on disk a record of each partner that failed a test, and it is never rolled back: each lost record brings a cheater closer to the MAC keys, and [enough losses](glaze-lasting-pool.md#limits) open the way to the signing key. The two picks count nonces rather than attempts.

## Limits

- The proof ends at the count, but nothing stops the signers. With commitments by one sample, reaching the count takes a party at least [380 core-years and 7 PB](../../code/calc/variants/sized_samples_prices.py) of sent bytes, or [100 and 5](../../code/calc/variants/sized_samples_levers.py) with the levers. Beyond it, the loss doubles with each doubling of attempts. On ML-DSA-65 the security level of a standard key holds [slightly past the count](../../proofs/glaze-sized.md#4-beyond-the-count), and only for one run of key generation. On a lasting engine key with its set-up on ring-LWE, at the cap of $`2^{10}`$ set-ups and stores, the level ends [near 2<sup>44</sup> or under it](../../proofs/glaze-sized-samples.md#5-limits). On ML-DSA-87 the narrower and wider keys retain ML-DSA-65's level, by estimate, up to $`2^{49}`$ and $`2^{50}`$ attempts ([the counts](../../proofs/glaze-sized.md#4-beyond-the-count)).
- The count is a premise. Either the caller rations pools, or the key uses the allowance; under the allowance no step of the protocol caps starts and approvals, and the caller counts them on disk.
- A search through many attempts for the corrupt parties' highest scores works with every rule in place. The theorem covers it up to the count, and its cost beyond the count is an open question.
- The new widths are a separate instance, and an estimate half a bit lower ends the security level slightly before the count. At 17 of 17 on ML-DSA-65 the instance has integer errors and [no estimate](../../proofs/glaze-sized.md#3-rows).
- The number of attempts still grows exponentially with the threshold, and a party still downloads $`T - 1`$ proofs.
- A pool serves one signer set, and a corrupt party can exhaust it. Under the allowance this can stall a party until approvals or a start replenish it.
- The [limits of the joined form](glaze-joined.md#limits) remain: static corruption, classical queries, and a check of all listed sets. At 17 of 17 the proof covers a dealt key only, and on no row may a process or pool be cloned or reset. [The specification](../../specs/glaze-sized.md) takes dealt keys.

## Related work and credits

The protocol and its proofs are those of the joined form, whose page lists the sources. The parameter sets for few attempts come from [the counted form](../../proofs/glaze-counted.md#6-the-rows), the other widths from [Glaze on modules](../../proofs/glaze-modules.md#3-what-it-costs), and the count and the integer in memory from [earned responses](../test-split/rime-earned.md). The allowance is a token bucket ([RFC 2697](https://datatracker.ietf.org/doc/html/rfc2697), section 3) filled by approvals. *Mithril* ([ePrint 2026/013](https://eprint.iacr.org/2026/013)), which continues the work of Borin, Celi, del Pino, Espitau, Niot and Prest, also sizes its test to a count named in its theorem (Theorem 3.2); section 3.5 of the USENIX version sets it to $`2^{50}`$ signing queries. [A second page](pingo-sized.md) applies the same count to Pingo and the other signers; [a third](glaze-lasting-ladder.md) moves the lasting forms off ring-LWE.
