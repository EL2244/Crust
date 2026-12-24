# Prepared nonces and the two thresholds of threshold BLS

Threshold BLS at 17 of 25 combines two thresholds. With a dealt key and static corruption, its proofs allow $`2f = 16`$ corrupt parties, and it is live despite $`f = 8`$ silent ones, because the other 17 finish without them. A threshold ML-DSA signer cannot have both thresholds when its nonces are prepared before the message, as shown below. The result concerns a nonce that is fixed before the message, may be used only once, and is held by parties who know only what the network tells them. Any two sets of parties that can finish an attempt on such a nonce must share an honest party. Silent parties can thereby block prepared nonces. The page gives exact counts of how many they can block, and one of these counts is unresolved. The attack duplicates the corrupt parties' state and runs them twice, a technique that [the overview of lower bounds](walls.md) introduces. Dropping a hypothesis of the result is a way to escape it, and the escapes are listed [at the end](#ways-around-the-intersection-condition).

## Background

What follows uses two facts.

The first is about local nonces. When $`f`$ parties go silent, 17 are live, and 16 of these may be corrupt. Those 17 must sign without the silent parties, so [the live signers reduce](local-nonces.md) to the hardest case, one honest signer among corrupt ones. In designs with local nonces on unchecked inputs, each signer draws its part of the nonce and no one checks what the others contribute. For these designs, [key-free proofs](../../terms.md#key-independent-simulation), which sample accepted responses from public values only, require 60,000 attempts, an attempt being one nonce paired with one challenge.<sup>[Lean](../../lean/LowerBounds/Reject/Gauss/Statement.lean); [proof](../../proofs/lower-bounds/reject-gauss.md#the-bound)</sup> The count is stated for independent key parts and an opened commitment, in a Gaussian model at fixed widths and under a heuristic.

A second count covers real pieces (the short parts that each signer makes and that no one else knows) of arbitrary density. If they do not read the key, and the key parts have one deviation on each block, the count comes to [44,000](../../proofs/lower-bounds/any-law.md), on one condition: each signer's share of the Gaussian model's variances, seen through each challenge, stays within a fraction fixed in advance, and the fractions sum to at most 1.

Other than a nonce derived from the message, three escapes from this bound matter here if any quorum is to sign while $`f`$ parties are silent:

- single-use prepared material: a jointly secret nonce, or the joint coins of [Glaze](../test-hidden/glaze.md);
- a key that expires before its leaks accumulate ([Flurry](../test-skipped/flurry.md));
- a short-lived form with looser local tests.

The third is [Rime with earned responses](../test-split/rime-earned.md). With it, any 17 of 25 can sign for ML-DSA-87's verifier, with a proof valid for $`2^{44}`$ attempts by each party. It signs under the [narrower key](../test-hidden/glaze-narrower-key.md), which has the format of a category-5 key and an estimated security at ML-DSA-65's level. Signing for ML-DSA-65's verifier is a different goal.

The other fact is that [a nonce may meet only one challenge](../across/state.md). Two responses on one nonce differ by $`(c - c')\mathbf{s}_1`$. For any pair of distinct challenges, dividing over the rationals returns the secret $`\mathbf{s}_1`$.<sup>[Lean](../../lean/LowerBounds/Copies/Statement/Nonce.lean)</sup> In FROST each nonce is guarded by the party it belongs to, and if that party goes silent the session fails. A joint nonce prepared for any quorum has no single party guarding it.

## No nonce serves every quorum

Four hypotheses underlie the attack:

- 16 corrupt parties, the number that proofs of BLS allow at 17 of 25;
- a single-use nonce, which may be used with one challenge and no other;
- a nonce fixed before the message;
- parties limited to the network, in the sense that an honest party knows nothing beyond the messages it receives.

Assume two sets can each finish an attempt on such a nonce, and no honest party belongs to both. The coalition duplicates its state and runs once on each of two messages. An honest party sees one run, and to that party the run seems ordinary. The runs are independent once the nonce is fixed; both sign with probability at least the pass rate squared, and when both do, the coalition recovers the key unless the two challenges are equal.<sup>[Lean](../../lean/LowerBounds/Copies/Statement/Robust.lean)</sup> That square comes to 1 in 26. For the tests in the standard, the true probability is around 1 in 6, because a nonce that passes once usually passes again.<sup>[computed](../../code/calc/bounds/copies.py)</sup> Figure 1 draws the attack in its upper half.

This forces any two sets that can complete the same nonce to overlap in more parties than may be corrupt. We name this requirement the intersection condition. Two sets of 17 drawn from 25 parties can have as few as $`2T - N = 9`$ parties in common. This means a nonce that every quorum may use is secure against 8 corrupt parties but not against 16. When 17 of 25 must sign, nine corrupt parties extract the key from a nonce that any 17 may spend; eight corrupt parties do not.<sup>[computed](../../code/calc/security/attacks-chain-signer-supply.py)</sup> [Note 000010](../../../000010-single-framework/README.md) has a Lean proof of the general count and shows that the count is exact for that variant of its protocol, which uses no bulletin board or trusted log: for $`n_h`$ holders, $`f`$ of them corrupt and $`e`$ of them resettable, the condition on sets of $`T`$ is $`2T - n_h \gt f + e`$ ([section 6](../../../000010-single-framework/writeup/06-layers-variants.tex)). The present setting has $`n_h = N`$ and $`e = 0`$.

Section 4 of [Kelsey, Lang and Lucks, 2022](https://eprint.iacr.org/2022/241) presents this attack for one-time hash-based keys. [Jo, 2026](https://eprint.iacr.org/2026/1668) mounted it against a published signer whose pooled nonces were shared among all parties so that any $`T`$ could use them, and recovered the key by the division above, which [Niot, 2026](https://eprint.iacr.org/2026/1386) also uses. Threshold one-time signatures whose signers do not coordinate obey the same rule ([Boneh et al., 2026](https://eprint.iacr.org/2026/2142), section 1). The rule applies equally to asynchronous reliable broadcast without signatures, where consistency and termination have separate thresholds ([Hirt, Kastrati and Liu-Zhang, 2020](https://eprint.iacr.org/2020/958)).

A design may limit which sets can finish a given nonce. An attacker whose coalition is fixed before the run must then guess which parties two such sets will both contain. This guess brings the attacker's success probability down by at most 21 bits with 25 parties, and by at most 89 bits with 100. To find the two sets, it tests its coalition joined with each set of other parties, which makes $`2^9`$ tests for a batch with 25 parties and $`2^{34}`$ with 100. Under adaptive corruption, an attacker that corrupts parties as the run proceeds replaces the guess with a search. It runs these tests for every coalition, which takes $`2^{30}`$ and $`2^{123}`$ look-ups among $`2^{22}`$ and $`2^{90}`$ distinct sets, or it compares the sets pairwise if the rule lists them.<sup>[Lean](../../lean/LowerBounds/Copies/Statement/Guess.lean) for the probabilities; [computed](../../code/calc/bounds/copies.py)</sup>

The intersection condition does not bind a nonce that is derived from the message and not prepared. [Four outside helpers](../test-opened/stateless-helpers.md), one of whom may be corrupt, derive such a nonce for any $`T`$ of $`N`$ signers. In a sketch, they are stateless and attain both BLS thresholds, provided three honest helpers are online and an honest coordinator with a timer drives progress.

## Nonces blocked by silent parties

A nonce that satisfies the intersection condition can be used by only a few quorums, which gives silent parties a way to block prepared nonces. We count them in batches, which are groups of nonces. To approve a message is to agree to sign it, and an approval binds all the nonces in a batch to that message. A batch contains enough nonces that finishing it results in a signature. A public rule states which sets of parties may finish any given batch, and opens a new batch when the earlier ones are stuck. Any such rule has to satisfy the intersection condition. We ask how many batches $`f = 8`$ silent parties can block.

The first case has delays bounded in normal operation, so that silence is detected, although safety must hold even when they are not bounded. With $`N'`$ live parties left, two sets of $`j`$ of them overlap in at least $`2j - N'`$ parties. The intersection condition demands that this overlap exceed 16, the count of corrupt parties. This forces the best rule to require more than $`(N' + 16)/2`$ live parties.

When $`N' = 25`$ the rule calls for 21 parties, made up of the 16 corrupt ones and five of the other nine. By silencing five of the nine, the attacker blocks the batch and leaves 20 live. With 20 live parties the rule calls for 19, three of the four honest parties left among them, and two silent parties are enough to block the second batch. With 18 live parties the rule requires all 18, and the third batch falls to one more silent party. By then all eight silent parties are spent.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/bounds-two-thresholds-dark.svg">
  <img src="../../figures/bounds-two-thresholds.svg" width="640" alt="Two quorums of 17 that share 16 corrupt parties put two challenges on one prepared nonce, which gives the key. Under tied quorums, silence halves the nine other parties three times before a batch signs.">
</picture>

**Figure 1.** Upper panel: the attack that makes the intersection condition necessary, with honest parties A and B each signing with the same 16 corrupt parties. Lower panel: the preceding count for 17 of 25 with bounded delays, ending with three blocked batches.

No rule improves on this count. The argument has the 16 corrupt parties answer every time and splits the other live parties into two halves. The intersection condition lets at most one half finish together with the 16. The attacker keeps the half that cannot finish and silences all the others.

When delays are unbounded, a slow party may return, which keeps a blocked batch open. One design has each answer cover all open batches and applies the same rule, whose quorum starts at 21, to the parties that answered last. The design does well because a blocked batch waits for its own set of silent parties. The first batch waits for five of the eight, and each later batch for at least one further party, so at most four batches can be blocked.<sup>[proof](../../proofs/lower-bounds/copies.md#5-how-many-batches-can-silent-parties-block)</sup>

In some designs a batch cannot finish unless a named party answers, much as a FROST session cannot finish unless each of its signers takes part. There, each silent party blocks one batch. [ROAST](../ground/yardsticks.md) starts a new session each time $`T`$ parties are idle and runs at most $`N - T + 1`$ sessions ([Ruffing et al., 2022](https://eprint.iacr.org/2022/550), Theorem 4.3), which makes its session count optimal among designs with named parties. A ROAST session lasts one round. For $`N = 3f + 1`$ and sessions of $`R`$ rounds, ROAST's rule can be pushed to $`2^{\min(f, R)}`$ or $`3^{\min(f, \lfloor R/2 \rfloor)}`$ sessions, which passes $`f + 1`$ from four rounds on at 25 parties and six at 100.<sup>[Lean](../../lean/LowerBounds/Copies/Statement/Robust.lean)</sup> If no one is idle at the start, as is the case in ROAST, it can be pushed to $`\binom{f + R}{R}`$ sessions for $`R \le 2f + 1`$, which is the maximum.<sup>[proof](../../proofs/lower-bounds/robust.md#3-roasts-rule-on-long-sessions)</sup>

Table 1 gathers the three counts for the BLS setting at any size, with $`N = 3f + 1`$ parties and quorums of $`2f + 1`$, which leaves room for $`2f`$ corrupt parties and $`f`$ silent ones. With 25 parties, $`f`$ is 8.

**Table 1.** Batches for one message that $`f`$ silent parties can block against the best public rule that draws no coins, at $`N = 3f + 1`$ with $`2f`$ corrupt.<sup>[Lean](../../lean/LowerBounds/Copies/Statement/Count.lean)</sup> The entry "13 to 17" runs from a lower to an upper bound, and the third row also holds under bounded delays. The proofs write $`a`$ for this $`f`$.

| Setting | Count | 25 parties | 37 | 100 |
|-|-|-|-|-|
| bounded delays | $`\lfloor \log_2 (f+1) \rfloor`$ | 3 | 3 | 5 |
| unbounded delays | at most $`\lceil f/2 \rceil`$ | 4 | 6 | 13 to 17 |
| a named party must answer | $`f`$ | 8 | 12 | 33 |

Three caveats apply to the table.

- The count is of wasted batches. Delay is not counted, as batches can run in parallel.
- The second row holds only if a finished batch results in a signature. If an approval instead covers just one nonce, the test may reject a finished attempt. With the rule for unbounded delays, a rejection then exhausts the first quorum of 21, and the count can climb to $`f`$. Under every rule the count rises to $`f`$,<sup>[Lean](../../lean/LowerBounds/Copies/Statement/Count.lean)</sup> although the silence schedule behind this result may need $`f(f-1)/2`$ rejections in a row, and that many in a row are likely only when $`f`$ is small.
- Of the methods we know, only one achieves the first two rows. It works with material that any $`T`$ parties can finish once a quorum has approved, and that material has to be made by a preprocessing mechanism of its own. [Depth-one encrypted preprocessing](../test-hidden/obstacles.md#matching-both-thresholds-of-bls) is an idea for such a mechanism; its security proof, proof system and key generation are open.

## Restarts and restored disks

The same two copied runs work against prepared attempts saved to disk. The premise is that a disk can be restored while its old process runs on, or restored twice, as happens with a backup or a failover. At 17 of 25, if 16 parties are corrupt, nine are honest. These nine hold an attempt designed to stay open, still able to sign, when any five of them restart from their disks. Divide them into a group of four and a group of five. The first run is made of the old processes of the four and restored copies of the five, and the second run swaps the roles of the two groups. Every process observes one normal run, but the nonce is paired with two challenges. In a nearby schedule, a fork reveals the key after one party is cloned, or after one signer's record is lost at a restart. Holding values in memory only protects the key against the clone, and keeping the record protects it against the restart.<sup>[computed](../../code/calc/security/attacks-chain-signer-supply.py)</sup>

The general case has $`g`$ honest parties holding an attempt that stays open when $`b`$ of them restart and $`m`$ fall silent. Whenever $`g \le 2(m + b)`$, the parties divide into two halves, neither larger than $`m + b`$. In each run, one half keeps its old processes, $`b`$ or fewer parties of the other half are restored, and the rest of that half is silent. When $`T - 1`$ parties are corrupt, $`g`$ is bounded by $`N - T + 1`$. Putting these together, a safe attempt can remain open only when $`m + b \le (N - T)/2`$, where the right-hand side is 4 at 17 of 25. A prepared attempt, in particular, cannot outlive a cold start, in which all honest parties restart.<sup>[Lean](../../lean/LowerBounds/Copies/Statement/Robust.lean)</sup> A signer's record on a disk that can be neither copied nor rolled back escapes this limit.

## Ways around the intersection condition

The intersection condition is that two sets able to finish one prepared nonce overlap in more parties than may be corrupt. Getting around it means abandoning one of the four hypotheses.

- 16 corrupt parties: tolerate only $`f`$, after which every quorum may finish every nonce ([Gyre](../test-opened/gyre.md)).
- A nonce fixed before the message: derive the nonce from the message under encryption and prepare nothing ([the generic signer](generic.md)).
- Parties that hear only the network: bind each nonce to its message through an outside log that keeps its safety against $`2f`$ corrupt parties, or let safety hinge on clocks.
- A single use: build material that survives $`f + 1`$ uses, accepting its overhead even when no party is silent.

Alternatively, the live parties can generate their nonces among themselves with a preprocessing mechanism that remains secure when only one party is honest ([unaided Moulin](../test-hidden/moulin-unaided.md)). These sessions have named signers, so under bounded delays their count is the third row of Table 1, for a named party that must answer. Their many rounds make that count only a lower bound under unbounded delays.

Identifiable abort is added to these sessions by two designs: a variant of Rime, [forced draws](../test-split/rime-forced.md), and a variant of Glaze, [Glaze on samples with names](../test-hidden/glaze-lasting-forced.md). Both produce signatures that ML-DSA-87's verifier accepts, under [the narrower key](../test-hidden/glaze-narrower-key.md), whose level is at or above the estimated level of ML-DSA-65 but not at category 5. An honest coordinator and a public log with a clock are prerequisites of both. The second adds a dealer to that list and tolerates $`N - T`$ or fewer corrupt parties. Any party that made a session fail through a false message is identified, as is any party that fell silent after it joined and approved. Corrupt parties who evade identification can still cause some failures. For both designs the argument is a sketch, for static corruption.

Preprocessing that needs an honest majority is useful here only at small thresholds. These mechanisms tolerate $`f`$ corrupt parties only if $`2f + 1`$ parties are live, and $`T - 1`$ corrupt parties push that need to $`2T - 1`$ live ones. They can support 3 of 5 if all parties are live, but never 17 of 25.<sup>[Lean](../../lean/LowerBounds/Copies/Statement/Guess.lean)</sup>

## Open problem

The exact count without clocks, that is, how many batches $`f`$ silent parties can block when delays are unbounded (the second row of Table 1), has not been determined. For that row the upper bound is $`\lceil f/2 \rceil`$. In general the count is at least $`0.35f - 1`$,<sup>[Lean](../../lean/LowerBounds/Copies/Statement/Forms.lean)</sup> and a sharper count, the source of the 13 in the table, matches the upper bound for $`f`$ up to 8 and at 10 and 12.<sup>[computed](../../code/calc/bounds/copies.py)</sup> Searching all rules that satisfy the intersection condition, with an attacker who may also silence corrupt parties, yields $`\lceil f/2 \rceil`$ for every $`f`$ from 9 through 14.<sup>[computed](../../code/calc/bounds/copies_sat.py)</sup> This is not an easy question, because a proof of $`\lceil f/2 \rceil`$ for a fixed coalition would include half of [Lovász's bound](https://doi.org/10.1016/0097-3165%2878%2990022-5) on the chromatic number of Kneser graphs.<sup>[proof](../../proofs/lower-bounds/copies.md#5-how-many-batches-can-silent-parties-block)</sup>

## Related pages

- [Counting, copies and prepared nonces](../../proofs/lower-bounds/copies.md) gives the model and the proofs, and covers rules whose quorums are kept secret.
- [Leaks and counts](leaks-and-counts.md) and [resharing](handover.md) apply the same two copied runs to a budget and to a change of committee.
- [Secret coins for any signer set](../../proofs/lower-bounds/coin-stores.md) turns the same argument on Glaze's coins. [A lasting engine key](../test-hidden/glaze-lasting-pool.md) circumvents it and so releases Glaze from pools for fixed sets. Glaze's [finished coins](../test-hidden/glaze-menu-rounds.md#three-new-steps) satisfy the intersection condition, since all 25 parties produce them and any 17 sign on them after a vote of 21. That is the quorum the condition requires with 25 live parties.
- [A lasting key on every block](../chain/every-block-keys.md) builds a pool of nonces that satisfies the intersection condition and tolerates 8 corrupt parties.
