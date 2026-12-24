# Ogive: three-round signing without discarded commitments

Ogive is a threshold signer for three or four active parties, of whom at most one is corrupt. After the message it signs in three rounds, with roughly the traffic of a five-round schedule. Its foundations are [Rime in turns](../test-split/rime-in-turns.md), in which each signer tests the piece of the key that it holds, and [Glaze on committees](glaze-committees.md), in which all pieces share a single joint test.

ML-DSA signing proceeds by repeated attempts. An *attempt* combines one nonce with one challenge. The rejection test decides whether its response may be released, and the attempt either passes or fails. For small groups, our signers with local nonces need between three and four attempts per signature. For a three-round finish after the message, such a signer opens eight to ten commitments simultaneously and tests them as one batch. All commitments after the first pass are discarded. As a result, a three-round schedule costs 1.35 to 1.75 times the bytes of a five-round one (the rivals up to five holders in [Table 2](../../proofs/ogive.md#4-rows-and-costs) and [Table 4](../../proofs/ogive.md#5-a-grid-other-options-and-roads-that-lose) of the proof).

When no more than one party cheats, Ogive retains those commitments. Its nonce is assembled from *pieces*. Each piece is a short vector known to the parties generating it and held by two parties, both of whom expand it from one shared [stream](../../terms.md#streams) of seeded pseudorandom output. This way no outcome of the test can be misreported, and the commitments after the first pass are returned for a later signature to use.

Round counts here are averages and include only rounds after the message. On average a three-round schedule needs 3.2 rounds, because any batch of attempts without a pass adds a round. A two-round schedule averages 2.25.

Ogive comes in two forms.

- *Two pairs.* The parties are split into two teams, each holding one piece of the key. In each team, two parties sign as a pair and apply Rime's test to the team's piece. Each of the four parties sends 4.8 kB per signature, which takes 3.2 rounds.
- *Three signers.* The key is split among $`N`$ parties so that any two of them hold it. Three of them sign and form three pairs, all covered by a single joint test, following Glaze on committees. A signer sends 5.9 kB at 3 of 3 and 7.0 kB at 3 of 5, over 3.2 rounds.

| | Ogive |
|-|-|
| Setting | one corrupt party, static or adaptive, and a corrupt coordinator; any three signers of a group, on [rows](../../terms.md#row), or parameter sets, up to $`N = 13`$ (specified up to 5), or two pairs from two teams |
| Verifier and key | stock ML-DSA-65 (unmodified FIPS 204), one long-term key |
| Assumptions for the signature distribution | on [stock pieces](../../terms.md#piece), MLWE and SelfTargetMSIS at ML-DSA-65's parameters (ML-DSA's own lattice problems); on [Gaussian pieces](../test-split/rime-shorter.md#rebalanced-key), MLWE at rebalanced widths (those problems at other parameters); MSIS, for the count of signatures on a message; random oracles, classical or [quantum](../../proofs/ogive-quantum.md) |
| Assumptions for the computation | ML-KEM-1024 and ML-DSA-87 in key generation, a PRF and a hash (the standards) |
| Rounds and bytes | three after the message (3.2 on average), or two for two pairs; at 3.2 rounds a signer sends 7.0 kB at 3 of 5, and each party of two pairs 4.8 kB ([measured](../../proofs/ogive.md#6-measured-costs-and-rules-that-cannot-be-dropped)) |
| After a deviation | abort, with no cheater identified |
| State | seeds on disk; commitments, records and a pool in memory, for one set of parties |

[The proof](../../proofs/ogive.md) derives a theorem for each form from the lemmas of Rime and of Glaze on committees. It extends to [the specified steps](../../proofs/ogive-as-specified.md), [cloning](../../proofs/ogive-cloning.md), [other committees](../../proofs/ogive-committees.md) and [quantum queries](../../proofs/ogive-quantum.md), with [programs in integers](../../proofs/ogive-integers.md) up to $`N = 5`$ and [one for the score](../../proofs/glaze-committees-integers.md#3-what-it-serves) above. [Lean](../../lean/Ogive/Main.lean) verifies both theorems for classical queries and no copied state, with the key and the preprocessed material modelled as ideal. [A specification](../../specs/ogive.md) and [a crate](../../code/ogive) sign for stock verifiers. No bound is proved for the crate itself.

## Opening commitments before the message

Signers on shared nonces, [Frazil](frazil.md) among them, already avoid discarding commitments. They open commitments before the message and keep every challenge fresh by means of a *late coin*, a random value that remains unknown until the attempts to be tested are fixed. The attempts are tested in order, and every commitment after the first pass is returned to the free supply.

If nonces are local, this becomes unsafe once a cheater is able to report a pass as a failure. The commitments after the pass have already received their challenges. Should the cheater admit the pass, they return to the supply and are later given new challenges. Should it report a failure, the next of them is tested immediately, on the challenge it has already received. This lets the cheater decide, after seeing a challenge, whether a commitment is tested on it; the simulator, by contrast, can answer only one challenge per commitment.

Pairs rule this choice out, since each pair includes an honest party and the next attempt in the order opens only with that party's consent.

The two forms have a common framework. Prior to any message, commitments are opened in blocks of up to 64 by commit-and-reveal, which takes two rounds per block. Every party holds in memory a record per attempt marking it as free, listed or spent. Each form additionally prepares material in advance that serves one set of parties, its *pool*, described with each form below. After the message, three rounds follow.

1. **List.** The coordinator's request lists up to 64 free attempts; each position in the list is termed a *place*. Each party (an [approver](../../proofs/ogive.md) only once it approves) sends for every pair it is in its half of a coin, derived from the pair's stream and the digest of the list.
2. **Test.** Every party checks those parts of the coin that belong to pairs it is in. From the coin, each place gets a small public shift $`\mathbf{y}^+`$ (the *late shift*), and the challenge is a hash of $`\mathbf{w} + \mathbf{A}\mathbf{y}^+`$, with $`\mathbf{w}`$ the commitment. The parties test the first few places and send values that let the coordinator read off the outcomes, up to the first pass. If none of them passes, one more round handles the next few.
3. **Release.** The coordinator *calls* the first pass, meaning that it announces which place it takes to be the first pass. Next, each party sends its half of the response. The pass and the failures preceding it are spent, while the places after the pass are free once more.

The key fixes a number $`T \ge 2`$ of participating parties that approve each list; any other participant is a *helper*, a party that answers only when asked. With helpers, three signers can support 2 of 3, and two pairs 3 of 4 or 2 of 4.

Because the coin requires a value from every honest party, no challenge is known before all honest parties have agreed to the list.

Consider, for instance, a list of five places with true outcomes fail, fail, pass, fail and pass. Places 1 and 2 show a failure and place 3 signs. Places 4 and 5 have each received a challenge, yet nothing about them is shown, neither outcome nor response. In the next list a fresh coin gives them a new shift and hence a new challenge.

The simulator depends on this order. When a commitment opens, it fixes a shift, a challenge and a response, and plants them in the single list in which the attempt is tested; it must know that list when the coin opens. This is why places are tested in order, up to the first pass, and why nobody can test a later place and still release. With two pairs, a chain of keys enforces the rule; with three signers, a masked opening and a claim bound to the call do so.

## Two pairs

Within each team, the pair draws its nonce from one stream and runs Rime's test. Each of the pair's two parties sends half of each vector. The result for a pair is an accept bit at each place, its *flag*, and a place passes when the flags of both pairs are set. The flags must reveal the first joint pass, but nothing that comes after it.

Place by place, a party sends the flag of its pair along with one of two keys, either a pass key or a fail key. Both keys are derived from a *link key*, which the other pair draws from its stream and the party takes only once for each pool. As a result, the party and the other pair are the only ones able to form them. A value derived from the link key is also an input to the coin. In the two-pair case, a pool is made in one round, before the message.

Flag and key (a bit and 32 bytes) go out encrypted under the pair's *chain value* for the place, a hash of the same value for the previous place. The coordinator reads the messages of a pair in order, until it can no longer compute the chain. At a place where the pair failed, its chain continues unaided. At one where the pair passed, its chain continues only with the fail keys from both parties of the other pair.

| Flags of pairs A and B | Chain of A | Chain of B |
|-|-|-|
| fail, fail | continues | continues |
| pass, fail | continues with B's fail keys | continues |
| fail, pass | continues | continues with A's fail keys |
| pass, pass | stops, since B sent its pass keys | stops, since A sent its pass keys |

A cheater cannot get around the joint pass in the last row. In the other pair one party is honest and sends its fail key only when the failure is real, so the chains stop at the first joint pass. A cheater can follow the chain of the pair it belongs to, but it knows that pair's flags in any case. The point is that the chain of the honest pair stops.

The call presents each party with a hash of its chain value and of both pass keys from the other pair. The party can form those keys, so it tests the hash, which the coordinator can form only if the other pair passed at that place. If the hash fits and its own pair passed there as well, it sends its half of the response, and the places that follow are freed.

Alternatively, two pairs can sign in two rounds after the message. The halves of the response then accompany the flags, under the same keys. A party holds a half at each place where its pair passed, which means the count of halves would leak flags after the first joint pass. The request accordingly sets a number of *slots*, usually three or four, and each party fills any slots it does not use from the stream of its pair, and likewise its flags and keys at the places after the one that takes its last slot.

## Three signers

Three signers make up three pairs, with each signer in two of them. Local tests on three pieces would need too many attempts, and for that reason the signers stay with the joint test of Glaze on committees. Each pair provides a [*count*](glaze-committees.md#the-rejection-test-on-a-grid) on the attempt, an integer computed from its part of the test, and the attempt passes when a secret geometric number $`E`$ reaches the total of the three counts. For every attempt, Glaze on committees opens $`E`$ minus the counts. Here no place after the first pass may reveal anything, so outcomes are the only thing allowed to open, and only up to the first pass. Since no signer knows all three counts, an outcome is looked up in a table prepared in advance.

### Truth tables

A truth table is a one-time object: it is made in advance by MPC on bits and consumed at one place. It contains $`E`$, a mask for each pair, and 64 shared pass bits, one for each possible value of the masked sum, in which the three counts are added under their masks. A table costs each party 199 bits, and on the rows that need 128 values the cost can reach 289.<sup>[computed](../../code/calc/variants/ogive_costs.py)</sup> A shared bit is split into three additive pieces, one per pair, and a signer holds two of the three. For three signers the pool is a stock of these tables, filled in 31 or 32 rounds, all of them before the message. In the first round, the *toss*, each signer commits to fresh random bytes for the pool.

After the coin, a signer knows the masked counts of the two pairs it belongs to. It lacks the masked count of the pair formed by the other two, and without that count the signer cannot tell which of the 64 bits is the right one. For all 64 possible values of the missing count, it sends its term of the pass bit, each under a pad. The next signer knows that count and sends the one matching pad. The masked counts are also sent to the coordinator, showing it which term to read.

### Opening only the first pass

Separate openings of the bits would reveal the passes that follow the first. To keep them hidden, the look-up carries not a bit but a vector. The bit of place $`k`$ is multiplied by a vector with 1 at position $`k`$, zeros at the positions before it and random shared bits at those after it, and nothing is opened except the sum of these products over all places. In that sum, the entries before the first pass are zero, the entry at the first pass is 1, and those after it are random. The table below works through four places, and each `r` in it is a random bit.

| Place | Pass bit (hidden) | Vector | Product |
|-|-|-|-|
| 1 | 0 | `1 r r r` | `0 0 0 0` |
| 2 | 1 | `0 1 r r` | `0 1 r r` |
| 3 | 0 | `0 0 1 r` | `0 0 0 0` |
| 4 | 1 | `0 0 0 1` | `0 0 0 1` |
| opened sum | | | `0 1 r r` |

The pass at place 4 only flips a bit that is random to begin with, leaving the opened sum with nothing to reveal about it. A stage of nine places costs [380 bytes](../../proofs/ogive.md#4-rows-and-costs).

### Binding the call

A signer's response travels sealed under two keys, and each of the other two signers contributes one of them. Even so, the coordinator could call a place other than the first pass. A call thus states a claim: failures at the places before this one, and a pass at it. Of every pass bit a signer holds two pieces, and it computes the third from the claim. It hashes the three, along with the masked counts, into a *label*, and the call fills in the count that the signer lacks. The keys that seal the response are computed from the label. Each of the two honest signers holds the piece and the count that the other is missing, so their labels coincide only if the claim is true. Later the coordinator shows each signer the sum of its two keys, and the signer frees the places after this one only if this sum equals the value that it forms itself.

A label has few secret bits. Any value that a cheater sees, and can also form from the label under the keys it holds, would let it find those bits by trial. To deny the cheater that, each such value travels under *cancelling masks*, drawn from the pairs' streams, which cancel only on equal labels. As an example, the two keys that seal signer 1's response are sent by signers 2 and 3. Each of them adds a mask taken from their pair's stream, which signer 1 does not have, and computed on the label it formed. If the labels agree, the masks cancel in the sum of the two keys. Masking this way adds no bytes, and a false claim reveals nothing.

The label is never sent, and a coordinator outside the three cannot form it before the release. The mask on a response is therefore derived from the sum of its two keys and a public digest of the coordinator's requests. Once both keys, each computed on the response's label, have reached it, the coordinator takes the mask off.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/ogive-pairs-dark.svg">
  <img src="../../figures/ogive-pairs.svg" width="640" alt="Three parties form three pairs, each with a piece of signing key, nonce, coin and verdict. Cheater 3 lacks pair 12's. Five commitments open ahead. A late coin gives fresh challenges. Hidden verdicts are fail, fail, pass, fail, pass. One sum opens, random behind the first pass. A true call opens the response, spends three attempts and frees two. Parties 1 and 2 compute missing pieces from the call, and their sealing key fits only if both agree.">
</picture>

**Figure 1.** The list of five places from the example, run by three signers: fail, fail, pass, fail, pass. Each place adds its pass bit, times fresh random bits, to all the places after it, and of these terms the drawing shows only that of place 3. Several safeguards do not appear in the drawing: each commitment is opened once, by commit and reveal; each party verifies its parts of the coin; each outcome is read under pads from a truth table that is fresh, hidden and checked; the list, the coin and the masked counts are inputs to the hash as well; sealing keys are sent under cancelling masks; a list releases once, a list that stalls spends all its attempts, and memory is never cloned.

## Security

An attempt is read at its *live* place or nowhere: the place it holds in a list in which no earlier place has passed. At that place it shows an outcome, and on the first pass a response, in the same way as an attempt in the proofs for Rime in turns and for Glaze on committees. An attempt placed after the list's first pass shows nothing, so a later list can set it a new challenge. The bounds of both proofs are consequently unchanged in form.

A message is considered signed once all honest parties of a set have sent their halves of the coin for one list on it, even if no response is released. A signature on any other message is a forgery. It follows that a signature is backed by $`T - 1`$ honest approvals of one list, or by $`T`$ if the corrupt party is not among the approvers. In three rounds a pass becomes known before its response leaves, and no bound counts at release ([notions](../../proofs/ogive-notions.md#5-levels)).

- For two pairs the factors are those of Rime, 1.51 on MLWE and on SelfTargetMSIS, for $`2^{64}`$ times 12 or 9 opened attempts.
- Three signers lose [1.6 to 2.2 bits](../../code/calc/variants/ogive_integers.py) through $`N = 5`$ for $`2^{70}`$ prepared attempts, at an advantage of $`2^{-204}`$. Each key generation adds an error of about $`2^{-125}`$ that no count of hash calls drives; at $`2^{128}`$ hash calls and one key generation the small terms of [the specified steps](../../proofs/ogive-as-specified.md#2-the-theorem) add up to $`2^{-121.2}`$. No approval is required for these attempts, and the code leaves them uncounted. For adaptive corruption, three signers' attempts are counted in each pool on which two parties have sent their last message.

Doubling the number of key generations, which the host counts from their start, loses one bit, and adaptive corruption a factor of $`N`$. The adaptive statement is made under a premise on the count of key generations, for a message approved by fewer parties than the required number, a corrupt party counting as one of them ([proof](../../proofs/ogive.md#2-three-signers-under-one-test)).

Lean checks both theorems in a model with classical queries and one ideal key, in which the truth tables and the keys of parties, pairs and sets are also ideal. In the two-pair case, the Lean bound contains [terms specific to it](../../proofs/ogive.md#3-two-pairs-with-local-tests). The adaptive adversary there corrupts only between two steps, never during key generation or while pools are built ([Lean](../../lean/Ogive/Main.lean "Ogive.Main.threeAdaptive, pairsAdaptive")). Under this model, the static bound for three signers on the twelve specified parameter sets ($`N \le 5`$) is $`2^{-124} + 5x`$ at $`2^{70}`$ attempts, $`2^{128}`$ hash calls and $`2^{100}`$ other moves of the adversary, with $`x \ge 2^{-204}`$ bounding the sum of the two advantages ([Lean](../../lean/Ogive/Figure/Main.lean "Ogive.Main.threeFigure")). The term $`2^{-124}`$ is what the scheme adds beside the factor on $`x`$, not its level: as against stock ML-DSA-65, [a search among the $`2^{225.3}`$ challenges](../../security/margins.md#conventions) wins with a chance near $`2^{-98}`$ in $`2^{128}`$ calls, which puts $`x`$ above $`2^{-101}`$ for such a forger.<sup>[estimated](../../code/calc/terms/challenge_search.py)</sup>

## Costs

One option is open to both forms. In the *grid* option, a pair draws its nonce so that each coefficient of its commitment is one of a few hundred public points, and sends the point's index. Both forms are compatible with [the grid](../test-split/packed-responses.md), because the two holders of a piece draw from one stream and indices add over a ring ([proof](../../proofs/ogive.md#5-a-grid-other-options-and-roads-that-lose), and [in integers](../../proofs/ogive-integers.md#2-draws-on-a-grid) at the specified parameter sets).

For stock pieces the assumptions are the lattice problems behind ML-DSA, and for Gaussian pieces MLWE at rebalanced widths, as in the table above.

| Who takes part | Pieces | 2.25 rounds | 3.2 rounds | 5 rounds |
|-|-|-|-|-|
| three of three (or 2 of 3 with a helper) | stock | – | 6.0 (5.5) | 5.6 (5.2) |
| 3 of 5 | stock | – | 6.7 (6.2) | 6.2 (5.7) |
| 3 of 5 | Gaussian | – | 5.0 (4.7) | 4.7 (4.4) |
| two pairs (3 of 4 with a helper) | stock | 9.8 (9.2) | 4.8 (4.3) | 4.5 (4.1) |
| two pairs | Gaussian | 7.3 (6.9) | 3.9 (3.6) | 3.8 (3.5) |

**Table 1.** kB sent by one party for a signature, by the mean number of rounds after the message; on a grid in brackets. One corrupt party, pools of 1,024 truth tables, responses of 20 bits ([computed](../../proofs/ogive.md#4-rows-and-costs)). A dash marks the joint test of three signers, which does not fit two rounds; its five-round cells are [computed on the proved parameter sets](../../code/calc/variants/ogive_on_rows.py). At 3.2 rounds with no grid, three signers send 6.0, 6.3 and 6.7 kB at $`N`$ = 3, 4, 5 on stock pieces, and 4.6 to 5.0 kB on Gaussian pieces. Pools and blocks are ready when the message arrives. The cells on a grid are [estimated](../../proofs/ogive.md#5-a-grid-other-options-and-roads-that-lose).

In runs of the crate, three signers sent 5.9, 6.3 and 7.0 kB at $`N`$ = 3, 4, 5 on stock pieces, and 4.8 to 5.1 kB on Gaussian pieces. At 3 of 5, a signer sent 7.0 kB in 3.24 rounds, or 6.2 kB on a grid, and worked 7 to 10 ms per signature. Two pairs sent 4.8 kB in 3.19 rounds on stock pieces and 3.8 kB on Gaussian pieces, and 10.1 kB in 2.22 rounds ([measured](../../proofs/ogive.md#6-measured-costs-and-rules-that-cannot-be-dropped)). At 3 of 5 near 3.2 rounds a signer downloads 9.0 kB on stock pieces and 6.1 kB on Gaussian ones, or 8.0 and 5.6 kB on a grid. On stock pieces Glaze on committees receives more, and so does Rime in turns with [accept bits first](../../terms.md#accept-bits-first) alone. Rime in turns in its cheapest form, packed, on a grid and on a mix of schedules that no theorem covers, receives less on both kinds of pieces, so Ogive leads it in bytes sent and not in bytes received ([estimated](../../code/calc/variants/ogive_costs.py) for Ogive and Glaze on committees, [estimated](../../code/calc/variants/small_groups_costs.py) for Rime in turns).

The gain is largest near three rounds, where the other local-nonce designs discard commitments. Three signers with no grid send 28 to 38% less than Rime in turns at 3.2 rounds and 7 to 13% less at five, even against its cheapest form, which uses the grid and [packed responses](../test-split/packed-responses.md) and at 3.2 rounds runs a mix of schedules on one key, where [its theorems](../../proofs/rime-in-turns.md#3-the-model-and-the-theorems) fix one schedule. They also send and download less than Glaze on committees. Two pairs are ahead of Rime in turns near three rounds; in two rounds they need the grid to match it, and in five they match it or fall behind. With a fifth party in the group, Rime in turns is ahead in two rounds and in five, and roughly level in three on Gaussian pieces.

As a sketch, the chain of keys extends to more cheaters: groups of $`f + 1`$ instead of pairs tolerate $`f`$ cheaters, with $`(f + 1)^2`$ parties. By a count, nine parties with two cheaters would send less than a joint test on three groups (on stock pieces only below four rounds). Sixteen with three cheaters would send more than a joint test on four groups on stock pieces, and about as much on Gaussian ones ([sketch](../../proofs/ogive.md#5-a-grid-other-options-and-roads-that-lose); [estimated](../../code/calc/variants/ogive_costs.py)).

## Limits

- Two parties hold the key; a second corruption, whenever it happens, reveals it.
- Security relies on records held in memory. The key is revealed if two honest parties of one pair are cloned or reset on one pool while a cheater is in the set, or if all parties are (measured on the crate: [on two pairs](../../code/experiments/attacks-pingo/tests/ogive/pairs.rs), 9 of 9 second responses on one nonce forge with a cheater in the other pair and 10 of 10 with all reset; [among three signers](../../code/experiments/attacks-pingo/tests/ogive/three.rs), 17 of 17 with all reset; [output](../../code/experiments/attacks-pingo/outputs/ogive.out)). Once a pool is finished, both forms tolerate its being cloned, provided each pair keeps a sound party ([proof](../../proofs/ogive-cloning.md)). With two pairs, the pair of the team without a cheater must contain one party that is never cloned and whose random bytes are fresh. In the other pair, clones taken before their link keys arrive let one hash call test a key per clone ([proof](../../proofs/ogive-cloning.md#4-two-pairs)). With three signers, no more than one honest signer may be cloned on any pool, no more than one may have tossed it with random bytes that were chosen, known beforehand or repeated, and the bound covers up to $`2^{98}`$ further releases ([proof](../../proofs/ogive-cloning.md#2-three-signers)). Three signers tolerate no clone during the making of a pool, and no signer that starts two runs on one request with the same random bytes.
- Reused random bytes compromise the key. A signer that restarts its pools from the same random bytes leaks bits of its truth-table masks. If the repetition continues, the cheater sees in every list the count at each scored place after the first pass. A least-squares fit to the counts of the released nonces finds the key after about 1,000 lists (crate measurements: [three signers](../../code/experiments/attacks-pingo/tests/ogive/three.rs), [output](../../code/experiments/attacks-pingo/outputs/ogive.out); [steps](../../proofs/ogive.md#7-copies-other-committees-and-limits)). A host closes this case and leaves the messages as they are, computing the bytes of each toss from a stored secret key, a stored number that each process raises before its first toss and that no restart or restore lowers, a count of the tosses of the process, the request and bytes of its source. This holds for classical queries while no process is cloned ([proof](../../proofs/ogive-cloning.md#6-key-generation-and-the-specified-form)). A count held only in memory falls short ([play](../../code/experiments/attacks-pingo/tests/ogive/three.rs), [output](../../code/experiments/attacks-pingo/outputs/ogive.out)).
- Cheaters are not identified. An approval serves one list, a rule that the host keeps, and each new list on a message can produce one more signature, [and no more](../../proofs/ogive-notions.md#3-the-count) under MSIS. Strong unforgeability and bounds that count at release hold in two rounds for classical queries; in three rounds both are open questions.
- The host has to tie each approval to the committee and the party that it was given for; otherwise [a second committee can spend it](../../proofs/ogive-committees.md#1-game-and-rule) on this key.
- Preprocessed material is tied to a single set of parties and is lost on a restart or after an idle time shared by the set. At 3 of 5, each signer sends 92 kB of messages for a pool of 1,024 truth tables and a block of 64 commitments, and the pool is enough for roughly 100 signatures. A first signature needs 14 kB with probability 0.88, or 21 kB with probability 0.96. From about four signatures between restarts on, Ogive is less expensive than Glaze on committees ([computed](../../code/calc/variants/ogive_costs.py)).
- A list that stalls uses up all of its attempts.
- Two pairs require two parties from each team, which is why they cover all four of four, or three sets of four among five. In a team of two, or among three signers at $`N = 3`$, losing a single seed ends the key.

## Related work

- Both the chain and the return of places after the first pass are taken from [two-round Moulin](moulin-two-rounds.md). The late shift is modelled on [Groth and Shoup](../../references.md#gs21-presig) and [Shoup](../../references.md#shoup23). [Frazil](frazil.md) applies these tools to shared nonces, reaching 59 kB at 3 of 4 while relying only on the standards.
- With [second listings](../test-split/packed-responses.md), a local commitment can be listed again, subject to a cap, without a chain. [ML-DSaaS](../../references.md#ml-dsaas) opens commitments in advance under a late salt supplied by a client, or by a client and a relayer of which one is honest.
- The truth table here is a [one-time truth table](../../references.md#ikmop13); [Beskar](../../references.md#beskar) builds one for ML-DSA's norm tests. The padded table, where one pad comes from a neighbour, draws on [Feige, Kilian and Naor](../../references.md#fkn94) and [ABY3](../../references.md#aby3). [Prio](../../references.md#prio) includes a vector sum that reveals a maximum and nothing else. In [Ishai et al., 2015](https://doi.org/10.1007/978-3-662-48000-7_18), a party compares reconstructed shares with those it holds.

Other sources are credited in the [proof file](../../proofs/ogive.md).

## Files

- [Protocol, proofs, rows and options](../../proofs/ogive.md); [programs in integers](../../proofs/ogive-integers.md); [the specified steps](../../proofs/ogive-as-specified.md); [levels and counts](../../proofs/ogive-notions.md); [other committees](../../proofs/ogive-committees.md); [cloning](../../proofs/ogive-cloning.md); [quantum queries](../../proofs/ogive-quantum.md)
- [Specification](../../specs/ogive.md), [crate](../../code/ogive), [Lean](../../lean/Ogive/Main.lean), [costs](../../code/calc/variants/ogive_costs.py)
