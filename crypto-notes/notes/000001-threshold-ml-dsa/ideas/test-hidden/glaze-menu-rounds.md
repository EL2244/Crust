# Glaze on a menu in fewer rounds

Two refinements of Glaze are combined here under one key, for any 17 or more of 25 signers. [Glaze on a menu](glaze-menu.md) cuts the bytes each signer sends, and [Fewer rounds at FROST's corner](../test-split/corner-rounds.md) (called *Fewer rounds* below) cuts the rounds needed after the message. Most changes made in Fewer rounds apply as they are to the menu's parameter sets. Care is needed on four points, and three further techniques are introduced here:

- a one-round check that uploaded noise is short;
- masked openings of products, allowing a newly named signer set to keep a seven-round path without spare values;
- pools of shared coins that all 25 key holders build without ring-LWE.

## Background and setting

From a signer set, Glaze outputs a single standard ML-DSA signature. Every signer draws a separate nonce; the set runs a single joint rejection test; and every signer proves that its input to that test, called its *score*, is correct. The proofs add bytes, and the exchanges add rounds.

Glaze on a menu puts every parameter set under one key. The key holders maintain a *menu* that assigns a parameter set to each possible number of signers present, and the signers present sign with the set listed for their count. Signing this way needs six or more rounds after the message. Fewer rounds brings the round count down on other parameter sets by checking secret values in advance, sending proofs along with scores, and shortening the session.

Here is why the pairing is effective. Signing in few rounds forces a signer to prove many attempts, each attempt being one nonce used with one challenge, before it is known which of them passes. Because the menu's parameter sets need fewer attempts, proving in advance is lighter on them. This accounts for most of what the combination gains.

In this setting any 17 or more of 25 signers can sign, and as many as 16 parties may be corrupt. At worst, a set of 17 has one honest signer. Key generation is dealerless. Because the proof is for $`2^{44}`$ attempts by each party and not for the standard's lifetime, the design is a [short-life form](glaze-sized.md). Signatures verify with an unchanged ML-DSA-65 verifier. ML-DSA-87, also unchanged, can verify when the *narrower key* is used. The level of that key is estimated to equal ML-DSA-65's for one run of key generation, and it loses a bit each time the number of runs doubles. The target there is [ML-DSA-65's level under a category 5 verifier](glaze-narrower-key.md). Glaze on a menu makes the same assumptions. The signature distribution and the mechanism that computes it are both at rung 3 (MLWE at other distributions or sizes) of the [ladder of assumptions](../ground/assumptions.md). Ring-LWE, at rung 4a, is needed by the menu's other set-up but not by the one used here.

## Coins and links

Every attempt requires a *coin*, meaning a secret random value that the signers hold in shares and that is built from a chain of secret bits. A coin is checked by verifying that it was built correctly. Once an attempt passes, the coordinator *calls* it, asking the signers for their responses to it. Before a call, the attempt's coin must already be checked and every signer must already have proved its score.

Coins are held in one of three ways, and the key is the same in each.

- A **standing pool** is built and checked in advance by a signer set that signs frequently.
- A **new set** produces its coins once it has been named, during a session of the engine.
- A **common pool** is prepared beforehand by all 25 key holders. It is usable only for the parameter sets its coins match, and therefore only for the corresponding set sizes; any signer set of such a size may spend from it, subject to one rule.

The rule ensures that no coin is spent twice. Before a set of 17 to 20 signers may spend from a common pool, 21 parties must vote, each voter assigning its coins to a single signing request. Each signer tests these votes before its score leaves. No separate round is needed for the vote. Any two votes of 21 out of 25 overlap in at least 17 parties. Since at most sixteen are corrupt, at least one of them is honest, and an honest voter assigns its coins to a single request. A pool can instead serve sets of 21 or more with no vote, since two such sets share an honest signer too. Each pool takes one of these two forms, fixed when it is made, and in both a signer marks a coin as spent in the act that lets its score leave.

Every pair of parties keeps keys in memory, and the signers check one another's proofs under them. Those keys together make up the pair's *link*. Pools and sessions run over links. When a proof fails verification, the link ends, and so does every standing pool, session or request running over it. A common pool that is already made stays, and serves no set that holds this pair. Glaze on a menu works differently: it records the failure on disk and refuses that partner for good. Although links live in memory, some counters and marks [are still kept on disk](../../proofs/glaze-menu-modules.md#5-limits) and must never roll back: the counts of starts, set-ups, joins and runs of key generation, and two marks that name no partner.

## Combining the two designs

### The batched multiplication check

Fewer rounds uses one batched check for all the coins of a standing pool. A coin is built by squaring and multiplying shared values, and the check gathers these squares and products into one polynomial that it tests at one hashed point. Shared values are placed in groups of up to 16, and the check forms every product of two values inside a group anyway. Glaze on a menu builds its coin from fewer masks and more products. Both factors of each product go into the same group, which keeps the menu's coin from adding anything to the cost of the check.

### Masks in the proof of a score

When proving a score, a prover commits to masks and later opens values under them. Leaving one mask free, Glaze on a menu shortens its commitment from 59 bits to 15. Fewer rounds, by contrast, selects most of its masks so that no value is opened under them. No mask can take both savings, and as each is worth the same 44 bits, we keep the menu's.

### Early proofs and the challenge search

An *early* attempt is one proved along with its scores before any call. A proof operates on rounded values and so admits a score within a range, the *slack*. The probability that an honest score falls outside this range is bounded, and the bound holds only for a challenge that the coordinator could not choose.

Glaze on a menu has a challenge of this kind: a public search steers its commitment $`\mathbf{w}`$, and the outcome of that search settles the challenge. That is why a signer reruns the search before an early proof, to confirm the challenge.

The *host* is a signer whose steps cost no round, because it runs next to the coordinator. It has nothing to gain from an early proof, and of each *block* (a group of attempts that ends in at most one signature) it proves at most one attempt. Inside an attempt it works through its own nonces one by one, and the challenge depends on which nonce it keeps. Before a call the host opens only the commitments it tried, up to the one it kept: the other signers need them to rerun the search.

### Variant parameter sets

A variant is a second parameter set, added next to one of the menu's and matching it in nonce widths and key check.

- A *wide variant* has a slack large enough to cover any challenge. The coordinator then sends the challenge directly, and the search is held back until the call. The proof bears the cost. A score combines a radius, a committed direction and a tossed rotation. The menu's finer proof reads direction and rotation at more bits. Under its prime, that leaves no space for the wider range that one of its rounded values needs over all challenges. Wide variants are left with the coarser proof.
- A *short variant* removes one round from a new session. Fewer rounds has a program on products of masks that opens the masked values of a coin's chain of secret bits, in one round when the chain has up to 16 bits and in two when it has 17. The short variant uses 16 bits.

## Three new steps

The path of a new set gets shorter with the first two steps, and the third builds common pools without ring-LWE.

### Checking uploaded noise in one round

The first step of a session is an upload, in which each signer sends module-LWE samples under its share of [the lasting engine key](glaze-lasting-pool.md#shares-of-a-long-term-key-and-its-square). The noise in these samples is the signer's share of many random values. Before the session forms its first products, the summed noise must be shown to be short. If a cheater's noise is long, an honest signer's message for those products [reveals its own noise](glaze-lasting-pool.md#checking-the-noise-before-the-first-multiplication), and the key with it.

Under masks, the signers open a random projection of the summed noise and confirm that the opened vector is short. Since a cheater could misstate its part of that vector, each signer also proves a few linear combinations of its part under public random weights. Summed over the signers, these must equal the same combinations of the opened vector. When there are only a few combinations, the weights must be drawn after the vector is opened. Otherwise a cheater could pick a short vector to match them. Doing this spreads the check over two rounds.

One round can be saved by deriving the weights from a hash of the upload, which pins down everything the combinations are computed from, and by taking enough combinations that no false short vector can satisfy all of them. For a fixed false vector, the chance of satisfying one combination modulo a prime $`p`$ is $`1/p`$. In the real parameter sets, the smallest sessions have [fewer than 2<sup>5,410</sup> short vectors](../../code/calc/variants/menu_rounds_short_rows.py), and 43 combinations modulo a 132-bit prime can take more values than there are such vectors, as $`43 \cdot 132 = 5{,}676`$. Larger sessions use 53 or 62 combinations. Because the coordinator may have shown two signers different weights, each combination is sent under a further committed mask.

### Masked openings of products

In Fewer rounds, a new set can already sign on a seven-round path, checking its coins in parallel with the proof of the first called attempt. That method has each coin carry six sets of spare values. They are needed because the three rounds of the batched check cannot begin before the last opening that involves a product. In the program of Fewer rounds only some products are opened early, and that last opening comes at the end of a coin's program.

Instead, every product a coin needs is opened immediately, under a mask of its own. In a coin's first round, squares of shared values are opened, and from these its secret bits are obtained. The products are opened in that same round. Given shared values $`a`$ and $`a'`$ and a shared mask $`r`$, the signers open $`aa' - r`$, and adding $`r`$ gives the product. As all later steps are linear, the batched check runs concurrently with them. If a supply of *session nonces* (the fresh strings that start a session) is kept on hand, a new set stays on the seven-round path without any spare values:

| round | session | batched check |
|-|-|-|
| 1, 2 | upload, and its test by hashed combinations | |
| 3 | squares and masked products open | |
| 4, 5 | coins are completed | two rounds |
| 6 | first proof | last round |
| 7 | all signers respond | |

### Common pools without ring-LWE

[Other common pools](glaze-lasting-pool.md#state-prepared-for-sets-named-later) are built from engine keys lasting one session, which introduces ring-LWE. They are dealt as Shamir points that carry MACs under shared keys. [The pool described here](../../proofs/glaze-finished-points.md) is instead made and checked by all 25 parties, under the lasting engine key. Every coin is opened under a random mask, and each party is bound by a commitment to a Shamir point of that mask.

The committed values of the first 17 parties determine a polynomial $`f`$ whose degree is at most 16. For each remaining party, the difference between its committed value and the value of $`f`$ at its place is opened, and this pins down its point. Last, the coin minus $`f(0)`$ is opened, and $`f(0)`$ thereby masks the coin. Whether every point is on $`f`$ is tested by one masked random combination, with weights drawn after all values are open. Here is a small case: 2 of 3 at places 1, 2 and 3, with a coin of 13. The parties commit to 6, 10 and 5, and the first two values give $`f(x) = 4x + 2`$. At place 3, $`f`$ equals 14, which makes the opened difference 9, and party 3 holds the point $`5 + 9`$. After that, $`13 - f(0) = 11`$ is opened. With parties 2 and 3 signing, the Lagrange coefficients 3 and $`-2`$ give them shares of $`f(0)`$ equal to 30 and $`-28`$, and the coin equals $`11 + 30 - 28`$.

At signing time, each signer adds a pad, derived from pairwise keys and new for each attempt, to its share of $`f(0)`$. The pads of a set total zero, and the signers check this under masks before they respond. Absent the pads, the scores of honest signers would reveal a relation. The padded share is a linear function of what the signer committed to. The proof of the signer's score can therefore take the share from the pool's commitment and from a commitment to the pad.

This does away with the shared MAC keys, the dealing and ring-LWE. The MAC test that had to precede a proof goes with them, and as a consequence proofs are sent with scores. On a common pool, however, a new set still fixes [its draws, tosses and commitments](../test-split/corner-rounds.md#lower-bounds-on-rounds) after it is named, whereas a standing pool fixes them before the message. For that reason the new set signs on a seven-round path, or a six-round one if an early attempt passes.

## Separation under one key

Standing pools, new sets and common pools all use the same key. The name that a session hashes includes the session's kind of pool, its parameter set, its check and each party's session nonce. Thanks to this, no coin or mask is shared by two pools, and the argument of Glaze on a menu holds pool by pool. Tests on partners run one at a time across all pools, [under one lock](../../proofs/glaze-menu-rounds.md#1-setting) of the process. All three kinds draw their attempts from the same $`2^{44}`$.

## Cost

The advantage over Fewer rounds stems from the reduced number of attempts. It is greatest where a signer proves the most attempts beforehand, on short paths with a set close to 17, and it declines as the set gets larger. Relative to Glaze on a menu alone, the gain lies in rounds.

The other means of avoiding FHE is local tests, which also come from Fewer rounds. Each signer tests the piece it holds, pools are not stored, records are not kept, and only local tests sign in fewer than three rounds. No store has to be set up for them, and their gain rises quickly with the number of signers present beyond the threshold. The combined design does best with sets close to 17 that sign often enough to make its set-up worthwhile. For a key shared among any 17, no theorem supports local tests on ML-DSA-65.

[Graupel](graupel.md), one of the main designs, sends markedly less in equally few rounds, on rung 4b. [Unaided Moulin](moulin-unaided.md) withstands the same sixteen corrupt parties with a key whose lifetime is the standard's, but sends more. The combined design falls between the two: on rung 3, with few rounds and a key whose proof stops at $`2^{44}`$ attempts.

## Limits

- On the shortest path, [three rounds with early proofs](../test-split/corner-rounds.md#the-joint-test-with-preprocessed-coins-and-early-proofs), a signer proves all early attempts of a try before it knows which passes, and it readies a second try in case the first fails. On ML-DSA-65 this takes much computation and memory for each try.
- Pools are kept in memory. A restart, a new link or any false proof terminates a standing pool along with all its coins. A restart also drops a party from a common pool it helped make, permanently, and such a pool is usable only while 21 of its 25 makers still hold it and take part.
- The sender of a false proof, or of a false claim about committed values in a session's tests, is identified to the parties that test it, and its links with those parties end. Any other deviation ends the pool, session or request but does not reveal who deviated.
- Each run of key generation, each set-up and each join draws on the margin, including failed starts. On ML-DSA-65 the level bears [one run of key generation](../../proofs/glaze-menu.md#2-the-menu) and [113 starts](../../proofs/glaze-lasting-anchor.md#5-prices) of set-ups and joins by each party. The caller keeps both counts and refuses a start at its cap, and it tests and raises the count of runs before a run's coin leaves. Spoiled starts can so leave a key with no new store.
- The key supports a bounded number of link starts for each pair of parties in each direction, and the same number of starts that create or renew the base of their transfers, counted over both directions together and including failed ones. No step keeps these counts: [the caller keeps them](../../proofs/glaze-menu-modules.md#1-setting) at both ends of a pair, and they never roll back. A cheater exhausts these counts by ending links, and a relay that drops frames exhausts those of two honest parties. On reaching a cap, the caller refuses all further starts of that kind toward that partner, and all set-ups with it, for the rest of the key's life. With nine disjoint pairs of this kind, no set of 17 can be formed.
- When the other T − 1 signers of a set of T cheat, a cloned process in standing pools or new sets reveals the key. A process must not be cloned or restored [even while it holds only session nonces](../../proofs/glaze-menu-rounds.md#5-limits-and-credit). In a common pool [a cloned or reset process loses the key](../../proofs/glaze-finished-coins.md#7-rules-limits-and-open-steps) too, since it can spend one coin twice. From the proofs of the cloned process, a coordinator acting alone also learns secret values of that process's scores, the value $`\kappa`$ and a committed direction.
- A lone party can come out of key generation or the set-up holding a veto, as happens [in Glaze on a menu](glaze-menu.md#limits). A lone party can also plant one in the anchor of the engine key's store (public samples of that key), or when a party later joins that store. The coordinator alone can plant one at a set-up or at a party's join, and it can ruin an anchor for large pools.
- An approval can lead to several signatures on its message, for two blocks may both sign.
- [The theorem](../../proofs/glaze-menu-rounds.md#4-twins-and-the-joint-theorem) covers standing pools, new sets with a supply of session nonces and the variants. Common pools have [lemmas](../../proofs/glaze-finished-points.md), and the one-round check and the masked openings are given here as ideas.
- The treatment of the steps is limited to static corruption and classical queries. The design does not achieve [a few kilobytes and milliseconds under one key](../across/open.md#cheap-signing-with-a-dishonest-majority).

## Credit

The menu, the host and its grid for commitments are those of [Glaze on a menu](glaze-menu.md). The batched multiplication check, early proofs and the program on products of masks are reused from [Fewer rounds at FROST's corner](../test-split/corner-rounds.md). Common pools are borrowed from [the lasting key](glaze-lasting-pool.md#state-prepared-for-sets-named-later) and the set-up without ring-LWE from [its ladder](glaze-lasting-ladder.md). Masked combinations of a projection appear in [Lyubashevsky, Nguyen and Plançon](../../references.md#lnp22), and tables on products of masks in [FLUTE](https://eprint.iacr.org/2023/499). Like [Committed MPC](../../references.md#fpy18), common pools put commitments in place of MACs, and they run the degree test of [Lindell and Nof](../../references.md#lindell-nof17).
