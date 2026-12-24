# Glaze with identifiable abort

The scheme described here extends [Glaze with commitments by one sample](glaze-lasting-samples.md) so that, with an honest coordinator and at most $`N - T`$ cheaters, a party that makes a session fail is identified except in rare cases, whether it sends a false message or stops responding midway. Its ingredients are [the lasting key](glaze-lasting-pool.md), [one-sample commitments toward all verifiers](glaze-lasting-samples.md) and [forced draws](../test-split/rime-forced.md).

In the base form any 17 of 25 parties can sign at low expense, but one cheater is enough to make every session fail, and its identity stays unknown. Naming the cheater needs three things: a dealer, a public bulletin board with a clock, and proofs from each party about the messages it sent. Those proofs are heavy, but a party produces them only after a session has failed, and a Glaze session seldom fails.

## Why the base form cannot identify cheaters

Glaze is driven by a [lasting engine key](glaze-lasting-pool.md#shares-of-a-long-term-key-and-its-square): one secret, shared among the parties, from which every session derives its coins. Each signing attempt has one coin, a secret random value that the joint test requires. Three steps produce the coins.

1. Every party uploads an LWE sample, with its share of the engine key as the secret. Taken modulo a prime, the noise in that sample forms the party's share of many random values. Before any product is sent, [the early test](glaze-lasting-pool.md#checking-the-noise-before-the-first-multiplication) checks that this noise is short.
2. Each party sends its share of the products, which are the squares of those random values. The party computes this share from the sum of all samples and from its shares of the engine key and of the key's square (the products of the key's entries).
3. More openings convert the products into one coin per attempt.

During step 2 a cheater can send a false share of a product. That false share cannot be proved, since no message binds it to anything the cheater has committed to.

## Signing and the failure rate

Signers work through the attempts in blocks. With every attempt, a signer sends one value, its score (its contribution to the joint test) plus its share of that attempt's coin, so that the share hides the score. The coordinator picks an attempt where the sum of these values passes the test. On that attempt the signers prove their scores to one another, check its coin and respond.

Selection does not rule out failure, because the result may fall outside the bounds that the ML-DSA verifier checks. A session signs one message. It runs several blocks and allows up to two selections to cover this case. One such failure then need not end a session, and with enough blocks a session rarely runs out of passing attempts, so failed sessions are uncommon. Compare forced draws on local tests, where most sessions fail even if no party cheats.

The signature is meant for an unchanged ML-DSA-87 verifier under [the narrower key](glaze-narrower-key.md). The level of that key is estimated to exceed ML-DSA-65's and does not reach category 5, so the goal differs from that of an ML-DSA-65 signature. The signature's distribution is argued from module-LWE at distributions other than the standard's, which [the classification of assumptions](../ground/assumptions.md) places on rung 3.

## Approach

Every false message becomes provable through three additions.

- A dealer publicly commits to the shares of all parties.
- Forced draws: in each session a party first commits to the random draws it will use, and a joint coin toss then determines them, leaving the party no way to choose them later. In this extension the tosses force the nonces and the masks on products.
- Proofs after failure: when a session has failed, every party proves that what it sent follows from its committed shares and its forced draws.

## Evidence, deadlines and the bulletin board

A cheater is named either by a publicly verifiable string proving its misbehaviour or by its failure to post in time a message that it owes on the board, which is a public log with a clock.

We assume that any post on the board that asks for a later reply covers the storage that this reply occupies. Silence can be held against a party only if that party has undertaken to be present. A coordinator opens a term for this purpose, and the term ends at a fixed height on the board's clock. On joining the term, a party promises to stay active in its sessions up to that height. It approves a message by a notice signed under its identity key, and the notice holds for all sessions and signer sets of the term.

Within a session, requests and replies form one signed chain, in which a party that stops answering misses a deadline. A signed reply that fails a public check (for instance, a false opening of a commitment) is direct evidence.

Other false messages can be checked only against public values. Both these values and the shares are pinned down by the dealer's public record:

- Pairwise masks. Samples, products, openings and responses are all sent under pairwise shared masks, which cancel in the sum of all messages. The masks of a pair are derived from a mask key, and the record stores a hash of every such key.
- MAC keys. Toward each partner, a party holds secret check values and MAC keys for testing that partner's commitments and messages. The tests are private to that party, which means a passing test is convincing to that party and to nobody else. The record stores a salted hash of these values and keys.
- Commitments to each party's shares of $`\mathbf{s}_1`$, of the engine key and of its square. These are statistically hiding lattice commitments, and proofs against them are publicly verifiable.

## Handling each kind of failure

Silence and false openings aside, four other kinds of failure can occur.

### A MAC test fails

The failure is seen by the holder of the MAC keys and by nobody else, and its word is no proof. To get around this, a party tests nothing but bytes that the sender has signed on the request that the party holds. If a test fails, the party first writes a durable record against the sender, with the evidence, and from then on refuses to sign in a set that holds it. It then opens the check values and MAC keys it holds toward that sender, and any observer can verify them against the record and repeat the test. In the variant with commitments by one sample, such a failure left the party with nothing but a record against the sender, kept on its disk; here the failure becomes public evidence. With a wider margin, an honest sender fails through a rounding error only with negligible probability.

### A pair disagrees on a mask

A cheater can insert an error beneath a mask. To expose it, the two ends of every pair publish, after a failure, random weighted sums of their masks, and these sums are covered in turn by other masks. If each end has signed its sum on the same request and the two sums disagree, one of them cheated and the pair's mask key is opened. From the opened key, any observer can compute the true sum, and the end whose sum does not match it is named.

Opening a mask key lifts the pair's masks off every recorded message, and the effect is permanent. A named party is barred from signing again under this signing key, and any party whose fault or build caused an opening is regarded as corrupt throughout the life of the key. Unforgeability holds only while the combined number of such parties and cheaters does not exceed $`T - 1`$. When $`T - 1`$ parties cheat, one opening of this kind can disclose the signing key.

### A product share is false

During a session a party sends its share of a product in rounded form, hidden by a pairwise mask and a wide Gaussian mask. After a failure it sends the same value again without rounding, under both masks as before, and proves that the value follows from the shares it committed to.

The difficulty lies in the Gaussian mask. If it were a free draw, a proof could only bound it to a range, and a range wide enough never to implicate an honest party lets a few cheaters cause failure in nearly every session. To prevent this, the mask is drawn in two layers. The wide layer is set by a coin toss. A short free layer rounds it to integers at random, and the proof puts a bound on the length of that layer. The distribution of an honest mask is unchanged, and with it the argument for secrecy. The pairwise masks between cheaters still let them choose how their shares round, and that freedom adds one bit to a product.

### A score, nonce or response is false

This case follows [Glaze with proofs on demand](glaze-named.md). After a failure the parties open the coins of the attempts that were not selected. This is safe, as the score of an attempt that is never released says nothing about the key. No selected attempt has its coin opened, since the coin would reveal the score of a released response, which depends on the key.

Each signer goes on to prove its scores on the attempts that could have passed. True scores are almost always small, so these are the attempts whose opened coin lies near the level of the joint test or above it. Where a selected attempt failed, the signer adds proofs of its nonce and its response, and that response is then said to be disputed.

A signer [tests only a short part of its share](glaze.md#residual-shares), and this part varies with the signer set. Proofs on demand bind it with a public image, one to a set, which obliges that form to list its sets. Here a signer commits to this part before the coin toss, and a false value shifts the response only a little, which lets any set sign.

## The review protocol

The proofs for the last two cases go out as one proof, which also covers the uploaded samples and the openings, in a review that lasts three rounds.

1. Open. The parties all send their masked products without rounding and open the coins of the attempts not selected. Thereafter a party refuses any selection in this session.
2. Bind. The coordinator draws up a list of the scores to be proved and of the disputed responses, and each party commits to the witness of its proof.
3. Show. Not until this round do the parties learn the weights of the mask sums. Each sends its sums and its proof.

The proof connects the masked messages with the witness by way of these weighted sums. The weights come last, because a cheater who learned them early could tailor its false messages to them.

Agreement on which responses are disputed must also come before any sum is sent. Imagine instead that each party decided this from its own replies. Cheaters could then lie to one honest party, which would withhold its response, and a second honest party would respond. The mask of that response would appear in the second party's sums and not in the first's, the two parties' sums would differ, and two honest parties would open their mask key. The list travels with the request to rule this out. A party refuses it unless it has sent all the responses listed, and holds back its sums and its proof until it has the signatures of all members on that same request.

## Security

Against at most $`T - 1`$ statically corrupt parties, the unforgeability argument extracts a cheater's values from the samples that commit to them, which is also how the form with commitments by one sample is argued. It does not depend anywhere on a commitment in the dealer's record being binding. Progress, meaning that sessions end in a signature or a name, is argued by extracting the values from the commitments in the dealer's record instead.

If the coordinator is honest, a session ends in a signature, a name, or a failure in which nobody is named, and with at most $`N - T`$ cheaters the last outcome is rare. A session can also close before any challenge is drawn, on a party that does not join or approve. This names nobody either, and the coordinator leaves that party out of later sets.

However the coordinator behaves, an honest party is named only with small probability. This holds if the party holds all its terms in one process at a time, retains its memory and disk, reaches the board in time, and reads posts and computes its answers at the speed the deadlines assume.

These arguments are sketches. The two steps that most need care are the probability that an honest party's true values violate a bound that the review must prove, and progress when a coordinator cuts a term short.

## Limitations

Relative to Glaze with commitments by one sample, this form adds one property. Each false message that makes a session fail is named, and a party that has joined and approved is named if it falls silent. The drawbacks lie in trust and in time.

- A dealer sees the signing key and the engine key. It must erase them and all shares once the deal is done, since anyone who later takes over its machine otherwise obtains both keys. Whether a setup without a dealer can provide committed shares of the key's square is an open question.
- The board is an outside party or a log with an honest majority. One cheater that answers only there is not named, and it makes each round wait out its deadlines. The board's deadlines set how often a party can sign; the signers' computation does not. Each deadline must allow for reviews, which stretches terms to hours.
- A restart in the middle of a term is indistinguishable from silence, and the name is not withdrawn. A copied process is as dangerous here as [on the lasting key](glaze-lasting-pool.md#limits), where $`T - 1`$ corrupt parties can help a clone divulge the secret behind the coins. For this reason a party runs as one process at a time, is never copied or forked, and holds a session in memory until the session is closed. Sets formed later leave out a party that fails to join or approve, just as they leave out a named one. With nine such parties out of 25, no set remains available to the coordinator, even if those nine are honest.
- No session that outputs a signature is ever reviewed. In such a session, cheaters who cause all blocks except the last to fail are not named.
- A dishonest coordinator can demand a review, which is expensive, in each session.
- It is dangerous to lose the record of a failed MAC test. The evidence opened the party's MAC keys toward the sender, who then passes all the tests of that party. If there are $`T - 1`$ cheaters, one loss of this kind can disclose the signing key.
- Implementations must compute identical mask sums. Where they differ, a mask key is opened and an honest party is named. The arguments take draws as exact. Builds that draw differently, or a stop by the key check, leave an honest party absent.
- With more than $`N - T`$ cheaters, a session can be made to fail without a cheater being named. Unforgeability and the guarantee that honest parties are not named continue to hold with at most $`T - 1`$ cheaters.
- The argument says nothing about sets of more than $`T`$ signers, adaptive corruption, quantum queries, strong unforgeability, repeated pools or [the six levers](glaze-lasting-samples.md#six-optimisations-of-the-preprocessing-session).

## Related work

[Goldreich, Micali and Wigderson](../../references.md#gmw87) compile a protocol by proving each message from committed inputs and forced randomness, and [Ishai, Ostrovsky and Zikas](../../references.md#ioz14) include this as a step, applied to strings that a dealer has committed. Proofs that fall due only after a failure are found in [Canetti et al.](../../references.md#cggmp20) and [Gür, Katz and Silde](../../references.md#gks24). In [Baum, Melissaris, Rachuri and Scholl](../../references.md#bmrs24), a verifier may open its keys after a test on pairwise MACs has failed. [Spini and Fehr](../../references.md#sf16) and [Cunningham et al.](../../references.md#cfy17) use commitments to shares to identify a false product. After a failure, [Unmasking TRaccoon](../../references.md#unmasking-traccoon) compares pairwise masks.
