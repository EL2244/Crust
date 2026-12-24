# Hardening the lasting engine key

Glaze computes one ML-DSA signature on behalf of a group through one joint rejection test. A secret *engine* carries out that test on inputs that the signers all prove well formed. [A lasting engine key](glaze-lasting-pool.md) means sharing the engine's key once and holding on to it. In this way any 17 of 25 signers generate their random coins when the message arrives, and nothing is prepared for that signer set. What follows works through the limits of that design one by one. Most of the changes are built around one public *anchor*, a short list, generated once, of public samples of the engine key. Each session checks independently against the anchor that the parties' shares of the engine key add up to the key. Thanks to this, no step calls for all parties to be present together. Proofs exist for [the anchor](../../proofs/glaze-lasting-anchor.md), [links in memory](../../proofs/glaze-lasting-links.md) and [the log](../../proofs/glaze-lasting-copies.md#4-the-logged-form), covering static corruption and classical queries. For the lasting engine key itself, the guess on the corrupt set is proved [on trees](../../proofs/glaze-lasting-adaptive.md#2-the-guess) and [on samples](../../proofs/glaze-lasting-samples-adaptive.md#2-the-guess), and the jointly chosen session identifier in [the proof against quantum queries](../../proofs/glaze-lasting-quantum.md#2-model-and-theorem). Heirs, the key from $`T`$ places, digits on disk, seals, late binding, cheater identification by pair tests and the whole form are ideas. The design here extends [the lasting engine key](glaze-lasting-pool.md) and [commitments by one sample](glaze-lasting-samples.md).

## Setting

A party's share of the engine key lives in a *store*, and the party commits to that share toward each partner. Commitment can be done in two ways, known as the two *bases*:

- on *samples*, a commitment is an MLWE sample of the share, $`\mathsf{A}s`$ plus short noise with $`\mathsf{A}`$ a public matrix and $`s`$ the share, by the method of [commitments by one sample](glaze-lasting-samples.md);
- on *trees*, columns on punctured seeds make up a commitment, as in [the lasting engine key](glaze-lasting-pool.md).

Most of the changes below suit either base, and the text points out where they differ. The commitments feed two tests.

- The *pair test*. In the role of verifier, the partner holds secret *digits* from oblivious transfer and tests the commitments under them. A failed test amounts to one guess by the cheater at a digit, so the verifier writes a *mark* to disk, a record that this partner failed, and refuses the partner for good.
- The *early test*. Each session opens with it. It projects a vector formed from the parties' fresh samples and their committed shares, and the projection shows that the other parties' noise is short.

The lasting engine key is limited in four ways:

- no set-up is possible unless all 25 parties take part;
- marks must never roll back, as a verifier that forgets a mark lets the cheater guess once more;
- the key can be recovered from one cloned process, or from repeated random bytes;
- the basic proofs assume static corruption and classical hash queries.

Signatures verify under stock (unmodified FIPS 204) [ML-DSA-87](glaze-87.md), on [a *narrower key*](glaze-narrower-key.md), whose secrets have narrower widths, chosen so that [estimates](../../proofs/glaze-narrower-key.md#4-how-narrow) put the key above ML-DSA-65's level, which is the level the design aims at, and well below ML-DSA-87's. This is not the same goal as a stock ML-DSA-65 signature. In the [classification of assumptions](../ground/assumptions.md), the sessions are on rung 3, MLWE at distributions or sizes that we chose. Against classical queries, the lasting key's set-up is on rung 4a, another studied problem, or on rung 3 by way of [a set-up on modules](glaze-lasting-ladder.md), which serves no kept transfers. Pair links add the module-LWE of base transfers, on rung 3. Cheater identification brings in ML-DSA-87 signatures, which belong to rung 1.

## A public anchor for the engine key

The early test scales each committed share by its Lagrange coefficient for the signing set and adds the results to obtain a sum $`\sigma`$. For the test to be sound, $`\sigma`$ must equal the engine key $`\mathsf{sk}`$ exactly.

Cheaters might commit in such a way that $`\sigma = \mathsf{sk} + \xi`$ for some offset $`\xi`$. The sum of the parties' samples in a session is $`\mathsf{ct}`$, on a fresh public vector $`\mathsf{a}`$. The test is applied to $`\mathsf{ct} - \langle\mathsf{a}, \sigma\rangle`$, but the true noise is $`\mathsf{ct} - \langle\mathsf{a}, \mathsf{sk}\rangle`$. Cheaters are free to send samples that make the first short and the second long, after which the next honest message betrays the key. The lasting engine key defeats this by binding every commitment to the key during its set-up, and this binding is the reason the set-up needs all parties simultaneously.

The anchor consists of 69 public samples of the key, $`\mathsf{t}' = \mathsf{A}'\mathsf{sk} + \text{noise}`$. As before, the parties of a set-up bind their commitments to the key, and from these they go on to derive the anchor. Each session extends the vector that its early test projects with $`\mathsf{t}' - \mathsf{A}'\sigma`$ (Figure 1). The added part is the anchor's noise minus $`\mathsf{A}'\xi`$. The matrix $`\mathsf{A}'`$ is tall, with 69 rows for the key's 32 polynomials. This shape lets a counting argument that uses no computational assumption prove that no $`\xi \ne 0`$ has a short image $`\mathsf{A}'\xi`$. Passing the test implies $`\sigma = \mathsf{sk}`$. The count is for rank 32. At rank 35, which [the guess on the corrupt set](#adaptive-corruption) takes, every matrix of 69 rows [has a short image](../../proofs/glaze-lasting-setup-modules.md#4-lemmas-and-theorem), so an anchor of this size does not bind the key.

The anchor's noise must be kept secret, for it gives exact equations on the key. Sized for the much wider noise of a session's fresh samples, the test's masks also hide the anchor's noise, through $`2^{64}`$ sessions ([Lemma N4 and Theorem N5](../../proofs/glaze-lasting-anchor.md#4-lemmas-and-theorem)).

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/glaze-anchor-dark.svg">
  <img src="../../figures/glaze-anchor.svg" width="640" alt="Two rows of bars show the vector that the early test projects. Its left part is the samples less the committed shares times fresh vectors, and its right part is the anchor less the committed shares times its fixed matrix. Top: the committed shares sum to the key, and all bars are short. Bottom: they miss the key by an offset. The cheaters keep the left part short, but the right part is long, so the test fails.">
</picture>

**Figure 1.** The early test, extended by an anchor. With control over their samples, cheaters can keep the left part short for any committed shares. The right part is fixed, and only the true key makes it short.

The anchor makes each session slightly heavier and adds no round. Thanks to it, any 17 parties can create a new store. Unlike the signing key, the engine key has no public name, so a new store is a refresh of it.

### Joins

Parties absent from the set-up *join* later. Seventeen distinct holders each send their Lagrange-weighted share under a one-time pad. A set in which a cheater appears twice can give away a holder's share and leave the joiner with a false anchor. The joiner opens the sum, which is its share, and no other value. Next, the joiner and its partners commit to one another so that pair tests can run between them. The set-up can lay down oblivious transfers for a joiner still to come (*kept transfers*). A join can call on them when all 17 parties from the set-up take part and marks are kept on disk. These transfers are for one use. Each member hands its part of them to a joiner only once, and on them a pair makes just one pair link in each direction. A record of each use goes to disk before the use. Reusing transfers for more links discloses the verifier's digits, and a second start on them can disclose a share.

### Moving the signing key

The signing key admits the same treatment. A *place* is a line in the key's list of members.

- *Heirs.* A party writes its part of the signing key, encrypted, to a public file. The encryption key is short and Shamir-shared among the other parties. A new machine that $`T`$ other parties approve is an *heir*. Helped by them, it decrypts the file and steps into the place. The old machine's digits and marks do not pass to it.
- *A key from $`T`$ places.* A group of any $`T`$ places generates [a key on small groups](glaze-group-keys.md), and the other places fetch their parts from public files later on. This approach needs parameter sets of its own, with no key check, and it eats into the security bound.

## Pair links instead of persistent marks

The anchor removes the need to record a failed pair test permanently. On the lasting engine key, a mark on disk puts an end to the guessing. Here the digits are dropped when the test fails.

Two parties can set up a fresh *pair link* by themselves, as each session compares $`\sigma`$ with the anchor. A link consists of new oblivious transfers, new digits and a new commitment to the same share. The verifier's digits live only in memory. A failed test terminates the link without writing anything. A cheater gains another guess with each new link, and tests made slightly wider tolerate many links between the same two parties.

The burden shifts to restarts. A party coming back from a restart has lost its digits and must ask its partners for new links. If all parties restart at the same time, each one has to send more than a whole set-up.

One can also do the reverse and put the digits on disk and the marks in memory. Under this arrangement a restart needs no new link. It does forget the marks, however, and each lifetime of a process, from load to exit, hands a cheater another guess. Digits on disk cannot stay in use without limit, because guesses aimed at the same stored digits pile up from one lifetime to the next, and wider tests bear only [a fixed number of lost marks](../../lean/Glaze/Links/Statement/Lost.lean) for each pair, a number that no party counts. Limiting the rate of tests is of no help, whether the limit comes from a credit (as for [earned responses](../test-split/rime-earned.md)) or from work spent on each test. Imposing a wait after each start is of use only if a trusted clock splits time into terms and new links are set up in each term.

## Clones and repeated randomness

When a process is cloned, or random bytes repeat, the same mask or nonce can be used twice, and that reveals the key. The *logged form* keeps the marks once more on a disk that never rolls back, and stores beside them a *log* of two parts.

- A counter. Whenever a run starts, for instance a set-up or a pool (the coins of a session), the counter in the log goes up by one. All draws are derived from a secret key, this counter and the requests so far, so two starts on identical random bytes do not draw alike.
- An entry for each open run, holding a hash of the requests it has had so far. Before reading a secret for a request, a process moves this entry forward from the value it remembers, with one atomic compare-and-swap. Between two clones, the first to try finds the old value, so the second cannot go on. A clone made once the write is done has the same request and draws, and the most it can do is repeat the reply.

After key generation, the logged form holds up against arbitrary random bytes and arbitrary clones of memory at all parties together. [The proof](../../proofs/glaze-lasting-copies.md) takes the bound of the design without a log and adds two small terms on hash queries. Any party whose log goes back is counted as corrupt. [Lean](../../lean/Glaze/Lasting/Copies/Coins/Statement.lean) checks the order of steps and the reduction on ideal coins. It identifies each hash with its input, covers only messages that no honest party approved, and leaves out that bound and the two terms. For stores, the proof covers those with digits on disk and marks in the log. It does [not cover](../../proofs/glaze-lasting-copies.md#6-limits) the anchor or links in memory. In memory, a clone preserves a link that a failed test has ended at its original. The logged form adds nothing but durable writes, and bytes and rounds are the same as before.

If the disk may roll back, it falls to other signers to distinguish a replay from a fresh run. In [the hardened joined form](glaze-joined-hardened.md#approval-checks-against-cloning) this is done with *approval checks*, where other signers give their approval to each step. That form prepares its pool ahead of time, which lets each step wait for all approvals. In this setting the coins are generated when the message arrives, and a wait would double the number of rounds.

The *sealed form* is only an idea, but it does away with the wait. Replies go out immediately, each under a pad, and only the approval checks of all signers on one view, the session's transcript so far, open that pad. The set-up still waits for the checks at each step. Each signer also commits to the secret underlying its draws, either before any request or in one more round. In each pool, one signer must never be cloned or repeat a draw, and one must have a log that never goes back. If $`T - 1`$ of the $`T`$ signers cheat, the one honest signer has to fill both roles, and the seals tolerate no cloned party. With each cheater fewer, they tolerate one more. All this is for a dealt key. On samples, where more than $`T`$ sign, each proof must also be sent to all other signers, except when at most $`T - 1`$ signers cheat or have a log that goes back.

## Adaptive corruption

Parties may now be corrupted at any moment, and corrupting one lays open everything in its past. One option for a reduction is to guess the corrupt set at the start. At 17 of 25 the 16 corrupt parties can be picked from 25 in about $`2^{21}`$ ways, and a guess forfeits close to 21 bits. The terms of the security bound absorb this cost in three ways:

- The largest terms do without a guess. Each bounds an event that one honest verifier decides unassisted, a guess of that verifier's digits being one example.
- Raising the rank by three, i.e. adding three polynomials to each secret, gets back, [by estimate](../../code/calc/variants/lasting_falls_prices.py), the bits of the MLWE instances behind [the engine key](../../proofs/glaze-lasting-adaptive.md#1-the-game-and-the-results) and behind [each party's secret](../../proofs/glaze-lasting-samples-adaptive.md#1-the-game-and-the-results). Rank has no effect on the size of a sample, one ring element. The added work is all in set-up, and a session sends no more bytes.
- The signing key absorbs all of the loss. With widths $`(0.7, 0.45)`$, the narrower key [misses by three bits](../../proofs/glaze-lasting-adaptive.md#1-the-game-and-the-results). A key of widths $`(0.7, 0.5)`$ can afford the guess under the ML-DSA-87 verifier, but with [under two bits to spare](../../code/calc/variants/lasting_falls_prices.py) by estimate and [with more bytes](../../code/calc/variants/lasting_falls_middle.py).

*Late binding* sidesteps the guess: its simulator leaves a party's committed values open until that party is corrupted. For trees it is an idea. Paired with seals on replies, the plain hash-based proof and a key dealt as replicated pieces for listed sets, [late binding](glaze-joined-hardened.md#adaptive-corruption-without-a-guess) might relieve the signing key of the guess, while the engine key would still need the rank increase.

For samples, [a counting argument](../../proofs/glaze-lasting-samples-adaptive.md#5-the-guess-is-forced) rules late binding out. A corrupted party's secret becomes known to the adversary, and that one short secret determines every value the party recorded. Within a few dozen proofs the committed directions contain more bits than that secret does, so the simulator can no longer choose them late.

## Quantum random oracle queries

The proof for the lasting engine key goes through for quantum queries, on [a dealt key](../../proofs/glaze-lasting-quantum.md#2-model-and-theorem) or [a generated one](../../proofs/glaze-lasting-quantum-keys.md#3-the-theorem), with [longer digests and a handful of added checks and transfers](../../proofs/glaze-lasting-quantum.md#1-the-wide-level). The model has no cloned or reset party, and its level is priced with [the solvers' quantum database counted as free](../../security/margins.md#quantum-databases). One step concerning the parties is new. A session's samples use fresh vectors $`\mathsf{a}`$ obtained as hashes under the session identifier, and it is into these vectors that the reduction plants its MLWE challenge. A classical reduction plants it at the moment the query comes in. Quantum queries are not observable, so the reduction must put the challenge under an identifier that no one could have queried yet. When cheaters choose the identifier only after querying, such a moment never comes.

To close this gap, the session identifier is drawn jointly at random. Each party commits in advance to its part of the identifier, much like FROST's nonce commitments, and the round count does not grow.

## Identifiable abort

Normally a cheater is identified by opening the seeds of a failed batch and replaying it. This does not work here: a failed session cannot open its seeds, the noise beside a sample being an equation on the lasting key. Two mechanisms take the replay's place.

- A *complaint*. Once a verifier has marked a prover, later tests no longer read this pair's digits. That leaves the verifier to open them against a record the prover signed at set-up, in a test that anyone can repeat.
- A *dispute* arises when every pair test passes but the early test still fails on the sum of all claims. Each pair then opens one masked sum of its pads. With an honest coordinator, the opening either blames a sender for the failure or uncovers a party that stays silent, which only the coordinator can see.

Each mechanism has rules to guard the key, because both open secrets. A verifier writes its mark durably before it ever complains. If a disk rolls back after a complaint, all digits of the pair are lost. Losing the mark and nothing else costs one more guess. Knowledge of the digits of a live pair lets a prover pass any false claim. That is how a long shift of its sample passes the early test and [gives exact equations on the engine key](../../proofs/glaze-lasting-pool.md#4-lemmas-and-theorem). During a dispute, a party opens its sum under the pair's one-time mask and the weights it holds from the toss, and under nothing else. A sum opened in the clear, or under weights the coordinator picked, strips the pads from two honest samples. If the two ends of a pair disagree on the sum, one of them opens the pair's [pad key](../../proofs/glaze-lasting-names.md#2-pad-keys). This key is separate from the one for tags, covers and masks of responses. That end opens it only on seeing a differing value that the partner signed for the same session, transcript and list of verifiers. Otherwise the coordinator opens the pads of honest pairs. An honest party avoids blame only if the verifier tested the prover's record before storing, and only if the judge takes messages and weights from the transcript of the accused. The coordinator takes them from its copies, and an outsider takes them from a chain of hashes the accused signed. [A small model](../../code/calc/variants/lasting_names_toy.py) acts out each of these attacks, once with its rule in place and once without it.

There is one more way for a cheater to end a pair's open sessions without being identified: refuse a partner, citing a fabricated mark from an older session. An honest coordinator then separates the two, and each refusal leaves the cheater with one partner fewer. When the judge is an honest coordinator, identification through the pair tests adds signed records to the set-up and no cost to honest sessions; outsiders need signed transcripts as well.

A single deviation escapes attribution. In the forms with the least communication, a session concludes with a *late check* on products that the signers compute from shares, shares of the key's square among them. With no commitment in these forms to any share of the square, no test looks at a single signer's product. Where $`N \le 2T - 2`$, as at 17 of 25, look at a judge that knows none of the pairs' secrets, either the coordinator or an outsider. Such a judge [cannot tell which signer sent a false product](../../proofs/glaze-lasting-names.md#3-a-false-product-has-no-name), which lets one cheater stall every signer set that includes it while escaping identification.

With [a dealer's public commitments](glaze-lasting-forced.md) to these shares, this deviation becomes attributable on samples when a session fails, assuming an honest coordinator, a public board and at most $`N - T`$ cheaters. In its main form, the lasting engine key does include commitments to these shares. That form might go through products party by party when cheaters are few, although even then the review may fail to identify anyone.

## Costs and combinations

The changes differ in their overheads. The anchor puts a small load on a session, and all the log adds is durable writes. Pair links shift the burden onto restarts. Digits on disk shift it onto process lifetimes. The sealed form makes set-up longer. The guess adds to set-up, because of the ranks, and to the byte count, because of the larger width of the signing key.

In the *whole form*, on samples, the stores, the links and their counts go into the one log as well. Restarts then leave links standing, and a partner that has been marked comes back on a new link (a *repair*). This form exists only as an idea, and it aims at having all of these at the same time:

- store set-up by any $`T`$ parties;
- joins as well as new links;
- arbitrary random bytes and cloned memory;
- adaptive corruption of $`T - 1`$ parties.

If queries are quantum, the key is dealt, the plain route has no repair, and a joiner links one time only, on kept transfers, and needs all 17 to take part in its join. Further rules might bring back repairs and later joins. Among them, each extension of oblivious transfers would use a new salt, and the receiver of base transfers would encrypt its choices under a key held by no one, letting a reduction read them without a log of hash calls.

Where queries are classical, heirs and the key from $`T`$ places might be combined with the log and the guess. Each machine would then maintain a log for itself, and the operator of a place would share out the caps on starts and links among that place's machines.

These combinations are open:

- heirs and the key from $`T`$ places, combined with quantum queries, identification or seals;
- the sealed form and late binding, with the anchor, links or quantum queries; seals without a log, when clones and adaptive corruption occur together;
- identification, together with later links, the log, adaptive corruption, seals or quantum queries. In the early test the anchor covers each party's projection with a pad, so with the anchor in place a joiner can fail the early test without being identified.

This design's lead is an operational one: any $`T`$ parties can set up, parties join and restart by themselves, and clones are blocked without spending any bytes or rounds. On security goals, [Graupel](graupel.md) and [unaided Moulin](moulin-unaided.md) do better. Both sign for ML-DSA-65 as specified, under a key in the standard's form, withstand adaptive corruption with no guess on the core, and withstand quantum queries with key generation; Graupel manages this on rung 4b, a problem for which no reduction is known. This design reaches adaptive corruption only by way of a guess, on ML-DSA-87's verifier, and with a key whose widths are particular to it.

## Limits

- *The single honest signer.* If its memory and its log are restored together, the key is lost, and no rule prevents this. A snapshot of a machine includes its disk, so trusted hardware or an outside service must hold a digest of the log and advance it by compare-and-swap, and each round waits for this. A lost log ends the store at this machine. In the forms with no anchor and no later link the party can return with a new root key from fresh bytes, a new log and a new set-up among all $`N`$, under [the conditions of the proof](../../proofs/glaze-lasting-copies.md#6-limits). Otherwise an heir might take its place, if parts of the caps remain.
- *No revocation.* An old machine that is read later still counts for its place, so $`T - 1`$ bounds the places read over the whole lifetime of the key. [A renewal](glaze-renewal.md) on new seeds ends this count, within a budget for the key's lifetime. No proof joins heirs, links or the log to it.
- *Approvals and counts are premises.* With $`T - 1`$ cheaters, one wrong approval of an heir gives away both keys. Without a log, nothing counts links or restarts: an attacker who can crash a process raises these counts, a cheater returns on a new link, and a cloned process or repeated bytes still reveal the key. Nothing stops clones in that case. The caps on links and starts only refuse further links once reached, so stalls with quick retries can exhaust them and end a key in use.
- *Unattributed stalls.* Using a false product, share or anchor, a cheater can stall. Cheaters can also fail the bound on length in the early test without anyone identifying them. If each signer's projection is itself tested for length, [a count for normal values](../../code/calc/variants/lasting_names_prices.py) at 17 signers holds this chance to less than 1% for eight cheaters, in sessions up to 3,840 slots long. In sessions of 16,384 slots the count gives the same for three cheaters, and four succeed two times in five. When the signing key is generated by $`T`$ places, one cheater in their number can lock out all the absent places. The key then hinges on those $`T`$, and the loss of one store is the end of it.
- *Thin margin.* The widths $`(0.7, 0.5)`$ are an assumption of their own, and each doubling of the runs of key generation costs a bit, so four runs use up [the two bits or less](../../code/calc/variants/lasting_falls_prices.py) that this key has to spare. Each doubling of stores or of links costs a bit. The anchor and links serve only the forms with the late check. On ML-DSA-65's verifier the guess does not keep the level. The guess makes no claim for a message once the parties that approved it and the corrupted ones together number $`T`$.
- Bytes, rounds and work remain far from [the open target](../across/open.md#cheap-signing-with-a-dishonest-majority) of many unaided signers at kilobytes and milliseconds.

## Related work

The anchor applies the ECDSA check of [Doerner, Kondi, Lee and shelat (2019)](../../references.md#dkls19), testing the inputs of pairwise products against a public key. A join is the recovery found in [Herzberg et al.](../../references.md#proactive-resharing), and credit for encrypting a long file under a short shared key, as heirs do, goes to [Krawczyk (1993)](../../references.md#krawczyk93). The counting argument that rules out late binding on samples is [Nielsen's (2002)](../../references.md#nielsen02).

The log combines ideas from three works. Keys in volatile memory below a root on disk are taken from [McGrew et al. (2016)](../../references.md#mcgrew16), a digest of requests with replay after a crash from [Memoir (2011)](https://doi.org/10.1109/SP.2011.38), and counters kept at peers from [ROTE](../../references.md#rote).

Pads that a simulator writes when a party is corrupted were introduced by [Katsumata, Reichle and Takemure (2024)](../../references.md#krt24). [Baum et al. (2024)](../../references.md#bmrs24) describe a receiver that opens its keys after a failed check, as in a complaint. [Cohen et al. (2024)](../../references.md#cdks23) send hashes of seeds first, so that the holder of the digits can open them to all. [ChillDKG](../../references.md#chilldkg) recovers a share from one seed and public data, as in the key from $`T`$ places.
