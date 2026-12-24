# Glaze, hardened

This page develops hardened forms of [joined Glaze](glaze-joined.md). They are meant to stay secure when signers are cloned or reset and, in the bound form, when signers are corrupted adaptively, and they add a level against quantum hash queries. For a second form, the late one, we claim only as a conjecture that adaptive corruption can be borne without a guess. The prerequisites are joined Glaze and the pages on [state](../across/state.md), [adaptive corruption](../across/adaptive.md) and [quantum attackers](../methods/quantum.md). The chief results are these:

- a *bound form*, in which a secret value is never released except on a transcript that every honest signer has approved; it is robust to cloning and answers adaptive corruption by guessing, before the fact, who will be corrupted;
- a *late form*, constructed on top of the bound form, whose claim to avoid the guess is a conjecture, and whose changed signing steps have no proof under static corruption either; for $`N \gt T`$ the proof for its key rests on MLWE with continuous errors;
- a *wide level*, which can be added to either form and uses 64-byte digests to counter quantum queries.

At generation, a key records the form that it is for. After the message, no form adds a round.

## Joined Glaze

In Glaze each signer draws its own nonce and proves correct its input to the one joint rejection test that the group runs.

In joined Glaze a signer prepares, before any message arrives, a *pool* of attempts, each attempt being one nonce used with one challenge. All random draws of a pool are computed from one seed, the *string* of the pool. Once the message is known, attempts are used in *blocks*; a block releases one attempt or none, and joined Glaze draws one random rotation for each block.

A signer performs five steps on each block, the last two for the one attempt that the coordinator calls:

1. Commit: before the message, it commits to its nonce.
2. Reveal.
3. Score: it computes its *score*, which is its input to the joint test.
4. Prove: it proves the score correct.
5. Respond.

The proof for joined Glaze supposes that each step runs exactly once, that signers are corrupted at the start and never later, and that hash queries are classical. All three break down in a realistic setting. Restoring a signer from a snapshot makes it run a step twice. Corrupting a signer partway through gives the adversary values that the reduction never had. Quantum search finds a false proof of a score in about the square root of the classical work. The answer to the first two is to release each secret value late, and only on a transcript that every honest signer has approved; the answer to the third is longer digests.

## Approval checks against cloning

A cloned signer cannot tell a replay from a first run, so only the other signers can protect it.

By the *view* we mean the session's transcript, that is, all that the signers have been shown up to now. Any two signers share a key. An *approval check* (a *gate* in the specification and the proof, and not the application's approval of a message) is a 32-byte tag on a digest of the view, computed under a pair's key. A signer that is never cloned approves one view at each step, never a second, and the output of a step is withheld until all signers have approved.

To illustrate: signer 1 is cloned after it has committed to its nonces, signer 2 is honest and never cloned, and signer 3 colludes with the coordinator. The adversary shows the two clones of signer 1 different views. Its aim is two responses on one nonce, which would reveal signer 1's secret. Each clone's next reply is sealed until signer 2 approves that clone's view. Signer 2 approves only one view, and so one of the two clones never gets as far as its response.

Before the message the checks work one way, and after it another. While a pool is being generated no signature is waiting, so a signer first sends its approvals and runs a step only after it has the approvals of all the other signers. Pool generation has twice as many rounds this way, and a clone on a false view computes nothing.

Rounds after the message are expensive, and so at Reveal, Score and Prove a signer sends its approvals and its reply in one message. The pad that encrypts the reply is a hash of the approvals addressed to that signer. The coordinator relays those approvals; once it has all of them it can compute each pad and take it off. That way a reply opens only on the view that every honest signer approved. No pad covers the response; it is sent only after the approvals for Prove have arrived.

Two clones on one view send the same bytes, as a pool computes its draws from its string and the view. Once the pool is made, Commit is the only step that takes new random bytes, so clones from before this step can hold different nonces for one block. The request for Reveal lists one commitment for each signer, and this fixes which draw serves. A clone on a view that the uncloned signer did not approve discloses nothing beyond timing and length, such as counts of repeated draws and the length of a proof. The proof prices [these traces](../../proofs/glaze-joined-bound.md#2-three-games), and nothing else may show. A signer never exits early while testing the approvals it is handed. An early exit would let the coordinator build them byte by byte from timing and lead a clone to respond on an unapproved view. Until the next such test has passed, a sealed value counts as secret, timing included.

For the argument to work, each pool must contain one *good* signer, that is, one that is honest, is never cloned, and has a draw that never repeats. [The reduction](../../proofs/glaze-joined-bound.md#5-from-copies-to-joint-openings) then opens each step exactly once, at the moment the last approval is sent, and before that moment sends random bytes where the sealed replies would be. The construction instantiates the general [compiler with one good party in each session](../../security/randomness.md#4-compiler) for Glaze. Under an honest majority, [Pingo's bound pools](../../proofs/resets-glaze.md#1-pingo-with-bound-pools) take the same step.

## Adaptive corruption by guessing

For adaptive corruption, the simplest reduction guesses beforehand which signers will be corrupted. At 17 of 25 this guess loses [21 bits](../../code/calc/variants/glaze_bound_prices.py), since 16 of 25 parties can be picked in about $`2^{21}`$ ways.

The bound form makes the loss smaller. In joined Glaze's bound, the largest term is the probability of a false proof of a score. That event depends only on the hash function, not on which signers are corrupted. Hence, with a dealt key, this term is counted before the guess, which multiplies only the remaining terms (the lattice problems, the preprocessing mechanism that prepares the pool's material, and the statistical terms). For a generated key in this form, the loss is [25 bits](../../proofs/glaze-joined-keys.md#6-failed-checks) and falls on the entire bound.

How much the guess matters turns on which term sets the key's security level. A level set by the proof term loses no margin to the guess, even though the guess does enlarge the other terms it multiplies. For instance, with $`2^{64}`$ runs at 17 of 25, the statistical term of the engine moves from $`2^{-66.7}`$ to $`2^{-45.7}`$ ([computed](../../code/calc/variants/glaze_bound_prices.py)). [The narrower key](glaze-narrower-key.md) on ML-DSA-87's verifier is [an estimated 17.5 bits](../../proofs/glaze-narrower-key.md#4-how-narrow) above ML-DSA-65's level, so at 17 of 25 the guess brings it to around 3.5 bits below that level. For keys under ML-DSA-65's verifier the other terms set the level, and the guess comes out of it in full.

## Adaptive corruption without a guess

The late form is meant to eliminate the guess. We conjecture that it succeeds. Below we give the design and our reasons for expecting the conjecture to hold. Each time a signer is corrupted, the reduction has to construct that signer's past at that moment, without the key. The late form has a rule for every one of the four values that determine a signer's past.

The commitment. Every signer's rounded commitment is opened individually, while the reduction has planted the public key in one of these commitments and holds no nonce for it. For this reason signers add *veils* (masks derived from the pair keys) before rounding. The veils cancel out in the sum while making every commitment independent of its nonce.

The radius. A score is a reading of the radius of a hidden value. Before the score has been proved, its owner could put that radius anywhere in a narrow range, called a shell. In the late form the radius is committed together with the nonce, which leaves a signer corrupted after the challenge almost no room to change its score.

The rotation. A single corruption has to be explained in all attempts of a block at the same time, which is impossible with one rotation per block. Hence every attempt gets a separate rotation.

The key. When $`N \gt T`$, key pieces lie on a grid with 64 steps per unit. This grid is fine enough for the reduction to choose the pieces corruption by corruption and keep them matching the public key. Key generation opens nothing but masked sums. This part is [proved](../../proofs/glaze-joined-keys.md#4-falls), for classical queries. For a generated key, the price of [failed key checks](../../proofs/glaze-joined-keys.md#6-failed-checks) rests on a model of normal rests and sampled rates.

Honest scores are drawn [without an owner](../across/adaptive.md#pairwise-masks-programmed-at-corruption) and assigned to signers in the order of their corruption. This technique comes from [Pingo under adaptive corruption](../../proofs/pingo-adaptive.md), which proves it under an honest majority. Here we use it without one, as part of the conjecture.

The late key is a distinct kind of key. For $`N \gt T`$ its proof relies on MLWE with continuous errors, i.e. errors that are real normal numbers. This puts the late key on rung 3 of the map's ladder of assumptions, the rung for MLWE at a distribution other than ML-DSA's.

## Quantum queries

A quantum adversary with $`Q`$ queries over $`D`$ layers inflates the error of each hash call by a factor of approximately $`DQ`$. For $`2^{128}`$ queries over $`2^{64}`$ layers, $`DQ`$ comes to $`2^{192}`$, which renders the bound vacuous for joined Glaze, whose digests are 48 bytes. At the wide level, digests are 64 bytes and each proof of a score includes more openings. That level aims at the level of ML-DSA-65, even on ML-DSA-87's verifier. For a dealt key under static corruption, with KMAC too read as a random oracle, the query terms at this level [sum to 2<sup>−35.5</sup>](../../proofs/glaze-joined-quantum.md#3-the-theorem), smaller than the $`2^{-33}`$ of a search among ML-DSA-65's challenges, a term shared with a standard ML-DSA key. With a dealt key, the bound form preserves this level under cloning, and with adaptive corruption the guess multiplies these terms as well. We expect the terms for a key from the key generation of the hardened forms to grow with the number of its runs, counting those of clones; [other generated keys](../../proofs/glaze-joined-quantum.md#8-key-generation) are all the proof covers.

A reduction has no way to observe quantum queries and can only record them, in a costly quantum register known as the *database*. Key generation is built to need no database: every contribution is opened under a pad that the reduction can read directly. In signing it is still needed. There the reduction's solvers require from the database both the sums of a block's commitments, which lie behind a Merkle root, and the values the corrupt signers committed, which the solvers use to bias the joint coin toss.

With more than $`T`$ signers, the coordinator writes out the sums in place of the root. Under static corruption, for a key that needs all $`N \gt T`$ parties to sign, the bound swaps the biasing for [a factor of less than 12 bits](../../proofs/glaze-joined-quantum.md#7-a-factor-in-place-of-the-tilt). Here the solvers need no database on ML-DSA-87's verifier. On ML-DSA-65's verifier the level is set by the lattice problems of the key, and this factor weighs on them, so there this approach falls short of the level by at most that factor.

When exactly $`T`$ parties sign, this factor would rise to [almost 60 bits](../../proofs/glaze-joined-quantum.md#7-a-factor-in-place-of-the-tilt) with 17 signers. That is why the solvers keep the database in this case, as we expect them to in the late form under adaptive corruption. In both of these cases, and also on ML-DSA-65's verifier when all parties sign, the wide level meets its target only if the database costs nothing. If the database is [charged as a circuit](../../proofs/quantum-database.md#7-what-a-solver-pays), the wide level falls well short.

## Limits

### Honesty requirements

- Every pool requires one good signer that is never corrupted, also after the pool has ended. A pool with no such signer leaves the key uncovered from then on, once all its signers have approved its first request. If exactly $`T`$ sign and $`T - 1`$ of them are corrupt, none of the signers may be cloned. If all $`N \gt T`$ sign, $`N - T`$ of them may be cloned. Should every honest signer be cloned after Commit, two signatures are enough to reveal the key.
- The state of the good signer must stay unread afterwards. Otherwise the values that the clones sealed inside a block are opened.
- Key generation requires the same of one party. Should that party's state be read later, clones of the other parties can plant a key.
- The dealer is still a trusted party. It takes fresh randomness and is never cloned or restored, since repeated bytes deal one key twice. A single error in [what it distributes](glaze-joined.md#limits) can reveal the key.

### Corruption

A pool's string is computed as a hash of the signer's individual key together with a digest of its build and platform, which makes that key a secret the claim depends on. Both a fault at a clone and a build that computes different values under the same digest count as corruptions.

### Assumed counts

The bounds impose caps on the numbers of runs and attempts. These numbers are not counted anywhere in the code, and cloning increases some of them with no approved message.

### Properties not provided

- Key generation in the late form verifies no party's contribution to the public key, letting one party spoil the key without being detected, or hold on to a veto.
- A false approval ruins a block or stalls a pool, with no cheater identified.
- Share refresh and share transfer are absent from every form.

### Variants covered

The hardened forms wrap joined Glaze proper. They do not extend to [counts for signer sets](glaze-set-counts.md), [keys on small groups](glaze-group-keys.md), [tossed proofs](glaze-tossed-proof.md) or [menus by the number present](glaze-menu.md). Coverage of [the pool on squares](glaze-small-pool.md) is limited to a key of the plain form that has no wide level.

## Related designs and credits

[Glaze on a lasting engine key, hardened](glaze-lasting-hardened.md) gets to a similar result differently, running the mechanism that prepares attempts on a separate long-lived key. Assuming a dealt signing key with bits to spare, plus signer records that never roll back, it withstands cloning, quantum queries and, with a guess, adaptive corruption.

[The sealed form of Glaze](../../proofs/resets-glaze.md#2-glaze-in-the-sealed-form) places every request on a single chain, and its theorem assumes that nothing shows through timing.

The veils on commitments, together with the honest draws assigned at corruption, originate with Katsumata, Reichle and Takemure ([2024](../../references.md#krt24)). The approval checks build on openings that wait on an approved view, an idea found in *[Gargos](../../references.md#gargos)* and *[Rackle](../../references.md#rackle)*.
