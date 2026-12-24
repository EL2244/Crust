# Hardened forms of the pooled pick

We sketch four hardened forms of [the pooled pick](glaze-pooled-pick.md). They aim at cloned or reset signers, adaptive corruption, strong unforgeability and quantum random-oracle queries. Readers are assumed to know the pooled pick already. Most of the techniques are borrowed from [the hardened forms of the joined Glaze](glaze-joined-hardened.md), a sibling design.

## The pooled pick

With the pooled pick a group can produce a single standard ML-DSA signature, which the unmodified FIPS 204 verifier accepts. An ML-DSA signer working alone draws a nonce and answers a challenge, restarting each time the response fails the rejection test. In the pooled pick this work is divided between two phases.

- **Preprocessing, prior to the message.** Every signer readies its secret contributions to a large number of nonces; these contributions are its *latents*. The signer shows they are well formed with a single *batch proof* covering the entire pool, and it authenticates them with MACs so that it can no longer change them. The correlated values underlying the MACs come from a shared component called the *engine*.
- **Signing, once the message is known.** Many challenges are tried for every nonce. Laying out the challenges' weights as intervals along a line, the signers search, on shares, for the challenge they will answer. This search relies on an envelope exceeding the true weights by a fixed factor. After that, an *exact test* at the selected challenge $`k`$ either passes or refuses. For any nonce, the result is a pass at $`k`$, a refusal at $`k`$, or no pick.

The basic rule, where the search proceeds by halving, is named the *plain rule*. The argument for it assumes that corruption is static, that hash queries are classical, that no signer's process is ever cloned or reset, and that a forgery is a signature on a new message. The forms that follow lift these assumptions, though not simultaneously. Which form applies is settled for a key at the time it is dealt:

- the **bound form** withstands cloned or reset signers, and adaptive corruption via a guess of the corrupt set;
- the **late form** handles adaptive corruption with no guess needed;
- the **strong form** leaves every protocol step unchanged and achieves strong unforgeability;
- the **wide level** lengthens digests and seeds to obtain security against quantum queries.

Each of the four retains the plain rule's setting, namely up to $`f = T - 1`$ corrupt signers, $`T \le 17`$, and a dealt key for listed sets of signers.

## Cloned and reset signers

Cloning puts the MAC key at risk. Each time signers open a sum, the reported sums are tested against the MACs by a *check*. The check opens $`\delta - \phi`$. Here $`\delta`$, which is zero in an honest run, equals the MAC key $`\Delta`$ multiplied by a weighted sum of the errors in the reported sums, and $`\phi`$ is a mask reserved for this one check.

Consider a signer whose process has been cloned, with the corrupt signers and the coordinator reporting true sums to one copy and a false sum to the other. Were both copies to open the check under one and the same $`\phi`$, their openings would differ by $`\Delta`$ multiplied by an error the adversary knows, exposing $`\Delta`$.

This is already ruled out by how the pooled pick opens values. Values are opened as a *padded sum*. Each signer adds to its share pads derived from its *pair keys* (the keys it holds in common with every other signer), and in the total these pads cancel. Every pad is additionally keyed on the sender's *view*, meaning all that the sender has been shown for this nonce. As a result, the pads cancel only if all honest signers send on the same view.

A signer counts as *good* if it is honest, is never cloned and never repeats the draw with which it starts a pool; a good signer sends on just one view in each round of a nonce, and it spends the values that the pool holds for a search on one nonce only. Without these rules, two checks open under one $`\phi`$ and give $`\Delta`$. In the cloning scenario just described, the share of each copy includes a pad that it shares with the good signer and that is keyed on that copy's view. Of the two views, the good signer sends on just one. There the pads cancel and the check is opened once, while on the other view the pad fails to cancel and the message of that copy is uniformly random.

So long as one good signer takes part, the adversary never sees any mask, check or nonce used twice. After the commitments have been opened, the subsequent steps require no additional protection; the joined Glaze, by contrast, has to seal three replies. The remaining steps are covered by three rules:

- **The pool.** Because the pool's proofs travel in the clear, a signer answers a request of the pool only once all other signers have approved that very request. These approvals are *gates*, tags under a key derived from the pair key of sender and receiver. A gate names its sender, its receiver, the request with digests of all its private parts, and the chain of requests before it, and a signer gives gates for one request in each round. Otherwise a copy proves twice on one commitment. Before its gates leave, a signer tests that its own entry stands in the list of the signers' commitments, which travels in the part common to all. Otherwise the toss opens on a foreign entry. The gates double the pool's round count.
- **Randomness.** Two copies on the same view carry identical pads, which obliges them to send identical bytes. For this reason no call takes fresh bytes after the start of a pool. Each random choice a signer makes is derived from what it has been shown (the chain of requests in the pool, with the nonce's number for a commitment and also the view for a response) together with a single per-pool string, namely a hash of the signer's *own key* (32 bytes held by no other party), the pool's task, a digest of its build and platform, and the bytes that it draws at the start. Without the digest, two builds on equal bytes send two values under one pad.
- **Seeds.** A one-time pad masks each commitment, and its seed is opened after the message. Because the seeds are opened together as a single padded sum, they open on only one view, with a single list of commitments, a single sum of the masked commitments and a single message. If the view lacks this sum or the message, a copy binds a second one, and two replies give its share. A signer sends only if its own commitment stands at its place in the list, and the next step takes list and sum from this view alone, since a sum named after the seeds picks the challenge. The masks on a response are keyed on the view as well.

The plain rule's ordering applies: a signer commits only to a fresh nonce, afterwards erases the secret from which it drew that nonce, and erases the nonce's shared values when the nonce ends. Failing this, a second commitment to a nonce that is in use discloses sums of hidden values, and also the key, if the nonce's shared values live on after it. Another rule concerns silence and timing. In the pool, no message goes out on a refusal; past the engine's final check, no refusal reads a share; and the tests of gates and of the own seed are never cut short.

Calls of another form refuse the key, since a plain call takes fresh bytes and no gate, and a copy would show two proofs on one list. The bound form consists of these rules. No round is added after the message. Tolerance of copies and resets extends to signers but not to the dealer, which draws fresh bytes and is never cloned. Under static corruption and with these rules in place, we expect the plain rule's bound to hold provided every pool includes a good signer. [A toy](../../code/calc/variants/pick_hard_toy.py) plays the attacks that work when a rule is dropped.

## Adaptive corruption with a guess

Adaptive corruption allows a signer to be corrupted at any point, and the corrupted signer's past state is revealed in its entirety. The simplest proof has the reduction guess in advance which signers will be corrupted. It fails whenever the guess is wrong; the loss is a factor equal to the number of possible corrupt sets. When 16 signers are corrupt at 17 of 25, this factor is $`\binom{25}{16}`$, about $`2^{21}`$, and the proof gives up 21 bits.

The bound has three groups of terms that escape this loss:

- **False batch proofs.** A false proof is an event that involves only the hash and is independent of which signers are corrupted.
- **The engine.** The sketch resamples the engine's values, concealing the difference between new and old values in the padded sums. Signers continue to hold their true shares and reveal them upon corruption. The engine's problems lose a few bits at an equal number of pools, as they do in the joined Glaze.
- **The MAC key.** The key is one of the resampled values, so the old shares that a corruption reveals are independent of the new key.

The guess therefore affects the *core*, the terms for the distribution of the signature itself: those for MLWE and SelfTargetMSIS, and one statistical term. It also affects terms in hash calls, which stay below the term for false proofs even after the guess has multiplied them.

The term that dominates decides whether the guess lowers the security level. On ML-DSA-87's verifier, with the target set at ML-DSA-65's level, a false batch proof dominates, at [2<sup>−192</sup> per hash call](../../specs/glaze-pooled-proof.md#7-why-it-meets-premise-b). [An estimate](../../proofs/glaze-narrower-key.md#4-how-narrow) puts the signing key, of widths $`(1.0, 0.663)`$, 39 bits above ML-DSA-65's instance in gates, which exceeds the 21 bits spent on the guess, and the guess costs nothing. When ML-DSA-65's verifier is used, the key has [less than a bit of margin](glaze.md#security), so the core dominates, and the level drops by all that the guess costs, ending below ML-DSA-65's.

## Adaptive corruption without a guess

Without guessing, the reduction learns about a signer only when that signer is corrupted. At that point it must *explain* the signer: produce latents consistent with everything the run has opened so far.

The starting point is the static simulator of the pooled pick. This simulator samples each nonce's outcome (pass at $`k`$, refusal at $`k`$, or no pick), and the probabilities it uses depend only on the values of the corrupt signers. A property of Hermite polynomials makes this possible. The test measures a score to which each signer contributes a part, and a Hermite polynomial of the score, averaged over the honest parts, equals the same polynomial of the corrupt part alone.

The averaging is done one signer at a time. For $`\mathrm{He}_2 = \xi^2 - v`$, with $`v`$ the variance of $`\xi`$, write $`v^{\rm c}`$ for the variance of the corrupt part $`\xi^{\rm c}`$, and let one further signer's part $`\xi'`$ have mean zero and variance $`v'`$. Averaging $`(\xi^{\rm c} + \xi')^2 - v^{\rm c} - v'`$ over $`\xi'`$ gives $`(\xi^{\rm c})^2 - v^{\rm c}`$.

This makes the probability of an outcome a *martingale* as signers are corrupted one after another: before each corruption, its value equals its expected value after that corruption, taken over the latent of the signer being corrupted. The rule for explaining a signer follows from this: its latent is sampled with probability proportional to the latent's prior probability times the probability of the outcome given that latent.

In numbers: a latent takes two values, each with probability 1/2, and the sampled outcome has probability 0.2 overall, 0.3 given the first value and 0.1 given the second. When the signer is corrupted, the simulator reveals the first value with probability 3/4. The outcome paired with the first value has mass $`0.2 \cdot 3/4 = 0.15`$, equal to the mass $`1/2 \cdot 0.3`$ that a static proof assigns when it treats this signer as corrupt from the start.

The weights of successive corruptions telescope. By the end, the simulated view has the mass that a static proof would give it for the final corrupt set. Each sampling step reads only the key of the signer just corrupted, and that key is already known by then.

### The lack and the length of the line

The martingale argument misses one small mass, the *lack*: mass that is lost where a weight runs past its interval or the intervals run past the line. A static proof fills the lack by adding mass at those places, under a bound that holds for every honest key. These additions do not compose across corruptions, because mass added before a corruption need not cover the expectation of mass added after it. Two variants sidestep the problem.

- **The long line.** The line is lengthened severalfold, and the number of challenges is doubled. The aim is a lack small enough to treat as just another error term, so that no reduction reads a batch proof.
- **The short line.** The line gets only a little longer. The idea is to take all the added masses from one family of convex bounds that compose. In this case the reduction must decode the batch proofs, and this fixed work sets a floor on the forging probability the bound can establish. A full argument for such a family is open.

The late form inherits the bound form's rules and borrows two tools from the late form of the joined Glaze: a key on a grid, and *veils*, which add masks to the commitments. A veil comes from the pair keys, names pool and nonce, and is added before the commitment is rounded, since one that serves two nonces or two pools shows the difference of two commitments. The late form thus binds each veil to one pool and one nonce. It can do without a committed radius or a rotation, because the MACs bind each latent already. It calls for dedicated parameter sets and a dedicated key, and for $`N \gt T`$ the argument would bottom out in MLWE with continuous errors.

## Strong unforgeability

In [the strong game](../ground/definitions.md#strong-unforgeability-and-uniqueness-of-the-response), forgeries include a second signature on a message that has already been signed. Since retries can sign a message more than once, the game counts *releases*, with each release excusing one signature. A nonce is released when all honest signers have sent, on one view, in the round that opens the verdict of its exact test, whether that verdict is a pass or a refusal.

Having no signing key, the simulator signs by programming ML-DSA's hash. A forgery at a programmed point does not solve SelfTargetMSIS, so the simulator confines its programming to one point for each nonce that will pass.

The adversary can stop a nonce that will pass before its release and target the point programmed for it. Against this attack, a stopped pass must be indistinguishable to the adversary from a refusal, at which nothing is programmed, and the reduction loses about the ratio of the probability of a pass to the probability of a refusal.

For the pooled pick this ratio is high: the search reveals $`k`$, after which the exact test rarely refuses. The simulation is a different case. There, view by view, the envelope's fixed factor over the weight ensures that a refusal is at least a small fixed fraction as likely as a pass. [The floor under failures](../../proofs/glaze-pooled-pick.md#theorem) puts this fraction at approximately 0.3%. A reduction would lose a factor close to that fraction's inverse, 345 or so, on SelfTargetMSIS, and on MLWE against quantum queries, while MSIS contributes one more term to the bound. None of the protocol's steps changes. Decoding the batch proofs on the line of the plain rule, the classical reduction on ML-DSA-65 runs into a floor comparable to the short line's, and a guess multiplies that floor.

Bits can be won back by refusing more often. In the absence of a guess, the strong form uses a line longer than the long line. The strong form on the short line is open, as is the strong form against quantum queries without a guess.

## Longer digests against quantum queries

In the classical setting, the following two probabilities are small. The batch proof fails with probability $`2^{-192}`$ per hash call. Because each response is encrypted under the hash stream of a 216-bit seed, a guess of the seed succeeds with probability $`2^{-216}`$. For an adversary making $`2^{128}`$ quantum queries at depth $`2^{64}`$, both bounds grow by about four times the product of the two counts, $`2^{194}`$, by [the search bound for semi-classical oracles](../../references.md#ahu19). The first bound is then used up entirely, and the second retains 22 bits.

The wide level uses 64-byte digests, opens more positions in the batch proof, and gives the seed four field elements rather than three. The coins and the secret of the toss are 64 bytes at this level as well. Every subsequent hash that derives weights or challenges takes the toss seed as input and includes its round. Inside the batch proof, the pads use more free values, the hash of each leaf includes its position, and a single call produces both the bits of work and the positions. These changes aim at ML-DSA-65's security level, also with ML-DSA-87's verifier.

On the plain rule's line, the MLWE and SelfTargetMSIS solvers maintain a quantum record of the queries underlying the batch proofs, which they read in a few rare draws. On the long line the solvers keep no record and do not read from the hash. The quantum argument for the short line is open.

## Cost

We compare with the hardened joined Glaze, which needs five rounds after the message, whereas the pooled pick needs tens of rounds.

- **ML-DSA-87's verifier.** On the wider key the margin absorbs the guess, so the bound form serves against adaptive corruption.
- **[A narrower key](glaze-narrower-key.md).** The sketches here do not extend to the pooled pick under this key.
- **ML-DSA-65's verifier.** The late form is the only one that keeps the level.

In the joined Glaze each signer downloads the other signers' proofs after the message, and in the pooled pick it downloads none. The pooled pick is preferable when received bytes matter more than the number of rounds.

## Limitations

- **One good signer per pool, for the pool's lifetime.** Suppose that signer, together with every other signer except a cloned one, is read later. Then everything the clone's copies sent is opened, and the MAC key can be recovered from a round of a check that the copies ran on two reports. When $`T - 1`$ signers are corrupt, the sole honest signer has to be the good one, so no cloning can be tolerated. If all honest signers of a pool are cloned after they commit, two signatures give the signing key.
- **Secrecy of own keys.** A fault at a copy is treated as a corruption, and so is a build that computes other values under the same digest. The claim requires every signer's own key to stay secret. The claim covers neither of two cases: a copy that retains an approval later withdrawn, and an old store that retains a dropped key.
- **Calls.** Calls to the engine, the MACs, the batch proof and the signer's steps after the pool must be functions of their inputs. They write no store and read no other pool, except to refuse a pool whose identifier was taken before, and the calls that make a pool run once each and in order. Their timing and memory accesses may reveal nothing beyond their verdicts and the positions of refused words, and any load must run in time that does not depend on a secret. The implementation is responsible for these properties. With quantum queries, the engine's reductions are further required to keep no record of hash queries, which we assume. Except on the long line, the wide level assumes that the solvers keep their quantum record with no overhead.
- **Assumptions.** The core is based on MLWE on a grid (with continuous errors in the late form), on SelfTargetMSIS, and, for the strong form, on MSIS. For the machinery, the assumptions are ring-LWE and module-LWE, with KMAC modelled as a random oracle.
- **Scope.** The sketches are limited to the plain rule, that is, search by halving, checks in dedicated rounds, MACs from the engine, a dealt key and exact draws. The arguments do not address the ranked rule, the faster forms, keys on small groups or key generation, and aborts cannot be identified.

## Related designs and credits

Used on [the mirrored pick](glaze-mirrored-pick.md), the same techniques should equip it with tolerance of cloning, adaptive corruption with a guess, and a weaker strong form. For dealerless keys, that hinges on a premise about the calls in its steps, and whether the premise holds is not known. At 17 of 25 the narrower key sits fewer bits above ML-DSA-65's level than the guess costs. [The hardened lasting key](glaze-lasting-hardened.md) is available to any signer set named with the message. That key does not lose its security under cloned memory, nor under adaptive corruption with a guess, so long as a log is kept that is never rolled back.

The joined Glaze explains corrupted signers in another way: through honest scores that no single signer owns. For that, the distribution of the scores has to be public, and the pad on Glaze's score makes it so. The pooled pick has no pad of this kind, and the martingale argument does its job instead.

[Katsumata, Reichle and Takemure](../../references.md#krt24) devised veils, padded sums that a corruption completes, and draws that belong to no signer. Credit for pads keyed on the view goes to them and to [Espitau, Katsumata and Takemure](../../references.md#tanuki). It is classical that the Hermite form is preserved under averaging over one summand ([Ta](../../references.md#appell-polynomials), Corollary 2.17; [Huang](../../references.md#huang20), section 2.2). Sampling a step weighted by a positive martingale is Doob's transform. The argument for the strong form runs along the lines of [the proof for Moulin](../../proofs/moulin-strong.md).
