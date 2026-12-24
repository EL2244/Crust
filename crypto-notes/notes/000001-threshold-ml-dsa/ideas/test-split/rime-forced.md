# Forced draws: identifiable abort for local tests

*Forced draws* is a variant of [Rime with earned responses](rime-earned.md) that makes aborts identifiable when all signers but one may be corrupt and no helper is available. Provided the coordinator is honest and the signers approve the message, each failed session either names a cheater or fails in a way consistent with honest bad luck. It extends [earned responses](rime-earned.md) and takes up [the discussion of honest aborts](../across/cheaters.md). The design is a sketch, with no specification or code. What is proved are [limits on what any such form can name](../../proofs/rime-forced.md#4-what-no-such-form-names).

## Setting

[Rime](rime-earned.md) signs with local tests. The key is a sum of short *pieces*, and each signer tests its own part of the response, which reads its part of the key. With earned responses, any 17 of 25 can sign, and only hash functions underlie the mechanism that computes the signature. Earned responses is a short-lived form. Its proof covers $`2^{44}`$ attempts by each party, each attempt pairing one nonce with one challenge.

A session runs through many attempts. It ends with a signature when the signers all accept one attempt and the sum of their responses passes the verifier. Most sessions fail without anyone at fault. A cheater who spoils sessions hides among those honest failures, because [an honest abort is indistinguishable from a dishonest one](../across/cheaters.md).

Forced draws does away with this ambiguity. Any random choice that a cheater could bias is formed from two halves. The signer commits to one, a seed sent later contributes the other, and the outcome is settled when the seed becomes public. After a failed session, each signer can be made to prove that it respected its draws. With an honest coordinator, a failed session has one of two outcomes. A cheater is named, or else the session *fails cleanly*, with every proof and check passing and both ends of each pair agreeing, the way they do in an honest failure. Cheaters who keep to the rules can raise the rate of clean failures, and we expect the rise to be small.

## Forcing committed values

The construction starts from Blum's [coin tossing into the well](../../references.md#coin-well). First a signer commits to a secret value. The coordinator later sends a seed, which adds a uniform value to it. If the coin has four values and one of them means refuse, the sum refuses with probability 1/4 for any committed value. A value obtained like this is said to be *tossed*.

A session involves four seeds, and each one follows the signers' commitments to the values it affects:

1. the first tosses the nonce;
2. the second shifts the grid the signers round on;
3. the third tosses the coin by which a signer accepts or refuses an attempt;
4. the fourth, which the coordinator withholds until a dispute, checks the masks on responses.

While sessions produce signatures, there are no proofs. Zero-knowledge proofs come in only after a failure.

## Binding the nonce, the accept bit and the response

Say every signer answers and the session fails all the same. There are two ways for this to happen. In the first, the signers never all accepted one attempt. In the second, one attempt was *released* (all accepted it and sent their responses) and the verifier rejected the sum. The first kind can come from a cheater's accept bit, the second from its nonce or its response. The three are bound separately.

### The nonce

A nonce can be bounded [without being checked](../test-hidden/glaze-forced.md#norm-bounds-do-not-check-a-local-nonce). Three cheaters who draw shared noise satisfy every bound, yet with that noise many fewer released attempts pass the verifier. That is why the nonce is tossed, as it is in Glaze.

A Gaussian vector is the product of a random length and a uniform direction. A uniformly random rotation of any fixed direction is itself a uniform direction. The signer commits to a bit string and a direction (a unit vector of 256 reals) for each polynomial of the nonce. The first seed acts on both, rotating the direction and adding a second string to the committed one. The sum of the two strings supplies the length. Each signer and polynomial has its rotation and string drawn separately, and under a fresh seed this makes the outcomes within one attempt independent Gaussians, regardless of what was committed. After that the signer scales and rounds them. All attempts of a session share one rotation, and for that reason each attempt needs fresh directions and strings. A direction used twice gives two parallel nonces, and no argument for the key deals with that case. Any rotation of an honest direction is uniform, so the coordinator can be given the choice of seed, and a coordinator who cheats gains no ground against the key.

Each signer rounds its part of $`\mathbf{w}`$ to a grid, and that rounding brings two more choices.

The first concerns the rounding itself. Under earned responses a signer rounds randomly, and the rounding error joins the noise that hides the key. The signature is checked by ML-DSA-87's verifier, so $`\mathbf{w}`$ has 8 × 256 = 2,048 coefficients, and the rounding of each is a free choice. In forced draws this noise moves into the nonce as a second part $`\mathbf{y}'`$, tossed by the same first seed, and the rounding of the *image* $`\mathbf{A}\mathbf{y} + \mathbf{y}'`$ is deterministic.

The second choice stems from the proof, which accepts all nonces within a small tolerance of the tossed one. From among those nonces a cheater could choose one whose image rounds badly. Against this, the signer hashes the exact image first, and the second seed shifts the grid only after that, separately for each signer and attempt. At a later stage of the session the coordinator steers $`\mathbf{w}`$ away from the edges of the cells that HighBits reads, and near those edges the signers send finer digits. The rounding errors no longer hide anything, but they claim space in the signature's hints, so the cells must be finer and signatures become longer.

### The accept bit

A signer accepts an attempt when a uniform coin comes out below an acceptance probability of about three quarters, close to the $`1/M`$ of rejection sampling. This rule refines the four-valued coin described above. If the coin were unconstrained, even three cheaters who see the honest accept bits first could block every attempt and yet pass for honest ([Proposition U2](../../proofs/rime-forced.md#4-what-no-such-form-names)). The coin is therefore tossed. While the challenge is unknown, the signer commits to 16 bits. The third seed adds 16 more, drawn separately for each signer and attempt, and the coin's top bits are the sum. The lower bits stay free, but they shift the coin by less than $`2^{-16}`$.

The acceptance probability must also be bound, and one more element of Rime comes in here. A signer responds with its share of the key, but the local test it runs uses its *rest*, which for each signer set is a short vector belonging to that signer. The nonce must hide the challenge multiplied by the rest, and accepted nonces are centred in a way that cancels this product.

Whatever effect the nonce has on the acceptance probability passes through one number, the *score*: a weighted inner product of the nonce with the challenge times the rest. As a linear function of the challenge, the score can be written as the inner product of the challenge with a single polynomial $`\pmb{\eta}`$ built from the nonce and the rest. Along with its 16 bits, the signer commits to $`\pmb{\eta}`$. A zero-knowledge proof that the coin lay above the acceptance probability corresponding to the committed $`\pmb{\eta}`$ is called a *proved refusal*. Neither $`\pmb{\eta}`$ nor the coin is ever opened, since [either one leaks the key](../../proofs/rime-forced.md#4-what-no-such-form-names) over many refusals.

All this proof guarantees is that $`\pmb{\eta}`$ is short. It does not show that $`\pmb{\eta}`$ is the true value, and it does not need to. Challenges are restricted to *fit* ones. In a fit challenge one coefficient is fixed at $`+1`$, and the public filters that select it return the same verdict for the vector of its remaining coefficients as for that vector negated. The first fit candidate is taken, with no ranking among candidates. Score and response depend only on that vector, and the vector is as likely as its negative, so every committed $`\pmb{\eta}`$, true or not, has a score whose mean is zero.

The acceptance probability depends exponentially on the score. Scores of $`\pm 0.1`$ multiply it by 1.105 and 0.905, and the mean of the two is greater than 1. By convexity, and up to small tolerances, a cheater refuses no more often with any short $`\pmb{\eta}`$ than with $`\pmb{\eta} = 0`$. Convexity fails where the probability hits its cap of 1, and a short $`\pmb{\eta}`$ seldom reaches that cap.

If none of the attempts was accepted by all signers, then for each attempt not yet excluded by a public test, the coordinator asks one of the refusing signers for its proved refusal. In an attempt that all signers should have accepted, every refusal is false and cannot be proved.

### The response

Responses travel under masks that each pair of signers derives from a shared *pair key*. If a released attempt fails at the verifier, the coordinator requests a proved refusal for every earlier attempt, as above, and in a *dispute* each signer proves that:

- its nonce was the one that was tossed;
- its accept bit came from its tossed coin;
- its response equals the nonce plus the challenge times its share, plus masks.

In the key's public record the dealer places a commitment that binds the share. The dealer passes the randomness of that commitment to the signer and to no other party, and erases it, since it opens the share.

On the released attempt the signer opens two more things: the image it hashed, and its noise at the positions where it sent finer digits. No other noise is opened. Its proof ties both openings to its nonce, and any party can match them against the rounded image and the finer digits that the signer sent.

The masks are checked separately. The fourth seed selects six random linear combinations of each mask. Each end of a pair pads these sums with a value derived from the pair key and then publishes them, and the proof of each signer binds its response to the sums it published. A pad is reserved for one attempt of one session and for one fourth seed, which the signer compares with the hash sent at step 6. Reusing a pad for two sums, or publishing a sum with no pad, would put combinations of the mask between two honest signers in the open. Here is a small example with a single sum modulo 11, weights 2 and 1, and pad 6. If the mask is $`(3, 4)`$, each honest end publishes $`2 \cdot 3 + 4 + 6 \equiv 5`$, but an end that masked with $`(4, 4)`$ is bound to 7.

If the two ends have signed unequal sums on the same eight requests, which fix the attempt and, through its hash, the fourth seed, then one of the ends is cheating ([barring faults](#limits)), and that cheater already knows the pair key. For this reason the honest end opens the key on the strength of its partner's signature, and in no other case. It must first have signed its own sums. It compares with the copy in its memory, and it tests the partner's signature, the requests that signature lists and the hash of the sums. If it skips any of these tests, a coordinator can open the key between two honest signers. The key's public record holds a hash of every pair key. With these hashes, any observer can confirm the opened key, work out the true sums and point out the end whose published values do not match them. The party pointed out must not sign again, since that pair key is used across all of the pair's sessions and is now public.

### The rest

A signer has one rest per set of 17 that contains it, which at 17 of 25 means $`\binom{24}{16}`$ = 735,471 sets. That is too many to bind to the key. Instead, before the first seed, the signer commits to a short vector as its rest, and in a dispute its accept bit is checked against that vector.

The damage from a false rest is small. On average, accepted nonces cancel the challenge times the committed vector. A false rest therefore shifts the centre of the summed response only by the challenge times the difference of two short vectors. Even so, with eight or sixteen cheaters, we expect false rests to account for the largest part of what cheaters can add to the rate of clean failures.

## Session structure

No value is computed jointly, and each message is determined by values its sender committed to beforehand. A signer is therefore able to prove every message it sends. A session runs through eight steps: Rime's six, with two more placed before them.

1. *Pledge.* Signers make commitments to their directions, strings and rest.
2. *Image.* On the first seed, each signer hashes the images of its tossed nonces and commits to the part of their noise that the finer digits of step 5 can show.
3. *Commit.* On the second seed, the signers send rounded images under two pads.
4. *Open.* The signers open the first pad.
5. *Refine.* The coordinator sends offsets that steer $`\mathbf{w}`$ away from the cells' edges. The signers send finer digits there and commit to $`\pmb{\eta}`$, their 16 bits and the pads of the sums that check the masks in a dispute.
6. *Reveal.* On the message, which each signer approves, on the third seed and on a hash of the fourth, the signers open the second pad.
7. *Sign.* For every attempt the signers form the challenge and the coin, and they send accept bits.
8. *Respond.* The signers answer one attempt, accepted by all of them, with masked responses. An honest coordinator names the first such attempt, so that each earlier one holds a refusal to review. A signer responds only to an attempt that its own coin accepted, and only if the set has 17 distinct members, so that its test covers every response it sends and none is weighted for a smaller set.

The first five steps take place before the message is known.

The tests of earned responses on lists, seeds and offsets stay, and three rules carry the key through the new steps.

- *Each step once.* A signer has one record of a session. It is held in the memory of one process and is never loaded from storage. The links and the board below share that record. A request that fails a test alters nothing, and a repeated request is answered with the stored reply. Without these rules a nonce can face two challenges or a session can answer twice, and two responses on one nonce lay the share bare.
- *Approval.* The signer computes $`\mu`$ itself from the message that its application approved, signs the approval, which serves all sessions of the term and cannot be withdrawn within it, and takes step 6 on no other value. Otherwise the coordinator obtains a signature on a message of its choice.
- *One view.* Before step 7 the signer confirms that every partner took the same first six requests, either from a tag under their pair key or from that partner's signed reply to step 6 in this term and session. Failing this, two honest signers test differing challenges and the argument for the key breaks.

### Signers that stop responding

A cheater need not lie. It can go silent, and there is no proof to demand for a message that was never sent. To show others that a party was silent there must be a witnessed channel and a clock, and for this the design uses a *board*, a public log with a clock. The board is not a helper. It has no secret, and while every party answers an honest coordinator in time, nothing gets posted to it.

The coordinator starts a *term*, a run of sessions with a deadline on the board's clock, and a party that joins the term commits to taking part in its sessions. A join admits a fixed number of sessions on any signer sets, with no further consent before step 6. The host therefore admits coordinators from its own list and rations joins, so that the party stays within its $`2^{44}`$ attempts, and it bounds the proofs that the party gives off the board. Requests and replies are both signed with one-time signatures: the coordinator signs the eight requests of a session in one hash chain, and a signer signs each reply it sends.

When a reply is late, the coordinator posts the signer's signed transcript and the pending request, and this post is a *summons*. A summons counts only if its request passes, on public values, every test that the signer makes, so a request that passes on the board passes at the signer. At step 6 it therefore holds the signer's signed approval of the message, and at step 7 the partners' signed replies in place of tags. A step of a session is summoned once, and the deadlines of a signer's summonses in a term follow one another and end inside the term. Without these tests a lying coordinator can have an honest signer declared absent. A signer for whom neither a valid reply nor an excuse appears on the board in time incurs a *debt* and is declared absent. An excuse is a signature by the coordinator showing that the signer has already spent this step on another request or has advanced further, or that the session is closed. Only such a close or the end of the term erases a signer's record of a session.

Under these rules a cheater is named either by a *certificate*, a string that proves its deviation to anyone, or by a debt. We assume a board on which a summons pays for the room the signer's answer occupies. On such a board an honest signer can post a reply or an excuse in time, so long as it holds all its terms in one process at a time, never loses its memory, reaches the board in time and computes as fast as the reply deadline assumes. Excluded from this are forgeries, collisions and a small probability that the signer's draws or proofs fail.

## Security and cost

The argument for unforgeability is a sketch that follows the proof for earned responses. An honest nonce and coin keep their distributions whatever the seeds are. Commitments hide statistically, proofs are simulated, sums on masks between honest signers are uniform, and an exact image reveals what a point of Rime's grid revealed before.

Cheaters who keep within all proofs should lift the rate of clean failures by an amount that is bounded, with the bound growing as their number does. For this to hold there must be an honest coordinator, messages at hand, all joins and approvals in time (those of the cheaters too), terms that do not end early, exact draws and a program for the test that stays within its error bound. We outline a form that has no dealer. Each party commits to its shares and proves statements about them, in such a way that a record the parties certify binds all shares to one short key. If the coordinator is honest and all join a run in time, that run should end in a key, in a named party or in a debt left on the board. Most of each party's part of the key is forced by a toss, and cheaters move the key by the small remainder that the toss does not force. The bound is looser in this form. It takes one program for all roles and the first public file of an honest maker that passes the test on its rate, and with each further run of key generation the cheaters get another try at a key for which no such bound holds. The bound on forgery also drops a bit each time the number of runs doubles, so each party keeps count of its runs on a disk that does not roll back, and bounds them.

Forced draws aims at identifiable abort for local tests: any 17 of 25 sign, sixteen may be corrupt, and there is no helper. The coordinator is untrusted for unforgeability and for the claim that no honest party is named, and honest for the claim that cheaters are named. Unforgeability rests on the assumptions of earned responses, MLWE with continuous errors at the widths of the key (rung 3 of [the ranking of assumptions](../ground/assumptions.md)) and SelfTargetMSIS, and on ML-DSA-87 identity keys, which sign the joins that the rule One view reads. The mechanism adds only standards: hash functions, ML-DSA-87 for identity keys and, with no dealer, ML-KEM-1024. Naming and progress would additionally rest on MSIS at other parameters for the commitments, and on the zero-knowledge proofs. The goal is weaker than one ML-DSA-65 signature under a long-term key in three respects. The verifier is stock ML-DSA-87 on [the narrower key](../test-hidden/glaze-narrower-key.md), a key that looks like category 5 but is at ML-DSA-65's level by estimate. It keeps the short life of earned responses, $`2^{44}`$ attempts of each party. Beyond these two, accept bits come first, so an attempt that a signer has accepted counts as signed, a weaker notion of signing.

The cost is high. Forced draws sends more than earned responses even when nobody cheats, since its cells are finer, a session gives one response, replies are signed and each empty session asks for proved refusals. Computation grows with the proofs. A proof takes a random number of trials, and the board's deadlines must cover the slowest, so signing is slow.

Forms of Glaze, which runs one joint test on checked inputs, also name cheaters, each with a limitation. [Glaze with proofs on demand](../test-hidden/glaze-named.md) needs pools and listed signer sets. [Glaze on samples with names](../test-hidden/glaze-lasting-forced.md) keeps failures with no name rare only while at most $`N - T`$ cheaters act. Graupel, which generates the nonce from an encrypted seed, names cheaters in a form with disputes for a small fraction of the bytes and for ML-DSA-65's own verifier. There blame is established only to the coordinator, as a party, a pair or nobody, and the mechanism rests on assumptions at rung 4b of [the ranking of assumptions](../ground/assumptions.md) and on the correct-evaluation assumption. Forced draws would name cheaters to anyone, by certificate or debt, through a board, and its mechanism rests on the standards alone, in an argument made on a dealt key.

## Limits

- To cope with sixteen cheaters, the board must be external to the group. With $`f`$ cheaters, a log kept by the key holders needs $`N \ge 2f + 1`$. The 25 clear that bar with eight cheaters among them, not with sixteen. The board must not rely on signatures made with this key, which excludes a chain whose blocks need such signatures. A dishonest coordinator can shift all traffic onto the board, and cheaters can do the same for the steps they run. In both cases signing is delayed, and no one is named.
- Restarting cannot be told apart from going silent. A party that loses its memory before a term's deadline, hours away, can be declared absent. The same is true of a party that holds terms in two processes at a time.
- Not every fault is named. A lie told in a session that ends with a signature is not named, and the same goes for a refusal to join a term or to approve a message. A refusal of this kind ends the sessions prepared for the set, as a naming does, and an honest coordinator keeps the party out of later sets. The bound on progress does not cover a coordinator that takes such a party back. After nine of the 25 have been excluded, no set of 17 can be formed, no matter whether those nine were honest.
- A copied process that answers twice loses the secrecy of its share immediately, because each nonce is held in memory until its session closes. Without a dealer, a run of key generation that fails opens its seed and never signs. One mark on disk for each run lets a party either certify the key or open the seed, never both, since the seed of a certified run reveals the party's part of the key. A run restored from before its last step, disk and all, can be ordered by the coordinator, with no other party's help, to open the seed behind a key that the other copy has certified, and its party is then regarded as corrupt for this key.
- A fault can open the pair key between two honest parties. With different builds, the two parties may compute different sums. A pair key that changes in memory can lead the unaffected end into opening the true key. To guard against this, a signer runs the verifier on its own proof before it signs its sums. That catches a key that changed after the response, and testing the key against its hash at the same point catches one that changed earlier. Neither test covers unequal builds, and the test of the key does not see a change in another value that the sums read, such as the fourth seed after its comparison. An opened pair key peels the pair's masks off every recorded response, and together with $`T - 1`$ corrupt parties this can compromise the signing key. A party whose fault or build brought about an opening is deemed corrupt for the lifetime of the signing key. The argument for unforgeability works only while such parties and the cheaters add up to at most $`T - 1`$.
- Draws must be exact. When builds differ in how they compute rotations and lengths, an honest proof can fail. The time of a proof must not depend on its witness. No claim is made for adaptive corruption, quantum queries or [the strong form](rime-earned.md#further-properties-of-frost).

## Cheaper variants

Certain options of [earned responses on a menu](rime-earned-nearer.md) touch none of the steps involved in naming, so they carry over here without change. Larger groups and more offsets at step 5 are among them. Part of their saving lasts only while at least 18 signers have never been named and never been late to join or approve. Parties that refuse to join thereby raise the cost again, and are not named for it.

The same key can also be used for a form that names no one ([Glaze on samples](../test-hidden/glaze-lasting-samples.md) is one), with forced draws as the fallback when that form fails too often. The key's security then depends on that form's mechanism as well. A session belongs to one form, whose labels its tags and masks take. A request of the other form is refused before it touches the session, and the attempts of both forms count against one ration. Cheaters who spoil sessions of the cheaper form while following the rules in forced ones are not named. They raise the cost, and one of them can block the set-up of that form. If the coordinator is honest, a board is in place, joins and approvals are timely and at most eight parties are faulty, these cheaters cannot stall signing.

## Related work

The most closely related design is [Glaze with proofs on demand](../test-hidden/glaze-named.md). It fills the same gaps for a joint test and needs more components to do so: a pool, listed signer sets and a board. Our commitments, tossed lengths, zero-knowledge argument and one-time signatures come from it.

- [Gür, Katz and Silde](../../references.md#gks24) introduced proofs after a failure, and [Unmasking TRaccoon](../../references.md#unmasking-traccoon) did the same with opened pair keys. Each works for a verifier of its own, and both follow [Canetti et al.](../../references.md#cggmp20) for ECDSA.
- Using a later coin to force a committed value is Blum's [coin tossing into the well](../../references.md#coin-well), in the augmented form of Goldreich. A proof that noise came from forced coins appears in [Sabater et al.](../../references.md#shpr23), and [MuSig-DN](../../references.md#musig-dn) proves a Schnorr nonce. Shifting by a public value before rounding is [subtractive dither](../../references.md#subtractive-dither).
- [PeerReview](../../references.md#peerreview) is the source of signed logs with challenges, and [Kaleidoscope](../../references.md#kaleidoscope) moves a missing message to a ledger after a timeout.
- In this repository, [charges for each reply](../../proofs/rime-earned-properties.md#5-identifiable-abort) name cheaters without proofs, across hundreds of sessions and without masks. [Open Rime](rime-cheaters.md) convicts or suspects inside a session, for groups of five parties or fewer. It works against at most $`\min(N - T, T - 1)`$ cheaters and with one honest coordinator.
