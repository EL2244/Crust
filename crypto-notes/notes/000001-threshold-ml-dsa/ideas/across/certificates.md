# Publicly verifiable blame in helped Gyre

*Helped Gyre with certificates* is a variant of [helped Gyre](../test-opened/gyre-helped.md) in which a group signing under one standard ML-DSA key, with all signers but one corrupt, can prove to outsiders which party sent a false share. It follows on from [the page on identifying cheaters](cheaters.md).

Helped Gyre has a set of *helpers* that prepare signing material by honest-majority MPC while no message is yet known, and that leave afterwards. This material is grouped into *batches*, and a batch carries many preprocessed attempts for one set of signers and one coordinator. Once the message arrives, the signers use up attempts one at a time. Signing withstands the corruption of all signers but one.

With a MAC, an honest party can catch a false share from a corrupt signer by checking the share against a tag under a key private to that party. The check carries no weight with anyone else, since the key is secret to the party that checks.

The MAC key in this construction is one that can be opened. The checking party, the *checker*, derives its MAC key from one seed, and a hash fixed in preprocessing binds that seed to the key actually in use. On a failed check, the checker publishes the seed and the message, signed by the cheater, that carried the cheater's share. From these, anyone can redo the check and see it fail. Revealing the seed gives up nothing, because a corrupt checker would already know everything it contains.

Together the seed and message make up a *certificate*. Helped Gyre with certificates produces such a certificate for any false share sent after preprocessing. Neither a proof system nor a broadcast is needed, and the cheater need not respond. The design is a sketch with no specification or code. Lean proves its signing layer under static corruption.

## Accountability model

A *judge* is any outsider that, given the group's public file and a byte string (the certificate), outputs one party or none.

A corrupt party's options are to send false values or to stay silent. Without both a clock and a witnessed channel (a bulletin board, say, on which all can see what was posted), silence cannot be told apart from delay. Lacking them, a protocol can at best guarantee *provable abort up to silence*: a session always ends in one of five ways,

- a signature;
- a true rejection, in which the attempt honestly failed ML-DSA's rejection test;
- a newer request, which supersedes the session;
- a certificate;
- a named party that owes a message;

and no honest party is named by a certificate. These two properties hold except with negligible probability. [PeerReview](https://doi.org/10.1145/1294261.1294279) makes servers accountable at these same two levels: a proved false statement and an owed message. [Kondi and Ravi](https://eprint.iacr.org/2025/052) can also certify silence if the witnesses have an honest majority and delays are bounded.

If $`f`$ parties are corrupt, signed Shamir shares constitute sufficient evidence once $`2f + 1`$ of them agree on one polynomial of degree $`f`$, because at least $`f + 1`$ of those shares are honest and they determine the polynomial. For this, $`N \ge 3f + 1`$ parties are needed.

Helped Gyre gets answers from its $`T`$ signers only, and half of them may be corrupt. The corrupt half can reply with shares from a substitute batch that they construct themselves, and a judge that sees signed shares and nothing else cannot tell which half did this. This leaves the judge needing one more string. The string is signed before the message and is about as long as a hash, and half of the signers cannot cheaply produce another batch consistent with it, in the true distribution, but with a different sum. The statement holds for a batch in which fixed functions take the place of random oracles and whose preprocessing fixed no secret that outlives it, and for a string the signers see ([Theorem 1, part 3](../../proofs/certificates.md#2-what-a-judge-must-read)).

A binding string has this property, and there are two things it can bind. Binding the *share* means that the signer commits to its share and, after a failure, proves what it committed to, and this needs a response from the cheater. Binding the *check* means that the string fixes the MAC key with which an honest party checks the share, so that the judge can redo the check without help. Here the string binds the check.

## MAC keys on dealt values

At least $`2f + 1`$ parties act as helpers, and at most 128, as in [helped Gyre's batch](../../proofs/gyre-helped.md#the-batch). Here $`f = T - 1`$, which requires $`N \ge 2T - 1`$, and the signers are among the helpers. A value is *dealt* when it is Shamir-shared among the helpers, and each helper's share of a dealt value is called its *point*. Working on their points, the helpers can add and multiply dealt values while learning none of them.

Start with one preprocessed value $`x`$, three signers and one checker. Signer $`j`$ deals a random $`R_j`$, and the helpers open $`x - R_1 - R_2 - R_3`$, a public remainder that completes the three $`R_j`$ to a sum of $`x`$. The share of signer $`j`$ is $`R_j`$, which only $`j`$ knows.

The MAC that the checker tests on each $`R_j`$ uses three dealt values:

- the checker deals a key $`K`$ that only it knows;
- for each signer the checker deals a fresh pad $`B`$, likewise secret to it;
- signer $`j`$ deals a random tag $`\tau_j`$, known to $`j`$ and to no one else.

Anything a party draws from a seed or a pairwise key is labelled with its dealer, receiver, use and place. Without these labels, two honest signers can draw an identical point for their random values, or an opened seed can uncover the pad that hides a key mask (defined below), and the key can then be recovered. From one seed the checker derives $`K`$, $`B`$ and all of their points that it deals, and it may publish this seed later.

A public *correction* links key and tag, which are drawn independently. Multiplying on their points, the helpers compute it and open it to everyone:

```math
g_j = K R_j + B - \tau_j .
```

The correction reveals nothing: the pad $`B`$ hides the key from the signer, and the tag $`\tau_j`$ hides the share from the checker.

After the message, signer $`j`$ sends $`R_j`$ and $`\tau_j`$ with its signature, and the checker tests the equation using the $`K`$ and $`B`$ it dealt.

Signer 3 might instead send $`R_3 + 1`$. It would then pass only by adding $`K`$ to its tag, a key it can only guess. In the design six independent keys over $`\mathbb{F}_q`$ run in parallel, and against them a guess succeeds with probability $`q^{-6} = 2^{-138}`$. A failed test leads the checker to publish signer 3's signed message, the correction and its seed. The judge expands the seed, evaluates the equation and finds that it does not hold.

The seed was bound earlier, during the batch. Each helper checked the points of $`K`$ and $`B`$ it received against a hash, and all parties, signer 3 among them, signed the root of these hashes. A seed that agrees with this root expands to exactly the points that the honest helpers multiplied, and under those points an honest share never fails. Framing an honest party is thus out of reach for a corrupt checker.

Publishing the seed does not weaken security. The checker's $`K`$ and $`B`$ are all the seed contains, and as the checker may be corrupt from the start, the design must already be secure against an adversary who knows them. A key that has been published is never reused, and the checker throws the batch away.

## Two levels of keys

In the setting above, the checker is the only party that tests. In the design all signers must test, since any of them may be the only honest one: a signer's last step in an attempt opens a mask, and that must never happen on a false sum. Pairwise keys between signers would make each signer read every message. Linearity of the equation lets the work be split into two levels (Figure 1).

- *The coordinator checks messages.* Its own key $`K_0`$ covers all of each signer's message, tag shares included.
- *Each signer checks sums.* The helpers place signer $`i`$'s key $`K_i`$ on $`x`$ itself, taking one *tag share* from each signer, and open the correction $`g = K_i x + B_i - \tau_1 - \tau_2 - \tau_3`$. The coordinator forms two sums, one of the three shares of $`x`$ and one of the three tag shares, and sends both to signer $`i`$, who tests the equation on them.

An honest coordinator catches a false share immediately and never forwards a false sum, and a false sum at a signer therefore convicts the coordinator. On a failed test, the tester publishes the seed behind its key and pads.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/side-certificates-dark.svg">
  <img src="../../figures/side-certificates.svg" width="640" alt="Three signers send shares up to a coordinator, which tests each under its own key and returns sums that each signer tests under its own key. A failed test opens the tester's seed to a judge.">
</picture>

**Figure 1.** The party whose test fails publishes its own seed, and the judge reruns the test on the signed message.

## Protocol

1. **Preprocessing, without the key.** The helpers run helped Gyre's circuit and deal the shares $`R_j`$ and the keys, pads and tags above. They verify all products in one check. A failure at this stage is [replayed](cheaters.md#replay-before-a-commit-point) from the seeds: every random coin is generated from a seed whose hash is listed first. Preprocessing finishes with the *lock*, at which each party signs one digest covering every opened value that a signer will read. A helper refuses to sign unless these are the values it saw. From its own signature on this digest on, a party opens no seed of this kind and no key drawn for the batch from a pairwise key, whoever asks and whether or not the others have signed, since such an opening gives the key once the others have loaded it. Nothing is replayed after the lock. (A checker's MAC key is taken from a separate seed.)
2. **Loading the key**, as explained below.
3. **Binding the message.** For a message approved by its caller, each signer signs a *binding*: the message, a rising counter and a first index above all attempts it has spent. It begins an attempt only under its most recent binding, and only when it has equal bindings from all $`T`$ signers.
4. **Signing**, in the order of helped Gyre, with tested sums in place of its conditional release: open the digits of $`\mathbf{w}_1`$; next the response $`\psi = \xi + 8c\mathbf{s}_1`$, where $`\xi`$ is the nonce and $`c`$ the challenge, and its companion $`\psi'`$; and, if the attempt passes, the mask.

The signature on every protocol message also covers its batch, its step, its position within the step, its recipient and a digest of the transcript that all parties have seen. A party ignores a message unless these match the ones it holds.

**Loading the key.** The one value that depends on the key is $`\psi`$. Prior to the lock, each signer deals a random *key mask* $`\rho_j`$. The challenge is still unknown at that point, but $`c\rho_j`$ is linear in the 256 coefficients of $`c`$. The helpers exploit this by producing 256 tags, and any $`c`$ fixed later combines them into a tag on $`c\rho_j`$. After the lock, signer $`j`$ publishes its key share minus $`\rho_j`$, and from that point on the tags cover the key share.

The published difference must be correct. In FROST it would be checked against a public image of the share. That approach fails here, because the image of a share $`(\mathbf{u}_1, \mathbf{u}_2)`$ is $`\mathbf{A}\mathbf{u}_1 + \mathbf{u}_2`$, and a Shamir share is a long vector, so adding $`(\mathbf{e}, -\mathbf{A}\mathbf{e})`$ alters the share but [leaves the image unchanged](../../proofs/certificates.md#2-what-a-judge-must-read).

Instead, the stored key shares are themselves dealt among all parties, and the hash of each point is published. Each helper then has two points for signer $`j`$: a point of its key share and a point of its key mask. A joint random coin follows. Each helper opens its contribution only once, under a single set of published differences that bears the coordinator's signature. Otherwise a corrupt $`j`$ that knows the coin substitutes a false difference that passes the test below. Honest signers then accept a false sum and may release the mask of a failing attempt, exposing the key. As a polynomial, signer $`j`$ signs a random linear combination of the two sharings, selected by this coin. This polynomial has to be consistent with the published difference, and each helper checks it against its two points. No false polynomial can agree with enough points to satisfy all honest helpers. A complaint opens only the point that the helper shares with the cheater.

This last property holds only if all parties use the same coin. To make sure of it, each helper lists a hash of its contribution before the lock, whose digest covers these hashes. The coordinator, each signer and each helper test every contribution against its hash before they form the coin, and signer $`j`$ signs the coin as well. If a helper were led to use a different coin, it would complain about a correct polynomial, and complaints of that kind reveal the key.

## Rules behind the steps

The key and the judge depend on the rules below. [A model of the parties](../../code/calc/variants/certificates_inputs.py) tries moves against them on a small ring, treating key generation, signatures, the circuit and the batch check as ideal. Each outcome listed below occurs when its rule is removed, and the move that produces it fails under the full set of rules. The grouping follows the model's output.

**A. Task and names.** Each batch begins with a *task*, which identifies the public file, the helpers, the signers, the number of attempts and the coordinator, and carries a fresh nonce from the coordinator.

- A party loads its keys and shares, the degree $`d`$ of the helpers' sharings and the evaluation point of each holder from the file that the task identifies, never from the task itself. The helpers are $`2d + 1`$ or more distinct key holders of that file. Skipping any one of these tests breaks the secrecy of the key. The signers are $`T`$ distinct holders, and if they are not, the mask opens on false values. The coordinator and the cap on attempts are the ones in the file.
- A party draws, for each batch, a fresh nonce and fresh seeds: one for the batch and one for its MAC key. It lists their hashes first and the nonce after them, and checks that its own entries appear in the lists. The identifier of the batch is a hash of the task and these lists, and each *run key*, drawn for the batch from a pairwise key, incorporates it. Each of the following leads to recovery of the key: old lists after a restart, one seed for both uses, or run keys that do not incorporate the identifier.
- A replay requires both ends of a pair to share a run key, and for this reason both list its hash, which identifies no sender. A party opens its pairwise key only when the other end has signed a different hash under the opener's own identifier, at the step and place of this key. Absent this check, a coordinator makes honest parties open pairwise keys, which decrypt a recorded batch and so lead to the key.

**B. Preprocessing.**

- Each tag has a separate pad and separate tag shares, and a correction always opens under a fresh *cover*, a random sharing that vanishes at the packed values. Uncovered corrections expose the key, tag shares reused across tags yield a difference of two polynomials of the key, and a pad reused across tags lets the mask open on false values.
- Each dealer lists a salted hash of the points that it sends to each helper, and each signer also one of each helper's point of its key mask. A helper tests these hashes before it uses the points, and signs the digest of the lock only if the hashes and roots there are those it tested. Otherwise an honest party is named.
- All dealt values, the sharings of the coin for the test of layouts among them, pass a blinded degree test before that coin opens, and no coin opens until the helpers have confirmed to one another, each under its own tag or signature, that their views agree. If this order is broken, a later corruption gets to choose between two coins. Each helper also tests the degree of the opened points of each coin, and without this test two coins pass.
- The test of layouts (described under Security) also checks that each MAC key is constant across all packed attempts, including the coordinator's key on tag shares. Each combination is masked separately, and each helper tests its point and the degree of what is opened. Without the masks, a sum on an honest MAC key becomes public, and without any one of the other tests, the signing key becomes public too.
- With packed attempts the mask is first brought to degree $`d`$. Otherwise the public remainder reveals the mask of another attempt.
- An attempt is *void* if an opened zero makes a bit of its nonce public. Each helper flags void attempts from its view, and the digest of the lock commits to the flags. A signer retrieves them, like every other opened value that it reads, through their path to this digest, at a place that it forms itself. No signer uses a void attempt. Flags that are false or ignored make the key computable.
- The batch check covers the remainders and the corrections. A party signs the digest only after finding its own entries in it, and it continues only once all helpers, all signers and the coordinator have signed its own digest. A party that opens its seed aborts the batch in that very step. Continuing without the helpers' signatures, or after an opening, compromises the key.

**C. Loading and signing.**

- A helper reads a signer's polynomial only under that signer's signature, on its own digest and coin. Complaints about an unsigned polynomial give the key.
- A polynomial is sent as $`d + 1`$ coefficients, and this enforces its degree. The coordinator tests each polynomial against its difference and then signs a single digest of the differences, the coin and the polynomials. A helper forms this digest from the set of differences under which it opened its contribution to the coin, and signs it only if every polynomial meets its points. Each signer checks the polynomials against the weighted sum of the differences, and signs nothing more until all helpers and the coordinator have signed this digest. Failing this, the mask opens on false values. A signer also finds its own difference and polynomial in the digest as it sent them. Without the coordinator's test, or with a false difference in the place of a signer's own, an honest party is named.
- A signer marks an attempt as spent on sending its first share, accepts none below the first index, and keeps the attempt's binding through its rounds, taking them in order. Drop the counter, the first index, the latest binding or equal bindings, and one attempt faces two challenges. Without the mark and the first index together, or the order and the kept binding together, the key can be extracted. Without the approval, the coordinator obtains a signature on a message it chooses.
- Before sending its next share, a signer tests each sum. It sends its share of the mask only if the public test passes, and a rejection ends the attempt alone. It tests the sum of the mask too before it forms the signature. A checker aborts the whole batch as soon as a test under its MAC key fails. Each share and each sum indicates its binding, attempt, value and receiver and, for $`\psi`$, the challenge of its author, and a checker ignores one in which these are not its own. A restart ends the batch, since no part of it is written to disk.

**D. The judge.** It receives the public file from its caller and takes every evaluation point, form and width from the file. It interprets all signatures of a certificate under one identifier whose task identifies this file, each at its step and place. It retrieves roots, corrections and loaded values through their paths to the digest under which the accused signed, compares the root it rebuilds from the opened seed, and evaluates the test under the challenge that the accused declared. During a replay it accepts seeds and run keys only if they match their listed hashes, and a reply from the coordinator only together with the root of the replayed messages. It reads no signature on the lists that come before the identifier, and judges a replayed message only under the digest that the replay forms. An opened pairwise key must match the hash of its pair in the file. A complaint contains the polynomial and its coin, stands under the same digest as the signed polynomial, and opens points consistent with their hashes. Contributions to the coin must match their hashes, two signed values or sets name their signer only if they differ, and the coordinator's digest of the load is judged on its own polynomials, differences and coin. With any one of these rules dropped, an honest party can be named.

## Security

Helped Gyre's circuit adds no noise contributed by an individual signer, and its rejection test is public. A rejection on checked sums is therefore self-evident, and every accepted attempt ends in a signature.

The MACs, corrections and certificates make up the *layer* above the circuit. Any value that the layer opens is either uniform or a function of an opened value and of a key known to the simulator. The forgery argument for the layer, a sketch, follows [helped Gyre's](../../proofs/gyre-helped.md#4-the-theorem) and is a reduction to the standard signer for any fixed hash function. It treats key generation as ideal, takes as given the soundness of the batch check from helped Gyre and the public test of an owed message, and models the hash that expands seeds and pads as a random oracle with classical queries. A message is taken to be signed once the honest signers of some set have bound it. The layer adds the error of the batch check, $`(T + 2)q^{-6}`$ for each batch for guessed tags, and terms for ML-KEM, the signatures on messages and the hash.

Lean proves the signing layer under static corruption, taking key generation, preprocessing, key loading, message signatures and seed commitments to be ideal. Forgery reduces to the standard signer given $`\mathbf{t}`$, with a loop of at least six passes, up to one MLWE term, the matrix term and $`2^{-299}`$ for each prepared attempt, plus $`Tq^{-6}`$ per batch.<sup>[Lean](../../lean/GyreHelped/Main.lean "GyreHelped.blameUnforgeable65'")</sup> For 13 signers and $`2^{64}`$ signatures in full batches of 68 attempts, at [helped Gyre's pass rate](../test-opened/gyre-helped.md) of 0.181, the terms for tags come to between $`2^{-74}`$ and $`2^{-73}`$. They grow with the batches that start, not with the signatures, and a coordinator can keep a batch small or end it early. They rise to about $`2^{-70}`$ at $`2^{64}`$ batches, and to $`2^{-68}`$ at $`2^{66.5}`$, one batch for each attempt.<sup>[Lean](../../lean/GyreHelped/Witness/BlameMissed.lean "GyreHelped.Witness.BlameMissed.mac_terms")</sup>

Lean also covers blame in this model. Signing yields no certificate against an honest signer, and yields one against an honest coordinator with probability at most $`q^{-6}`$ per batch.<sup>[Lean](../../lean/GyreHelped/Main.lean "GyreHelped.blameSoundness'")</sup> A false sum or share that is signed under the challenge of a waiting honest party, and reaches it, results in a certificate, up to such terms.<sup>Lean: [sums](../../lean/GyreHelped/Main.lean "GyreHelped.blameFalseSumCaught'"), [shares](../../lean/GyreHelped/Main.lean "GyreHelped.blameFalseShareCaught'")</sup> The judge there consults the game state instead of the public file and the signed labels and digests, so the model does not capture framing through these or before signing. A message under another challenge counts as silence. No helper takes part in the model, so it makes no claim that an honest helper is never named.

The sketch extends to adaptive corruption without guessing which set is corrupt, a step that has no written proof. Other designs get this in one of two ways: they hide responses under zero-sum masks, which hides the cheater too, or they [bind each share](patterns.md) by a commitment, which forces a guess into their proofs. In this design each share is a fresh random value that needs no mask. A tag binds a share only relative to a key known to the simulator, leaving the simulator able to compute a tag for whatever share it must present.

Without the corresponding rules above, two attacks would recover the key.

In the first, a check on the MAC key is left out. The nonce $`\xi`$ and the key mask are packed into polynomials in two different *layouts*, and each MAC key is dealt twice to match, once in either layout. A corrupt checker may deal $`K`$ in one layout and $`K'`$ in the other. Its tag on $`\psi`$ is then $`K\psi + 8(K' - K)c\mathbf{s}_1`$ plus values it knows: an exact linear equation in the signing key. Six keys let it learn six evaluations of a polynomial in $`\mathbf{s}_1`$ in each attempt. To prevent this, a masked random combination of both layouts is opened before the lock.

In the second, a MAC key may be used in a second batch. A replay of that batch reveals pairs $`(e, Ke)`$, and these allow false sums to be forged in the first.

## Lowering the degree after certificates

The helpers multiply at a degree $`d`$ that cannot fall below the number of corrupt helpers. A product at degree $`d`$ requires $`2d + 1`$ helpers. No assertion by the coordinator can reduce $`d`$; a certificate can.

Consider a request that carries valid certificates of false shares against $`e`$ key holders, with those holders excluded from the helpers. Any honest party can verify the certificates independently. This tells it that $`e`$ fewer helpers can be corrupt, on any network and with no stored state. Accordingly, the next batch may use a degree reduced by $`e`$, apart from the values that involve the key share (a sketch).

Certificates are accepted only if they are made under the batch's own public file and name distinct key holders, and this excludes one against a coordinator. A task names $`d`$ and carries certificates only if the file allows this, and the batch identifier hashes the certificates with $`d`$. When $`\kappa`$ attempts are packed into a polynomial, each party, including signers who are not helpers, checks that $`d \ge f - e + \kappa - 1`$ and that the helpers number at least $`f + d + \kappa`$. The degree never exceeds the file's, $`f + \kappa - 1`$. The judge reads $`d`$ and the helpers from the task that the identifier hashes, and tests this bound and the same count of helpers. Holders retain their evaluation points. The key masks, the values that blind them in the tests and the polynomials used in key loading stay at degree $`f + \kappa - 1`$. Giving up a test on the certificates, the lower bound on $`d`$, the fixed points or the higher degree lets the key be recovered, and with fewer helpers false corrections slip through the check.

The approach is player elimination ([Hirt, Maurer and Przydatek, 2000](https://doi.org/10.1007/3-540-44448-3_12)). There, each fault leads to the removal of a pair containing a cheater and a lower threshold. In this setting it needs no agreement protocol, and no honest party is removed.

When $`N = 2T - 1`$, a batch cannot proceed without every party, and excluding a cheater would halt it. A certificate lets the batch proceed on the remaining parties, with signing tolerating $`f`$ parties that send false values (a sketch).

Certificates of silence must never be used like this. Under bounded delays an honest majority of witnesses can issue them. Used this way, however, they would let a single delayed honest party push $`d`$ below the number of corrupt helpers and expose the key.

## Cost

The opened keys add to the traffic that helped Gyre already sends: the dealing of the signers' random shares $`R_j`$, of keys, pads and tags, the corrections, and a signature on each message.

Groups that have helpers to spare pack several attempts into a single polynomial, which keeps the cost of helped Gyre itself low. Because the public file fixes how many attempts are packed (five at 9 of 25, seventeen at 34 of 100), and $`\kappa`$ packed attempts need $`2(f + \kappa) - 1`$ helpers, a batch at 9 of 25 requires all 25 parties as helpers, and one at 34 of 100 requires 99 of the 100, unless certificates reduce its degree.

If $`N \ge 3f + 1`$, an alternative is *helpers on call*, which is only sketched. Each party holds on to its points. After a complaint about a value that all $`T`$ signers have already sent, the helpers sign their points of that value. The $`T = f + 1`$ correct points determine the polynomial and are already all in the adversary's hands, so signing them tells it nothing new. Signed points of $`2f + 1`$ distinct holders on one polynomial of degree $`f`$, all for one value of one attempt, binding and challenge in one batch, convict the signer of a further point that lies off it. All $`N`$ holders act as helpers, and each value in each attempt, including the key mask, gets a separate polynomial of degree $`f`$ that takes this value at zero. The tags on the key mask are formed under covers that vanish at zero only, and the batch check reads the values at degree $`f`$ under blinds of that degree. Other covers give away a signer's MAC key, and a check without blinds can give the key. A signer obtains the loaded difference from the signed points of $`2f + 1`$ distinct holders, all on one such polynomial. A helper answers only when shown a signed complaint and the signed points of $`T`$ distinct signers, all agreeing on batch, attempt, value, binding and challenge. From an answer under another challenge the key follows, and from one on a value that was not sent, a mask. Here binding the message protects secrecy too, because two points of $`\psi`$ under two challenges, combined with $`f`$ corrupt points, determine the key. The downside is that helpers must be online until the attempts are exhausted, and that a false sum from the coordinator cannot be proved.

## Identifying cheaters in other designs

In other designs, the question of who sent a false value is answered differently.

**The single-scalar test.** *Helped Moulin with certificates* retains Moulin's shared MAC key and has each share bound by the coordinator's key. Some lies of the coordinator leave no certificate, and rounding is a second weak point. In Moulin, rounding adds noise drawn from each party's private coins, and cheaters acting together can shape that noise while each of them appears honest ([Theorem 2](../../proofs/certificates.md#2-what-a-judge-must-read)). As a result, false rounding can spoil attempts without any party being named.

**Without helpers.** With ring-LWE multiplication, each party's upload binds its share with no extra step. Tags computed from the uploads under an encrypted MAC key are summed, and the sum takes the place of the shared MAC. The approach depends on lattice problems at parameters different from ML-DSA's, as well as on ring-LWE.

**Proofs after a failure.** [Unaided Moulin with certificates](../test-hidden/moulin-unaided-named.md) and [Glaze with proofs on demand](../test-hidden/glaze-named.md) bind the share instead of the check, which means they need the cheater's response.

**Local rejection.** In Rime at $`T = 2`$, nonces could be derived from the seeds of key pieces that another holder also possesses, so that holder can prove a refusal false. A certificate ends the key, however, as does a single fault at an honest party. [Rime with forced draws](../test-split/rime-forced.md) allows a signer to prove its own refusal, and this extends to larger groups.

## Limits

- **Silence.** No certificate results from silence. At the end of preprocessing, before the lock, a cheater can send a false value and then withhold its seed. During key loading, it can publish a false difference and then withhold its polynomial.
- **Cloned or reset processes.** A process resumed from copied memory can use an attempt twice or rely on a MAC key that was already opened. Each of these reveals the key.
- **Faults.** An honest party can be convicted by a fault, or by two builds that compute differently. That party then counts among the $`f`$, because its certificate can lower the degree of later batches. During key loading, a corrupt coordinator can forward one wrong value in an honest signer's polynomial. The complaints that result, combined with the corrupt parties' own points and shares, reveal that signer's key share and with it the key. A fault in a helper's test opens one point of an honest share. When no attempts are packed, as at $`N = 2T - 1`$, that opened point and $`f`$ corrupt parties together reveal the key as well. The risk is reduced by retesting each such polynomial and each complaint before sending it, and by verifying one's own signatures. These measures leave uncovered a fault after the tests, a second fault within them, and a persistent fault in code or in a constant shared by a polynomial and its test, or by a helper's test and the judge. They also miss faults in other stored values or in a dealing, as well as a faulty signature that nonetheless verifies.
- **One signer set.** Each batch is bound to a single signer set and a single coordinator. The coordinator can end the batch whenever it chooses. Before signing, it can also leave honest parties owing messages without any party being named.
- **Key transfer.** Resharing with certificates requires $`2T - 1`$ old holders, or $`2f + \kappa`$ when $`\kappa`$ attempts are packed (21 at 9 of 25, 83 at 34 of 100; a sketch). Resharing with only $`T`$ old holders is an unsolved problem. Every pair of parties also shares a long-term pairwise key protecting their messages. Because old pairwise keys decrypt recorded batches, $`f + 1`$ old disks that have kept them reveal the key.

## Related work

Attaching a MAC key to one party's share is the technique of [BDOZ](https://eprint.iacr.org/2010/514). [SPDZ](https://eprint.iacr.org/2011/535) keeps its global key as a private key with its tag on the sum shared among all parties. Helped Gyre with certificates employs both techniques, one at each level.

[Baum et al., 2024](https://eprint.iacr.org/2023/1548), [Cohen et al., 2024](https://eprint.iacr.org/2023/1136) and [Rivinius, 2025](https://eprint.iacr.org/2025/258) open the checker's key after a failed check, over broadcast and with static corruption. [Hong et al., 2019](https://eprint.iacr.org/2018/1108) does the same for two parties. [Li et al., 2026](https://eprint.iacr.org/2026/381) has a single party test signed shares, and that party can itself be named. [TALUS](../published/published-stock.md) targets the same setting, with blame assigned only before the online round.

Player elimination originates with [Hirt, Maurer and Przydatek](https://doi.org/10.1007/3-540-44448-3_12). The two levels of accountability, a proved false statement and an owed message, come from [PeerReview](https://doi.org/10.1145/1294261.1294279).
