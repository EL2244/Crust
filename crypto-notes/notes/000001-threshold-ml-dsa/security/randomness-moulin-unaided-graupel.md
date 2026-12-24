# Randomness failures and copied state in unaided Moulin and Graupel

The question here is how much a bad random source, a copied process, a restored disk, an unequal build or a fault harms the two designs that tolerate $`T - 1`$ corrupt parties with a jointly secret nonce. The events and theorems are taken over from [the general analysis](randomness.md). [Stateless signing](randomness-stateless.md) deals with signing that keeps no state at all.

An honest party affected by one of these events is said to be *hit*. The tables keep three cases apart:

- Case A: $`T - 1`$ signers are corrupt, and the one left over is hit.
- Case B: the coordinator is dishonest, no signer is corrupt, and all signers are hit.
- The third case: the batch contains a *good* signer. This is an honest party whose random string for this batch goes into no other run, past or future, and whose state in the batch is never resumed twice.

For Graupel, the measured attacks work on models of the messages, at its parameters or at some other parameter set. For unaided Moulin, they run with the full parameters, on [a program of plays](../code/calc/security/_moulin_unaided_plays.py) or on the crates. Wherever a link points to [the crate on resets](../code/experiments/resets), the run is on the Rust core of unaided Moulin. Among those runs, the lattice engine is used only by the attack with no message, and the other attacks run the engine in the clear.

## Summary

- **The key falls to one repeat or one copy.** In cases A and B, one repeat of the random string or one copy of the state leaks the key in either design, and no check notices. Two runs are sufficient. Unaided Moulin is the exception when the copy is taken later in preprocessing, after the lie in round 6 and up to the reply to round 10. The attack then needs 11 resumptions (measured: [engine](../code/calc/security/randomness-moulin-unaided-engine.py), [claims](../code/calc/security/randomness-moulin-unaided-claims.py)).
  - FROST reaches the same limit one use later, after three uses of a nonce pair. These designs need two.
  - With a constant source, the two nonces of [RFC 9591](https://www.rfc-editor.org/rfc/rfc9591) come out equal (4.1, 5.1), and two uses then break FROST too. The RFC forbids such a source (7.3).
- **Long-term secrets can leak through a copy.** In cases A and B, both designs suffer a loss with no counterpart in FROST. From the moment the secret is known, the rejection test is silently void for as long as the key lives.
  - For unaided Moulin this secret is the MAC key, which two runs reveal ([measured](../code/calc/security/randomness-moulin-unaided-loading.py)) and which survives a resharing.
  - For Graupel it is a lock secret. In the base form, case A needs four runs to reveal it ([measured](../code/calc/security/randomness-graupel-last-round.py)).
  - Beyond this, in cases A and B a repeated source reveals the key of unaided Moulin during preprocessing, with no message and no approval ([measured](../code/calc/security/randomness-moulin-unaided-engine.py)).
- **A good signer protects the key.** What is proved is a bound on forgery, and so on finding the key. No claim is made that views are independent of the key, and "nothing" in the tables' column for this case reads in this sense. The bound survives copies and repeats if each batch of a key has one good signer and its key generation and resharings meet the terms of Claims 1 and 2, where it pays for a search over clones.<sup>[proof](#one-good-signer)</sup> The result covers the base forms, which have neither disputes nor identifiable abort and, in unaided Moulin, have four online rounds. It assumes that all signers of the batch sign and that the good signer is never corrupted. There is no such guarantee in RFC 9591. To get the protection, unaided Moulin spends one offline round. Graupel spends $`32(T - 1)`$ bytes per session and no round.
- **Hits in a batch add up.** They add up whenever they happen, even long after the batch was used. If the good signer is corrupted later, the protection is gone. In unaided Moulin, pair keys that expire with the batch [address only part of this](../proofs/resets-lift-moulin-unaided.md#7-limits).
- **Key generation is more demanding.** Key generation in Graupel needs a good party among its first $`T`$ parties, known as the *uploaders*.<sup>[measured](../code/calc/security/randomness-graupel-keygen.py)</sup>
- **Blocks.** Moulin in blocks keeps the protection that one good signer gives.

## Terms and coin derivation

A batch starts when the coordinator issues a *task* naming the key and the signers. As replies arrive, each party folds them into a running hash, its *view*; the specification of unaided Moulin names this hash the digest. Two more terms recur, one for a mask and one for a round:

- A *pad* is a mask built from the signers' pairwise-shared PRF keys. For pads to cancel in a sum, all signers must use the same input.
- An *echo* is a round of tags in which the signers confirm that their views are equal.

In both designs a party reads one secret string from its source in each batch. All coins are PRF values on that string under a long-term secret key. The base forms make later coins depend on the session as well.

It follows that a known or biased source causes no damage unless the string repeats or the long-term key is exposed ([Lemma 15](../proofs/resets-compiler.md#1-hedged-draws)). There is [a Lean version](../lean/Graupel/Resets/Once/Main.lean "Graupel.Resets.Once.unrepeated") of this for signing in Graupel on a dealt key, under static corruption and classical queries. With [a durable count](../lean/Graupel/Resets/Once/Main.lean "Graupel.Resets.Once.under_count") in the string, no repeat can be caused by the source alone, but the count is of no help against a restored disk or a copied process. If the long-term key was drawn while the source was weak, the party has been corrupt from the start. In unaided Moulin at 2 of 3, one cheater and a 12-bit seed are enough to get the key.<sup>[measured](../code/calc/security/randomness-moulin-unaided-stores.py)</sup>

The PRF inputs are subject to a rule: *the masked value must be a function of the input of the pad or one-time stream that masks it.* Under this rule a repeat reproduces the full message, and no difference comes to light. If an honest coordinator included a fresh string in the task, no repeat of a source could do harm, but that string would be no defence against a copy.

A variant of Graupel illustrates the need for labels on the inputs. The variant hashes the long-term key with each read of the source, adding no counter or label. If the source is stuck, the opener that a party publishes for the joint coin unlocks each of its draws. Unlock strings built from the openers laid bare 7 of 7 rejected responses.<sup>[measured](../code/calc/security/attacks-graupel-steps.py)</sup>

## Unaided Moulin

A batch proceeds in three stages.

1. *Preprocessing* runs the [engine](../specs/moulin-unaided-engine.md), an MPC whose inputs are all fresh. Its parts are an upload of ring-LWE samples (round 1), a *key step* (round 2), products (round 3), a *program* of masked openings and a *final check*.
2. *Loading* opens the key with its masks subtracted, and checks that value under a long-term MAC key $`\chi`$.
3. Four online rounds open these, in sequence:
   - $`\mathbf{w}`$;
   - a masked scalar $`v`$ whose value decides rejection;
   - a MAC check masked by $`\phi`$;
   - $`\mathbf{z}`$, hidden by a *cover*: a mask that does not cancel unless all replies were correct and the test accepts.

The table below sets out the effect of each event in the three cases, and compares it with FROST.

| Step and event | A | B | One good signer | Beside FROST |
|-|-|-|-|-|
| Preprocessing: the string repeats, or a copy before the reply to round 1 | The key from two runs, with no message. After a repeat the others replay their values of round 0, so the session returns. In one run a false reply to round 1 reveals the party's ring-LWE secret and so its masks. In the other it sends its key share less these masks, which gives the key after a repeat and after a copy ([measured](../code/calc/security/randomness-moulin-unaided-engine.py), [on the core](../code/experiments/resets)). Later copies fall to other false replies up to the reply to round 10: one resumption on a false opening in round 4 or 6, and 11 on false range bits in round 10, which move the claims of the final check (measured: [engine](../code/calc/security/randomness-moulin-unaided-engine.py), [claims](../code/calc/security/randomness-moulin-unaided-claims.py)). A copy after that reply moves no claim, and counts as a copy after the final check | the coordinator gets the key with nobody corrupt, if all strings repeat: pads cancel on a common false reply ([measured](../code/calc/security/randomness-moulin-unaided-engine.py)). An outsider forges from two signatures if the whole batch repeats, and not if one signer draws anew ([measured](../code/experiments/resets)) | nothing: the key step and the program's openings are padded on the digest, and the products and the final check follow echoes. The moves above show 0 of 16,384 coefficients of the hit party's secret, all of which show with no pad on the key step, and 0 of 2,943 masks, all of which show with no pads on the program; the copy on false range bits stops at the echo (measured: [engine](../code/calc/security/randomness-moulin-unaided-engine.py), [stores](../code/calc/security/randomness-moulin-unaided-stores.py), [claims](../code/calc/security/randomness-moulin-unaided-claims.py)) | worse: no approval is needed |
| Loading: a copy after the final check | The long-term MAC key $`\chi`$, with no message. The check weighs each loaded value and its tag by a one-time key $`\Delta`$. A tag shifted by $`\varepsilon`$ opens $`-\Delta\varepsilon`$, a value shifted by $`\varepsilon`$ opens $`\Delta\chi\varepsilon`$, and the quotient gives $`\chi`$ ([measured](../code/calc/security/randomness-moulin-unaided-loading.py) in cases A and B). Later batches with no event then load a false autocorrelation of the key, which the rejection test reads, and accept 96% of attempts whatever the nonce and challenge: 122 of 128 on messages, against 77 on a true load, and 0.961 when drawn in the clear. A false value planted in one resharing stays in the new shares, and 28 of 32 attempts then pass under an honest coordinator ([measured](../code/calc/security/randomness-moulin-unaided-loading.py)). By least squares about $`2^{28}`$ attempts give $`\mathbf{s}_2`$, and so the key; a load that puts the top of the window at the least noise accepts 14% of attempts and takes about $`2^{25.4}`$ (measured, scaled: [load](../code/calc/security/randomness-moulin-unaided-loading.py), [14%](../code/calc/security/attacks-moulin-rejected-responses.py), [forgeries](../code/calc/security/attacks-moulin-bent-test.py)) | the coordinator, in the same way | nothing: the copy is refused | worse: lasting and unseen |
| Ready batch or online rounds: a copy | The key from two branches, with no pass needed ([measured](../code/calc/security/randomness-moulin-unaided-copy.py)). Branch 2 gets a false $`\mathbf{w}`$ and so another $`c`$. A cover reads only the reply to round 3, so the reply of branch 1 gives the same cover in both branches. If branch 1 passed, this reply is $`-\phi`$ and both responses open: key and forgery in 19 of 19 such attempts, at 3 and at 17 signers. If it was rejected, nothing opens, and the difference of the last sums, centred modulo $`P`$, gives the key in 13 of 13. One approval serves both if the copy follows the approval; a copy of the ready batch needs a second one ([measured](../code/calc/security/randomness-moulin-unaided-copy.py), [on the core](../code/experiments/resets)). Another route: $`v`$ under one mask and 384 challenges give the products of nonce and key, and of the key with itself but for one coefficient: 383 of 383 values in cases A and B, on one approval (measured: [plays](../code/calc/security/_moulin_unaided_plays.py), [load](../code/calc/security/randomness-moulin-unaided-loading.py)) | the coordinator, in the same way: the key in 8 of 8 attempts, passed or not. An outsider from two messages: 15 of 32 attempts signed both messages, and all 15 pairs gave the key (measured at 3 signers: [copy](../code/calc/security/randomness-moulin-unaided-copy.py), [on the core](../code/experiments/resets)) | nothing on the key: all four rounds are padded on the digest with the message ([proof](../proofs/resets-moulin-unaided.md)). In the play this move gives no key, and the pad of round 4 hides the copied signer's piece: 0 of 1,280 places show, against all 1,280 in a variant whose pads read no reply ([measured](../code/calc/security/randomness-moulin-unaided-copy.py)). With 46 chosen versions of a stored share, in 47 restarts, the hit party's padded pieces of that batch can show ([measured](../code/experiments/resets)); each further challenge takes 23 versions more ([proof](../proofs/resets-moulin-unaided.md)) | two uses, against three |
| Key generation, resharing: a repeat or a copy | the reshared key, as in the first row, and the new key if each honest party is hit, since all $`N`$ parties compute in key generation ([measured](../code/calc/security/randomness-moulin-unaided-engine.py) at 3 of 3, after a copy and after a repeat in a retry) | same | nothing, with a good old signer. No claim is made that the key is usable: a hit receiver can store a share that spoils signing, a marked share with a chosen shift modulo $`q`$ or $`P`$ ([measured](../code/calc/security/randomness-moulin-unaided-stores.py)) | same kind as a key generation for FROST |
| Restored disk | Signing keeps nothing on disk. Old shares sign again, so erasure is undone: at 2 of 3, two restored disks sign, and one does not. A restore from before the share was stored can give a committee a second key that signs (measured on a model of the disk: [stores](../code/calc/security/randomness-moulin-unaided-stores.py)) | same | same | same |
| Unequal build | anything, up to the key: a Lagrange weight one too large gives the key from one accepted attempt, at 3 of 6 ([measured](../code/calc/security/randomness-moulin-unaided-builds.py)) | abort or noise where builds disagree on a Lagrange weight, $`\mathbf{A}`$, the weights of the conversion, the vectors of toss 4 or the challenge (played: abort on a Lagrange weight, on $`\mathbf{A}`$, on the weights of the conversion and on the vectors of toss 4, these also beside $`T' - 1`$ cheaters; noise on the challenge); a shared flaw can pass, and shows a share under noise of deviation about 71,000 (measured: [builds](../code/calc/security/randomness-moulin-unaided-builds.py), [toss vectors](../code/calc/security/randomness-moulin-unaided-toss-vectors.py)) | abort or noise for these values, beside one true build | more values to agree on |
| One fault | a lost nonce term or a lost mask gives the key; a lost nonce at all signers gives it to the coordinator; beside a good signer neither does ([measured](../code/calc/security/attacks-moulin-unaided-online.py)) | if no signer spends an attempt, an outsider reads the key from two signatures; if all lose the nonce term, the coordinator reads it from one response ([measured](../code/calc/security/attacks-moulin-unaided-online.py)) | no gain in forgery from faults in a batch or at an old party of a resharing, if they leave a small part of the code, the guard, right and unread, and the good signer is steady in the theorem's sense, has no fault in that session and is never corrupted ([proof](../proofs/moulin-unaided-faults.md#2-the-theorem)). Beside $`T - 1`$ corrupt signers, faults in the guard, such as on a Lagrange weight, a digest, the own nonce or its test, or a pad of loading, can give the key, and no check stops them; several of these cases take more than one fault ([computed](../proofs/moulin-unaided-faults.md#5-what-each-duty-of-the-guard-is-for)) | same in kind, on a larger surface |

Forms other than the specified one raise two more issues.

**Redrawn dither.** Each party adds Gaussian noise, the *dither*, to its share of the nonce. A copy that redraws the dither combines the same nonce with many dithers. One run obtained 12 challenges on one nonce from 12 copies, under noise of standard deviation 1,790.<sup>[measured](../code/calc/security/randomness-moulin-unaided-builds.py)</sup> Because the mask of $`v`$ repeats along with the nonce, differences of $`v`$ are exact equations in the product of nonce and key, and the revealed responses can be solved for the nonces. In case A the key follows from 130 to 190 copies of a batch of 32, and with 17 honest signers from 150 to 220 (five runs each, on a model of the noise).<sup>[measured](../code/calc/moulin/least_squares.py)</sup>

Averaging alone, over the one repeated nonce, also succeeds as an attack, with around half of all attempts passing.<sup>[computed](../code/calc/moulin/least_squares.py)</sup>

- Elimination on the 1,290 most reliable values of $`\mathbf{s}_2`$ succeeds within $`2^{21}`$ passing copies in case A, or $`2^{25}`$ with 17 honest signers.
- Correct rounding of all of $`\mathbf{s}_2`$ calls for $`2^{22}`$ and $`2^{26}`$ respectively.

The case A runs used the full parameter sizes.

**No hash of derived values.** Leaving out this hash causes two failures.<sup>[measured](../code/calc/security/randomness-moulin-unaided-builds.py)</sup>

- Each accepted attempt with a wrong Lagrange weight leaks a share, masked by noise of standard deviation around 71,000.
- When $`T'`$ new parties derive different weights for the share conversion, each failed resharing reveals up to 21 exact equations in $`\mathbf{s}_1`$. After 61 failed resharings the key can be computed, with nobody corrupt.

## Graupel

From a public table, each party evaluates the nonce under FHE, then commits to its share of $`\mathbf{w}`$. Three rounds of signing follow:

1. R1 opens $`\mathbf{w}`$.
2. R2 opens a masked scalar $`v`$, and the coordinator sends it back as $`v'`$.
3. R3 has each party send its share of $`\mathbf{z}`$ behind a mask derived from an *unlock string*.

The unlock strings travel under the *lock*, each string on coordinates reserved for it. The lock is a sum of terms $`\mathbf{B}_j\mathbf{g}_j`$, formed from hashed matrices and five long-term *lock secrets*. It vanishes only when $`v' = v`$ and the test accepts. In any other case it is an LWE sample modulo 769.

For each event, the table below lists its effect in the three cases, and compares it with FROST.

| Step and event | A | B | One good signer | Beside FROST |
|-|-|-|-|-|
| The string repeats, or a copy after the share of $`\mathbf{w}`$ is fixed | The key from two passes on one nonce. After a first pass a second challenge passes with chance 0.97 (680 of 699 first passes) at the specified parameters, since the noise and mask of the rejection test are the same ([measured](../code/calc/security/randomness-graupel-stateless.py)). One approved message suffices if the copy precedes the reply that sums $`\mathbf{w}`$: copies taken after the commitment to the share of $`\mathbf{w}`$, before the reply that sums it, gave $`\mathbf{s}_1`$ and a forgery on 4 of 4 attempts that opened twice, on one approved message (measured at 3 of 3, with an ideal evaluation: [script](../code/calc/security/randomness-graupel-stateless.py)) | the coordinator, as in A; an outsider from two signatures on one attempt, trying the offsets of the pick, in 5 of 5 pairs (measured: [script](../code/calc/security/randomness-graupel-stateless.py), [on the crate](../code/experiments/resets)) | nothing in the base form: $`\mathbf{w}`$ opens on one agreed view, and later rounds are padded ([proof](../proofs/resets-graupel.md)). On the crate a copy beside one good signer answers under new pads and no signature combines, and a new string at one signer gives new nonces (measured: [crate](../code/experiments/resets), [script](../code/calc/security/randomness-graupel-stateless.py)). | two uses, against three |
| One noise vector of the lock on two rejected attempts | The difference keeps only a rounding of under one unit in 2,048. At 17 signers, 16 of them corrupt, one pair of attempts gives 1,376 equations mod 769 on the 960 values of the lock secret that guards the accept bit. By the count of places in [the specification](../specs/graupel.md) one pair suffices from 13 signers on, and at three signers 9 pairs of attempts from two batches served. A pair serves also when only one of its attempts is rejected. From then on each rejected response opens: 8 of 8 rejected responses of two later batches opened to the coordinator alone, and none under another secret ([measured](../code/calc/security/randomness-graupel-lock.py)). About $`2^{26}`$ attempts give the key by least squares on the opened responses when all of $`\mathbf{t}`$ is known, and $`2^{27}`$ from the public key alone (measured at three signers, $`2^{25.5}`$ and $`2^{26.5}`$: [script](../code/calc/security/attacks-graupel-rejected.py), [output](../code/calc/security/_graupel-rejected-long.txt)). The base form draws this noise on the view, so this repeat cannot occur there. A form that draws it ahead, on the task, meets it when a string repeats under a replayed task: on a model, 1,462 equations at 17 signers, since the unlock string repeats too, or 1,266 under another shuffle ([measured](../code/calc/security/randomness-graupel-lock.py)). For copies see the next row | nothing, unless the unlock strings repeat too. With the noise alone repeated, the honest strings leave an error of 2.6 to 3.7 steps mod 769 (at 2, 3 and 17 signers), above the 1.5 of the lock's premise, and the play fails. In a variant that draws noise and strings on the coin key alone, so that both repeat on all attempts, $`\mathbf{g}_4`$ falls at 2 to 7 signers (21 to 27 shut and about 30 open attempts) and, within 35 eliminations, in one run at 8, and the search fails at 10 and 17, where the signers' roundings leave 0.35 and 0.47 steps ([measured](../code/calc/security/randomness-graupel-lock-noise.py)) | nothing in signing: where noise and strings repeat at two of three signers, beside one good signer, an error of 1.6 steps mod 769 is left and the search fails ([measured](../code/calc/security/randomness-graupel-lock-noise.py)) | worse: lasting and unseen |
| A copy before the last round R3, resumed under other values of $`v'`$ | A lock secret: all 960 values of $`\mathbf{g}_0`$ from four runs of R3 at 17 signers in the base form. A false top digit of $`v'`$ then opens later rejected attempts: 7 of 7 were read (measured on messages at the specified sizes, with an ideal evaluation: [script](../code/calc/security/randomness-graupel-last-round.py)). | the coordinator: all of $`\mathbf{g}_0`$ from 20 runs of R3 by all 17 signers of the base form, and also from 24, 28 and 32, while 16 runs miss a few values ([measured](../code/calc/security/randomness-graupel-last-round.py)) | Base form: nothing, since R3 is padded on the view; the same four runs beside one good signer give nothing ([measured](../code/calc/security/randomness-graupel-last-round.py)). | worse: lasting and unseen |
| Smudging noise on $`v`$ or $`\mathbf{z}`$ repeats or is averaged | nothing usable: in the base form the rounding that remains hides the ciphertext's error, except with chance $`2^{-55}`$ a value (sketch; the error is [computed](../code/calc/graupel/proof-numbers.py)) | same | nothing | no such step |
| An unlock string repeats (not in the base form, which draws it on the view) | rejected responses open while it repeats, once an accepted attempt has revealed it: 8 of 8 were read, and none beside a party under all rules ([measured](../code/calc/security/attacks-graupel-steps.py)) | same | the good party's string hides the sum | no such step |
| Key generation: a copy of an uploader | key. Round 24 follows no echo and sends $`[\mathbf{A} \mid \mathbf{I}]\mathbf{a}^{(j)}`$ with no error, so the true coin for $`\mathbf{A}`$ and one false coin give the uploader's mask $`\mathbf{a}^{(j)}`$ on $`\mathbf{s}`$ ([measured](../code/calc/security/randomness-graupel-keygen.py), also on the crate) | key, in the same way ([measured](../code/calc/security/randomness-graupel-keygen.py)) | Key if all honest uploaders are copied and the good party is not one of them, by the same route ([measured](../code/calc/security/randomness-graupel-keygen.py)): $`\mathbf{s}_1`$ in 3 of 3 plays, with an ideal engine at small sizes ([measured](../code/calc/variants/graupel_echoes_inputs.py)) | worse: more lasting secrets |
| A weak seed, lock secret or FHE key from key generation | lasts for the key's life. A known seed gives $`\mathbf{s}`$ and a forgery from 2,968 opened values of $`v`$ (53 batches of eight blocks, no response needed); a known opening key gives a forgery from the table; a known lock secret opens rejected responses (measured for wholly known secrets: [seed](../code/calc/security/randomness-graupel-weak-seed.py), [cascade](../code/calc/security/attacks-graupel-cascade.py)) | same | same | worse |
| Restored disk | nothing in signing while no batch is written to disk, a duty that no check enforces; old shares return | same | same | same |
| Unequal build, fault | a dropped term of the lock opens rejected responses, which give the key after $`2^{25}`$ to $`2^{26}`$ attempts (measured, scaled: [steps](../code/calc/security/attacks-graupel-steps.py), [rejected](../code/calc/security/attacks-graupel-rejected.py)); a cleared mark that an attempt is used gives the key only if the opener of the attempt is still held ([cascade](../code/calc/security/attacks-graupel-cascade.py), [mark alone](../code/experiments/attacks-graupel/variants/mark-alone.toml), [mark and wipes](../code/experiments/attacks-graupel/variants/mark-and-wipes.toml)) | same | Pads hash the ciphertexts, so signers that hold different ciphertexts open nothing. No pad hashes the Lagrange weights or the lock's matrices. With nobody corrupt a wrong weight signs nothing and reveals noisy samples on the share; beside $`T - 1`$ shares and a second honest signer it can give the key, when the numbers of the two honest signers give a factor with denominator 3 (measured, scaled: [weight](../code/calc/security/attacks-graupel-weight.py)). Two honest builds that read $`\mathbf{B}_j`$ in another order give the key away in about 3,100 attempts at 38 or more signers (measured, scaled: [matrices](../code/calc/security/attacks-graupel-matrices.py); [duties](../specs/graupel.md#13-duties-that-no-check-enforces)) | same in kind |

**Redrawing the dither.** If the dither were redrawn after a copy, 108 copies of a batch would suffice to recover the key through the repeated mask of $`v`$. Averaging, with no further step, recovers $`\mathbf{s}_2`$ from $`2^{20}`$ passes on one nonce in case A, and from $`2^{24}`$ with 17 honest signers, scaled. Requiring every value to round correctly raises these to $`2^{21}`$ and $`2^{25}`$ (measurements: [redraws](../code/calc/security/randomness-graupel-redraw.py), [least squares](../code/calc/security/attacks-graupel-rejected.py)).

**Errors in key generation.** Errors from an uploader, unlike the dither, do get redrawn. Because they are a function of the digest after round 23, a copy resumed with the same coin on a different reply draws them a second time over the same masks. No more than 1,500 redraws are needed to average them out and obtain the opening key (three runs used between 1,400 and 1,500). With 6 components, elimination on the most reliable values needed 500 redraws. It was not run at 60 components, but the values it would use were all correct after 500 to 700.<sup>[measured](../code/calc/security/randomness-graupel-keygen.py)</sup>

### The lock under copies

In cases A and B, fresh noise does not protect the base form against a copy that answers R3 several times. Lock secrets fall to two attacks.

**Recurring matrices.** No lock matrix hashes more than one base-769 digit of $`v'`$, so identical matrices appear in several runs. In case A the first attack proceeds in four steps:

1. Choose four values of $`v'`$ whose digits 0 and 1 are correct.
2. Pair each of two nearby choices of digit 2 with each of two choices of digit 3.
3. Compute the double difference of the four sums. Everything in it cancels except a known multiple of $`(\mathbf{B}_0 - \mathbf{B}_0')\mathbf{g}_0/769^2`$.
4. The multiple is too small to wrap, so least squares on it recovers all 960 values of the lock secret $`\mathbf{g}_0`$.<sup>[measured](../code/calc/security/randomness-graupel-last-round.py)</sup>

If the matrices hashed all of $`v'`$, this recovery would fail, but the second attack would still extract $`\mathbf{g}_4`$ from 64 averaged resumptions.<sup>[measured](../code/calc/security/randomness-graupel-last-round.py)</sup> That change would also raise the number of samples in the lock's LWE instance by a factor of up to $`2^{29}`$.<sup>[sketch](../proofs/graupel-variants.md#the-lock-fails-open)</sup>

**Averaging.** The lock noise is derived from the complete view, which means that changing another attempt's $`v'`$ redraws the noise over the same value. In case A, with messages at 17 of 17, the lock secret $`\mathbf{g}_4`$, which guards the accept bit, was recovered from 64 resumptions in 4 of 4 batches. With 56 resumptions it was recovered in 2 of those batches, and with 48 in 1.<sup>[measured](../code/calc/security/randomness-graupel-last-round.py)</sup>

These results impose on noise the converse of the rule on PRF inputs: *a given value must always be masked by the same noise.* Noise derived from the attempt and that attempt's $`v'`$ defeats this recovery. It does not stop the other attack: eight crossed answers recover $`\mathbf{g}_0`$ and $`\mathbf{g}_1`$, after which 64 values of digit 2 on the rejected attempt extract $`\mathbf{g}_4`$.<sup>[measured](../code/calc/security/randomness-graupel-last-round.py)</sup> Each change blocks one of the two attacks and leaves the other working. Made together, the two changes defeat both.

### Two records under one name

When $`N \gt T`$, some dealt points reach their receiver as private parts, outside the view, and this opens the door to an attack:

1. A copy of the receiver is resumed on points shifted by a chosen amount, and this copy stores a shifted share under its true name.
2. If the coin key is the same for both records, a repeated string sends the two shares under identical pads and noise.
3. Because rounding is a step function of the shifted value, bisection locates the step.

In a model with the ring lowered to degree 256, the attack extracted $`\mathbf{s}_1`$ in 144 resumptions, with a good uploader and a good signer present.<sup>[measured](../code/calc/security/randomness-graupel-records.py)</sup> The coin key therefore hashes the stored record.

### Disputes

[The extension that identifies cheaters](../ideas/test-hidden/graupel-cheaters.md) fixes its noise and unlock strings before the view. A copy taken before R3 therefore uses them twice and leaks, also beside a good signer. The argument for Claim 1 below fails for this form, and a restored process must drop its batches.

The proof in a dispute commits in a hash tree to rows that hold the party's share, under pads, and opens a few columns. If a copy answers the last step again under new coins, or if the key of the row pads repeats, further columns open until they give a lasting share to the coordinator alone, and such shares add up over parties. As in resettable zero knowledge ([Canetti et al., 2000](https://eprint.iacr.org/1999/022)), the coordinator therefore commits to its coins first, and the rule on PRF inputs is applied to trees: *the input of a row pad fixes the columns that open.* A tree that predates the view opens on columns from the committed coin alone, since columns that also hash the view change with a false $`v'`$. Every later tree takes its keys on all that picks its columns.<sup>sketch</sup>

## One good signer

### Claim 1: Graupel, base form

**Claim 1** (Graupel, base form). Assume that:

- coin derivation is as above;
- pads hash the view and the full ciphertext;
- each party sends the opener of its commitment to its share of $`\mathbf{w}`$ under a mask, and the mask comes off only after every other signer has sent its part of the mask's key on the same view, and the message is part of that view;
- sessions require all the signers of their batch;
- the dealer draws the keys from a sound source, and all processes of one party run one program;
- corruption is static.

Then, if each batch includes a good signer, the static bound holds with unchanged terms, its caps being counted over distinct steps. The adversary may choose at any time which parties to hit, and the result stands.<sup>[proof](../proofs/resets-graupel.md)</sup>

Extensions of the claim:

- **Key generation and resharing.** If each place draws its keys from a sound source, key generation falls under the claim at a factor $`T`$ when one uploader is good, and resharing falls under it when one new party is good. In both, the PRF term counts over more keys. Alongside $`T - 1`$ cheaters, a search of $`t`$ calls across $`m`$ clones can find the signing key with probability about $`mt2^{-256}`$. [64-byte keys](../proofs/graupel-long-keys.md), which the specification does not include, leave an adversary only the search over ciphertexts to one ML-KEM key.<sup>[proof](../proofs/graupel-long-keys.md#3-the-theorem)</sup> A cloned party can store a false share undetected.<sup>[proof](../proofs/resets-graupel.md#6-key-generation)</sup>
- **Quantum queries.** The claim holds at a loss of 2 bits on all small terms except the PRF's.
- **Adaptive corruption.** If the PRF is modelled as a random oracle and the good party is never corrupted, the claim holds at the bounds of the adaptive proofs.
- **No dealer.** The terms for 32-byte keys increase with the numbers of records, keys and places.<sup>[proof](../proofs/resets-lift-graupel.md)</sup>

*Proof sketch.* We replace each coin key by a random function. A *node* is a triple of party, string and transcript. We cache each node's message and count nodes in the caps.

1. The session identifier hashes the commitment to the coin opener, which fixes the string. The coin key names the stored record. Each pad input thus carries one value per party.
2. After checking its own entry in each list, the good signer $`g`$ sends once per step. The inputs on which all honest signers send then form one chain above each task and list. A padded step not on the chain is uniform, and the lemmas on pads, smudging and the lock apply without change.
3. A list of coin commitments that $`g`$ holds was fixed before $`g`$ opened its own, and so the batch's joint coin is fresh. The proof programs the coin only for a list with an entry not yet opened.
4. Since the openers are masked, $`\mathbf{w}`$ opens on a single agreed view, and the challenge is programmed there. Off the chain, a party's test of openers against commitments refuses unless an opener (384 bits) or the key of its mask (256 bits) is guessed before the agreed opening. After that opening the test reads public values only.
5. Nothing in the steps depends on which party $`g`$ is, so late hits add no factor.

The proof does not go through if the openers are unmasked, though we know of no attack. The trouble arises when two honest signers open on two approved messages: the adversary sees $`\mathbf{w}`$ and both challenges and then copies one signer to complete the view of the other. A simulator can program only one challenge. In a batch with spare signers, any two allowed signer sets must overlap in a good signer.

### Claim 2: unaided Moulin, as specified

**Claim 2** (unaided Moulin, as specified). The hypotheses are:

- corruption is static;
- parties draw their ML-KEM keys and coin secrets from a sound source;
- in every session of a key's history, $`S`$ includes a good signer.

All the new parties of a resharing may be hit. Under these conditions the static bound survives copies, restarts and an arbitrary source for the strings of a batch, if it is adjusted in three ways:<sup>[proof](../proofs/resets-moulin-unaided.md)</sup>

- the soundness term of the engine and the term for a false MAC check each pick up a factor no larger than $`\lvert S\rvert`$;
- the PRF term covers more keys;
- small extra terms are added, subject to a cap of $`2^{72}`$ steps across all processes.

The PRF loss is genuine. When $`T - 1`$ receivers are corrupt, a search over clones after round 1 of a resharing or key generation wins with probability as high as $`2^{-4.7}`$ at the caps. Adding either of two rules that lie outside the specification eliminates this gain and reduces the attack to a search on the seeds of ML-KEM ciphertexts.<sup>[proof](../proofs/moulin-unaided-origins.md#1-the-attack)</sup>

*Proof sketch.* Three steps make up the argument:

1. A good signer sends each round one time only. This means that in a given round a pad cancels on one input at most, and an echo from the signers passes its test on one digest at most. The pads given to the adversary in the static proof now remain secret up to the moment they cancel.
2. At a good party whose identity is not known in advance, random tosses and MAC checks are fresh. That explains the factor $`\lvert S\rvert`$.
3. A copy of a party may disclose the padded pieces of nonce and response that it holds. To cover this, the secret parts are held by a virtual party after the final check, the same arrangement as in the adaptive proof.

**Weaker variants.** The measurements include two variants that stray from the specification, and in neither is a key lost.

- **Program without pads.** Under this variant, a replay discloses the hit party's values in that batch. One resumption exposed all 2,943 of the party's masks on the key. Its share remained hidden, and the key was not recovered.<sup>[measured](../code/calc/security/randomness-moulin-unaided-stores.py)</sup> No route from there to the key is known to us, but these pads are used in the proof.
- **Commitment coins derived solely from the digest.** In this variant, a false private value moves the check share under one pad. It is revealed early after 4 resumptions on average, or after 8 when shifts are random.<sup>[measured](../code/calc/security/randomness-moulin-unaided-commitment.py)</sup> This variant does not lose a key either, because the share is padded separately.

**Cost.** The overhead of Claim 2 is one offline round, 64 bytes, and pads on 3.4 MB for each batch of 32. These pads consume 4.0 MB of PRF output for every other signer, which comes to 64 MB when $`T = 17`$ and 266 MB when $`T = 67`$.<sup>[computed](../code/calc/security/randomness-moulin-unaided-pads.py)</sup> Pads that this proof has in common with the adaptive one need another 9 MB and 38 MB.

### Limits of one good signer

**Delayed lists.** With no time in a task, the coordinator can assemble its list late. It may stall two live copies of one party after their first message, wait for another party to be hit, and list the two together in one batch. A ready batch also gathers copies over its lifetime. Including an epoch in the task and discarding batches when the epoch ends bounds this, if copies cannot set the clock back.

**Corrupting the good signer later.** Assume $`g`$ is the last honest peer of a copied party $`i`$ and is corrupted later.

- Under unaided Moulin, the long-term pair keys held by $`g`$ strip the pads from recorded round-4 messages of $`i`$. Where there is a single reply to round 3, the share of the cover does not change. From two messages under challenges $`c \ne c'`$ one obtains $`(c - c')\mathbf{s}_1^{(i)}`$, and the other signers' disks complete the recovery of the key.<sup>[proof, measured](../proofs/resets-lift-moulin-unaided.md#6-the-corollaries-and-a-later-fall)</sup>
- For Graupel, the lock secret $`\mathbf{g}_0`$ follows from four recorded answers to R3, and the key from 78 answers in addition to the true one (measured on messages of the specified sizes, with an ideal evaluation: [script](../code/calc/security/adaptive-graupel-later-falls.py)).

### Unequal builds

Let the view absorb a hash of every public value that a party derives and later uses in conjunction with a secret. The values in question are:

- the challenge and the offset;
- all Lagrange weights and the weights of a resharing;
- multipliers, tables and $`\mathbf{A}`$;
- the outcome of every public check.

Pads and echoes then fail wherever the builds of two parties differ. Hence no key is revealed when a good signer runs a correct build, because a step opens only on values that this signer has derived and hashed, as in [Corollary 22 on the compiler](../proofs/resets-compiler.md#4-what-else-a-node-may-hash).<sup>sketch</sup> A list sent without a pad must follow such an echo unless it reads only fresh masks, and in that case the echo has to come before those masks touch a long-term secret. Resharing in unaided Moulin follows the second option for the vectors of toss 4. If the session has both a new party with different vectors and cheaters that fit their lists, the old parties break off at the last echo of the final check, before the loading (measured with a [script](../code/calc/security/randomness-moulin-unaided-toss-vectors.py) and [on the crate](../code/moulin/unaided/src/binding/tests.rs)).

Three kinds of fault get no protection from this ([Corollary 3](randomness.md#4-compiler)):

- faulty code on the secret side;
- a value whose hash is correct but whose use is not;
- a flaw present in all honest signers.

### Limits that no hedging removes

In cases A and B the nonce held by the honest side was fixed prior to the challenge, and the adversary is in a position to change the challenge ([Limits A and C](randomness.md#5-limits-without-a-good-party)). Binding factors over several nonce parts would entail several openings of $`\mathbf{w}`$ and new masks and MAC keys on every use, and a leak already appears with two uses (Limit B). Clocks and boot identifiers included in the string stop common repeats from happening, but they prove nothing.

## Block sessions

Claim 2 goes through for [one block per session](../ideas/test-hidden/block-sessions.md) with no step altered, on the large ring and, when all hosts take [one order of bytes](../proofs/moulin-engine-modules-bytes.md#4-the-theorem), on modules of rank 64. It holds in two other settings besides:

- against quantum queries;
- under adaptive corruption, at the bounds of the adaptive proofs and treating the PRF as a random oracle, provided the good signer is never corrupted.

The cap on blocks is then measured in lists of commitments, and sessions do not enter the count. If the set contains a cheater, a coordinator can show every honest signer a different list and resume copies on the one whose coin it prefers.

Two duties now apply:<sup>[proof](../proofs/block-sessions-lifts.md#4-copies-restarts-and-repeated-sources)</sup>

1. Every build picks a session's constants from the committee's byte and the kind of session, with no other input. On the ring, the code gives no caller a choice of the constants used in key generation or resharing.
2. Tables are held in memory only, with none on a disk, and no snapshot from a controlled machine may lend its tables to another place, because one matrix of zeros lays the key bare (measured on a toy with an ideal engine, 2 of 2: [script](../code/calc/variants/block_lifts_inputs.py)). On the engine's messages, a matrix of zeros used as $`k_a`$ of the joint key or as $`V'`$ of the second escrow makes $`sk`$ known, and from $`sk`$ every phase and the key follow. Each choice did so in 2 of 2 runs, and in no run under the rule ([measured](../code/calc/variants/block_engine_key.py)).

The step on the coin is the only part that Lean checks, over ideal commitments, with the lemma on paths and the chain built into the model and with no copy played.<sup>[Lean](../lean/Block/Lists/Main.lean#L5 "BlockLists.Main.counted")</sup>

A number of limits persist:

- In case A the key is still lost after one repeat or copy.
- Hits accumulate over a block's lifetime, which at a given signing rate is 7.4 times that of a batch of 32.
- A hit can bring to light the signer's own parts of all 238 nonces.
- Under copies the claims on true shares behind a key file fail. The other claims on key files, and copies beside second committees, are open problems.

In the same file, Claim 2 is extended to batches on the engine over modules. [Another](../proofs/moulin-key-sets.md#2-the-theorems) takes it to key sets 1 to 3, on the ring and on modules.

### A lasting engine key

[Moulin on a long-term preprocessing key](../ideas/test-hidden/moulin-lasting.md#limits) loses the protection of Claim 2 under copies, restored disks and repeats in a set-up. The secrets of its store outlast the session, so what such an event shows of one party, also beside a good signer, serves the cheaters in a later session where this party is the only honest signer. For repeats in sessions beside a good signer the question is open.

### A chain of keys

Graupel on a chain of keys is a sketch. For dealerless key generation of this form, the case of copies has not been settled.

## Requirements in the specifications

[Unaided Moulin](../specs/moulin-unaided.md) specifies:

- the round of session nonces;
- the derived coins;
- the pads applied to the key step and to the program;
- [hashes](../code/moulin/unaided/src/binding.rs) covering the Lagrange weights, the conversion weights in use, the vectors from toss 4 that test dealt shares, and the index of the chosen offset;
- the hash $`\tilde{c}`$ underlying the challenge;
- a stored hash that checks $`\mathbf{A}`$ but misses a program that was wrong from the start.

If these vectors are not hashed, one new party running another build makes six equations in the key visible at each resharing, when joined by $`T' - 1`$ corrupt new parties and when $`N' \le 2T' - 2`$. With 3 of 4, all six equations were exact, and the key came out after 983 runs on an ideal engine ([measured](../code/calc/security/randomness-moulin-unaided-toss-vectors.py)). Without hashing the conversion weights in use, 61 runs were enough to obtain it (also [measured](../code/calc/security/randomness-moulin-unaided-builds.py)).

The coins used to commit to a check share are drawn under the party's coin key on the current digest and the committed value. The specification leaves the long-term MAC key in place, and its pair keys last for the lifetime of the committee.

[Graupel](../specs/graupel.md) uses the derived coins, the mask on the openers of $`\mathbf{w}`$, pads and noise keyed by view and ciphertext, and sessions that need all signers of the batch. The deployment is responsible for hashing derived public values into the views.

[Key generation](../specs/graupel-keygen.md) follows the same rule for its coins. Round 24's uploads and round 26's projections are sent with no pad, and no echo comes before them (measured for both rounds, with the echoes as a control: [script](../code/calc/security/randomness-graupel-keygen.py)). That leaves key generation dependent on one of two conditions:

- a good uploader, with a factor $`T`$ lost to guessing it;
- an echo before each of these rounds and some good party, with a factor $`N`$ lost. The two echoes are [rounds outside the specification](../proofs/resets-graupel.md#6-key-generation), in a form that the operators fix with the committee and the task names, and this case is proved for static corruption only.

The two base specifications put no epoch in the task, and their pair keys do not expire with the batch. Copies and repeats are outside the main proofs of both designs. Claim 1 comes in [quantum and adaptive forms](../proofs/resets-lift-graupel.md), as does [Claim 2](../proofs/resets-lift-moulin-unaided.md), in which the good signer must never be corrupted.
