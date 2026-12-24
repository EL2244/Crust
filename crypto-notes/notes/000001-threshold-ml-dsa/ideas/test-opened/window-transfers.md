# The capped window with oblivious transfer

*An idea in outline: [the capped window](capped-window.md) for groups where every signer but one may be corrupt and no other party is online, with false products contained by the approach of [Nunatak for many](nunatak-many.md).*

Any $`T`$ of $`N \le 25`$ signers jointly produce one signature in the usual ML-DSA-65 format, under one key with a cap on its use, and the unmodified FIPS 204 verifier checks it. The adversary makes static corruptions of $`T - 1`$ signers and of the coordinator. No helper participates.

The secret rounding of the capped window is evaluated with oblivious transfer, and no product is checked. Instead, random audits and an on-disk record of each failed test make false products unprofitable.

## The capped window

In ML-DSA, each coefficient of the commitment $`\mathbf{w}`$ is divided into a high part $`\mathbf{w}_1`$, which is hashed, and a low part.

The capped window performs this split secretly. Besides $`\mathbf{w}_1`$ it opens not the low part of $`\mathbf{w}`$ but only that of $`\mathbf{w} - c\mathbf{s}_2`$, and it is this value that $`\psi'`$ denotes from here on. A public test of $`\psi'`$, the window test, rules on whether the response may be sent. Whenever the test passes the response is sent, and that event is a *release*.

Each release discloses a small amount of information about the key. Noise in the signers' nonces masks this only up to a cap, which obliges each party to keep a counter on disk, its *ledger*, in which it counts its releases against the cap.

## Unchecked products

In this design the secret split is a binary addition, carried out by a tree of adders that receives one private number from each signer. Adding bits that different signers hold entails multiplying them. In the absence of an honest majority, each such product must be computed by oblivious transfer (OT) between two signers, and checking them all is expensive. The design checks none of them, turning instead to three mechanisms.

- **Audits.** A cheater who knew in advance which attempts are audited would put false products only in the others. To prevent this, a joint coin is tossed for every attempt, but only once each signer has committed to its private number, its shares of the carries and of the top bits, and the values under its tags (below). These coins pick out a random fraction of the attempts. Each attempt that is picked is first discarded, since signing on an opened attempt would give a share of $`\mathbf{s}_2`$. It is then opened in full, and every signer checks all of its products and all committed values. The other attempts of the batch serve no message until this audit has passed. This gives every false product a chance of being found.
- **A joint test preceding each release.** It determines whether the split was correct, in other words whether the opened $`\mathbf{w}_1`$ is the high part of the real $`\mathbf{w}`$. The next section explains how it does so without the products.
- **Failure records.** Prior to both the audit coin and the joint test, every party writes to disk a record that is stored alongside the ledger. After the party has opened its part, the record is cleared by a pass and by nothing else. So from that point, silence or a crash counts as a failure, even if the party restarts. Without this rule, a cheater who saw a test fail could go silent, leave no record behind, and keep probing until it had learned $`\mathbf{s}_2`$. A party that reaches $`\varphi`$ records stops permanently. In addition, a failed test immediately ends the party's session. Were the session to continue, a cheater could resend its audit values until false bits passed, producing more failed tests than the $`\varphi`$ records allow.

The records bring in no new premise, as the ledger already needs a disk that is never rolled back.

## The dithered commitment

For each coefficient, signer $`j`$ holds a number modulo $`q`$, $`\mathbf{W}_j`$, as its share of the commitment. The signer draws a *dither* $`\mathbf{u}_j`$ of four bits and enters

$`X_j = 16\mathbf{W}_j + \mathbf{u}_j`$

in $`\mathbb{Z}_{16q}`$. The adders do not take $`X_j`$ itself. Each run of $`q`$ consecutive values is cut into $`2^p`$ equal steps, and the signer's *index* $`\lfloor 2^pX_j/q \rfloor`$, a binary number of $`p + 4`$ bits, counts the whole steps from zero, as in [Nunatak on oblivious transfer](nunatak-ot.md). The adders total the indices of all signers modulo $`2^{p+4}`$.

The ring $`\mathbb{Z}_{16q}`$ splits into 16 arcs, each of $`q`$ consecutive values, and each arc corresponds to one of the 16 possible values of the high part in ML-DSA-65. The top four bits of the sum of the indices indicate the arc of the sum of the $`X_j`$, and after the message these bits are opened as $`\mathbf{w}_1`$. Each index loses part of a step, and so does each adder that drops low places, so near an end of an arc the bits can name the neighbouring arc even when all products are true. The window therefore leaves out, at each end of the arc, a margin that is formed from the precisions of the adders and covers this error, and a further $`16\beta`$ for the shift by $`16c\mathbf{s}_2`$. With a narrower margin, releases show on which side of a cut $`c\mathbf{s}_2`$ moved the sum, and no record is written. The low part $`\psi'`$ is the offset within its arc of the sum minus $`16c\mathbf{s}_2`$. The offset of the sum itself stays hidden, since beside $`\psi'`$ it would give $`c\mathbf{s}_2`$. A signer sends its share of $`\mathbf{w}_1`$ and its share of $`\psi'`$ once each, under pads that cancel over the set. The pads hash the names of session, batch and attempt and the message, and those on $`\psi'`$ also hash $`\mathbf{w}_1`$, so a sum opens only where the honest signers hold the same values. Two shares of $`\psi'`$ under different challenges give a share of $`\mathbf{s}_2`$.

The joint test verifies one equation, that the dithers sum to $`\mathbf{w}_1 + \psi'`$ modulo 16, which holds if and only if the rounding is correct. The sum of all the $`X_j`$, minus $`16c\mathbf{s}_2`$, is congruent modulo 16 to the sum of the dithers. The same quantity also equals $`q`$ times its arc number plus $`\psi'`$, and $`q \equiv 1 \pmod{16}`$ makes it congruent modulo 16 to the arc number plus $`\psi'`$. Putting the two together, the equation holds if and only if $`\mathbf{w}_1`$ equals the arc number. As an illustration, for $`q = 17`$ the value 100 falls in arc 5 at offset 15, and 100 and $`5 + 15`$ are both 4 modulo 16.

This encoding avoids three costs that Nunatak incurs in bytes and proof steps.

- An audit can open an attempt fully, and a proof needs no MLWE term for the entry $`X_j`$, because $`X_j`$ is fresh and statistically uniform.
- A cheater's entry needs no range proof, as no element of $`\mathbb{Z}_{16q}`$ is an invalid entry.
- After a release, the dithers may be published. Before a release both $`\mathbf{w}_1`$ and $`\psi'`$ are opened, the only output of the joint test is whether the equation holds, and following a pass the dithers are opened from plain commitments.

## Long-lived MAC keys and OT seeds

The low part $`\psi'`$ must itself be correct. To make sure of that, each signer proves its share of it with MAC tags under a key held by each fellow signer in the set. These keys, and the seeds that OT extension stretches into all the transfers, have the lifetime of the signing key. If a failure stopped no party, a signer could use failed tests to [probe a partner's key one digit at a time](nunatak-ot.md#selective-failure-without-packing). Each failure does leave a record, and with those records in place keys and seeds can be long-lived and a session is spared any set-up. This covers the test of the tags and the consistency check of each extension call: a party writes its record before either, and uses no transfer before the check of its call has passed. With no record there, failed checks give the secret offset of the extension, and with it the honest inputs of all gates. Each expansion of these keys and seeds is hashed under the names of session, batch and attempt, and the session's name holds fresh bytes of each signer. A tag seed that serves two attempts gives a share of $`\mathbf{s}_2`$.

The base OTs are the public-key transfers that bootstrap the extension. They run once, at key generation, and are skipped entirely when a dealer distributes the seeds.

## Security against false products

A cheater who enters a false bit into the adder moves the boundary between two neighbouring cells of the rounding, and the joint test makes visible on which side of it a coefficient of $`c\mathbf{s}_2`$ moved the sum. A reduction has no knowledge of the key, so it would have to guess that answer, once at every failure record. At most $`(N - T + 1)\varphi`$ records get written, $`\varphi`$ at every honest party, and each of them weakens the bound by a factor.

A false bit on one coefficient costs the cheater little. Inside the adder the false bit is multiplied by a bit of the honest signer's index which the cheater cannot see. When the hidden bit is 0 the false bit changes nothing, so an audit catches it only half the time.

Little information comes out of it. A coefficient of $`c\mathbf{s}_2`$ is at most $`\beta`$ in absolute value, so the answer is in doubt only when moving the sum by $`16\beta`$ or less changes its top bits. A shift of that size changes mainly low bits of the index, which get to the top only by way of carries, and at each binary position a carry loses all lower positions with probability one half, for any values the cheaters entered.

A cheater after frequent answers must alter many coefficients, and false bits on $`n`$ coefficients slip past an audit only with probability about $`2^{-n}`$. More frequent audits lessen the loss in the bound further and cost bytes, an audited attempt being lost.

An alternative checks every product and writes no records. Nothing stops a party permanently there, and without that no seed may be long-lived: every session runs new base OTs, whose MLWE terms contribute to the bound.

## Per-party release budgets

No party outside the set is online to hold a shared ledger, and what a party may spend is limited by two factors. The numbers below are for 17 of 25, with sixteen cheaters and nine honest parties.

- The cheaters know the noise they contributed, leaving the honest signer's noise, a seventeenth of the variance, as all that hides a release.
- The cheaters can sign with each of the nine honest parties successively, and to allow for that a ledger may spend only a ninth of the budget.

The two factors multiply, and a party gets a ninth of a seventeenth of the *full life*, the number of releases the key would sustain if all the noise stayed hidden. It reserves room in its ledger for each open attempt, holding the reservation in memory, and commits the charge to disk before its response is sent.

Sets with only one honest signer make up a small fraction of all sets. Thanks to this, a party that keeps [a count for each set](../test-hidden/glaze-set-counts.md), each under a cap, ends up with a much larger budget.

## Comparison

The design is meant for the setting below:

- the ML-DSA-65 verifier;
- a signature distribution secure under ML-DSA-65's hard problems, MLWE and SelfTargetMSIS at its parameters (rung 2 of [our ranking of assumptions](../ground/assumptions.md));
- a protocol that computes the signatures using assumptions at rung 2 or below: hashes and private channels when a key is dealt (rung 1), and base OTs secure under ML-DSA-65's MLWE when there is no dealer (rung 2);
- no fewer than nine signers, and no fewer than three parties outside the signing set ($`N - T \ge 3`$);
- no other party online.

Here the forms of Nunatak pay in bytes and proof steps for the three properties that the dithered commitment provides. The nearest rival is [the smoothed rounding](../test-skipped/smoothed-rounding.md), which obscures $`\mathbf{w}`$ with a coarser rounding and has no window test. It works without records, but it supports [fewer signatures](../across/longer-caps.md#noise-flooding) and sets up fresh base OTs.

In the following cases, which fall outside this setting, other designs send less. When all 25 parties preprocess, [helped Whiteout](../test-skipped/whiteout-helped.md) needs no transfers and is much cheaper. For a fixed signing set, Rime costs less. [Whiteout](../test-skipped/flooding.md), which does without the test, is considerably cheaper for a key of bounded lifetime, provided the signature distribution may assume rung 3, MLWE at other distributions or sizes. Where the protocol may rely on other assumptions, [Moulin in blocks](../test-hidden/block-sessions.md) tolerates sixteen cheaters without counting signatures. [Graupel with no key cycle](../test-hidden/graupel-seed.md#assumptions-closer-to-ml-dsa) would reach the same at rung 4a but would need a very large table. Its argument, a sketch, assumes correct evaluation.

## Limitations

- One cheater, or a crash at a bad moment, blocks its partners, and the records do not single anyone out. At $`\varphi = 1`$ the key can no longer sign unless there are still $`T`$ parties with no record. If two records are allowed, the loss that records contribute to the bound is twice as large.
- Records and the ledger must be durable, and each write replaces only the state that its process last read or wrote, since two processes on one disk could otherwise pass the budget or the limit $`\varphi`$. Records are lost when a disk is restored from backup. A lost record weakens the bound by a factor, and enough lost records make the key recoverable.
- A session belongs to one set and lives in memory. If a signer is cloned, its share is revealed.
- The argument is an outline for static corruption and classical queries, and treats links, channels and tags as ideal. The joint test and the tags add error terms of their own. For a key created with no dealer, the transfers add another error with each run.

*Credit.* The design starts from [the capped window](capped-window.md), contains false products with audits and records in the manner of [Nunatak for many](nunatak-many.md), and borrows its per-set counts from [Glaze's set counts](../test-hidden/glaze-set-counts.md).
