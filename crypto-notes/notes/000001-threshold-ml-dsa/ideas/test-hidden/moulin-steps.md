# From a wrapped response to the single-scalar test

Unaided Moulin is derived here from Gyre in four steps, with a note on what each step gives up. We consider $`T`$-of-<i>N</i> signing without a dealer, against up to $`T-1`$ corrupt parties. Prerequisites are [the single-scalar test](one-scalar-test.md) and [unaided Moulin](moulin-unaided.md).

## Overview

The joint nonce is an input to ML-DSA's rejection test, and it must remain hidden from all parties. The parties work without a dealer, without helpers and without an honest majority, and up to $`T-1`$ of them may be corrupt. Under these constraints the test must be evaluated without any party seeing the nonce. This can be done in two ways. Both complete all multiplications before the message arrives, and the values they open after it are all linear. They differ in what is opened and in what their proofs take as given.

The first approach has the parties open a [response that wraps](../test-opened/wrapped-response.md). A value uniform modulo $`q`$ masks this response and makes it uniform in turn, so it can be opened, and the range tests run in public. The proof accesses the standard signer (unmodified FIPS 204) and its hash as black boxes. The expense lies in the high bits $`\mathbf{w}_1`$ of the commitment, which must be computed in secret, one bit at a time.

The second approach uses a nonce close to Gaussian, opens all of the commitment $`\mathbf{w}`$, and decides acceptance with a hidden test on one number. It sends many fewer bytes, and its proof programs the hash.

The four steps from the first approach to the second are these:

1. A wrapped response, with MAC keys distributed by a dealer.
2. The dealer goes away, and a preprocessing mechanism with noise flooding provides the multiplications, subject to three rules.
3. Noise flooding gives way to narrow Gaussian masks, and the public checks to conditional release. The scheme reached is Gyre with ring-LWE multiplication.
4. Gyre's circuit is exchanged for one with a Gaussian nonce. The scheme reached is unaided Moulin.

Steps 1 to 3 all use the circuit that [majority Gyre](../test-opened/gyre.md) runs on Shamir shares, and differ only in the preprocessing beneath it. Unaided Moulin also follows the three rules of step 2, the exception being that it keeps one long-term MAC key on the stored signing key.

## Step 1: wrapped response with dealt MAC keys

The parties open $`\psi = \xi + 8c\mathbf{s}_1 \bmod q`$, where $`\xi`$ is uniform. The uniformity passes from $`\xi`$ to $`\psi`$, so $`\psi`$ can be opened. The test on low bits uses a second value, $`\psi'`$, and both range tests are public.

The nonce itself is kept under short masks, so nothing is learned from a rejected attempt (an attempt pairs one nonce with one challenge). Only if an attempt passes is the last of these masks opened. A dealer gives each party a long-term MAC key, under which that party checks every opening.

If one attempt in a set of parallel attempts passes, the set uses three online rounds; if none passes, it uses two. The security argument is only sketched. A false sum fails a check unless a MAC key is guessed, which means masks are opened only on true, accepted values. The masks conceal an MLWE sample, making $`\mathbf{w}_1`$ indistinguishable from uniform; this allows $`H`$ to be programmed there and the view to be built from $`\mathbf{t}`$ alone. In a setting with a dealt key and ideal preprocessing, where range tests use the full bound $`\beta = 196`$ and $`H`$ is a programmed random oracle, a forgery on a message for which no attempt was accepted reduces to MLWE (for the key and for the masks) and to SelfTargetMSIS.

The dealer is indispensable. In its absence a corrupt party can use one MAC key at setup and another in a batch (a set of attempts prepared together). From each tag it then receives it learns six linear equations in the signing key, and the key [is recovered after 214 attempts](cover.md).

## Step 2: per-batch keys, with the signing key entered last

In step 2 there is no dealer. The multiplications are done by a [SPDZ](https://eprint.iacr.org/2011/535)-style mechanism, in which values are held under a ring-LWE key and products are decrypted with noise flooding. The attack on step 1 is blocked by three rules:

1. No ring-LWE key of the preprocessing is used in more than one batch.
2. The stored signing key is brought into a batch only once that batch has passed its [final check](preprocessing-engine.md). A failing batch contains no key, so it may leak all of its contents.
3. MAC keys are never reused across openings, which blocks the change of keys described in step 1.

Key generation is built on the same mechanism. There is no dealer, and the distribution is the one defined in FIPS 204.

Two costs come with this design: [noise flooding](../test-skipped/flooding.md) on the decryption shares calls for a wider modulus, and openings are checked in public, with a round of commitments and another of openings.

## Step 3: Gaussian masks and conditional release

Step 3 gets rid of both costs.

### Narrow masks in place of noise flooding

A narrow mask leaves a decryption share with a small leak. We model the leakage as a hint, a noisy linear equation in the preprocessing's secret key that is unrelated to the hint in a signature. Hint-MLWE ([Kim, Lee, Seo and Song, 2023](https://eprint.iacr.org/2023/623)) says that noisy linear hints take some width from an MLWE secret and none of its hardness. The preprocessing departs from that setting: the adversary chooses the weights of the hints, and the residue of a noise modulo a prime must remain uniform. To cover it we extend Hint-MLWE to [adaptive hints on cosets](preprocessing-engine.md#narrow-masks-instead-of-noise-flooding). The extension is [proved](../../proofs/moulin-unaided-engine.md#3-tools) with the modulus set to $`P`$, the prime of unaided Moulin, and not to $`q`$. Using adaptive hints, [Hwang et al., 2026](https://eprint.iacr.org/2026/1585) prove that threshold Regev decryption is secure at a polynomial modulus.

Alongside this come two minor changes. Squares replace multiplication triples, and where a flood is kept, [a Rényi bound](preprocessing-engine.md#narrow-masks-instead-of-noise-flooding) narrows it to between $`2^{36}`$ and $`2^{40}`$ times the signal. In the preprocessing, norms are proved along the lines of [Lyubashevsky, Nguyen and Plançon, 2022](https://eprint.iacr.org/2022/284).

### Conditional release in place of public checks

[Conditional release](cover.md) works with a mask, computed from the MACs, that vanishes when the pass is genuine. The last mask on the nonce is sent under it and becomes recoverable only if all MAC checks hold. A set of attempts is then run in this order:

1. Open $`\mathbf{w}_1`$.
2. Open $`\psi`$ and $`\psi'`$, then carry out the range tests in public. Stop here if no attempt passes.
3. Open the masked MAC check.
4. Send the last mask, protected by conditional release.

The values of rounds 1 and 2 open unchecked. Each party therefore forms $`\mu`$ on a message that it has approved, forms $`c`$ and runs the range tests itself, spends an attempt as it accepts the request, and takes one reply to each round. Its share of the check in round 3 covers the very values from which it formed $`c`$ and its pick. An attempt that answers two challenges gives the key, and a check on other values lets the last mask open on a false challenge or a rejected attempt.

There is no long-term MAC key. The signing key is stored as two trits for each coefficient. When a batch loads it, each party first tests that the loaded vector maps to $`\mathbf{t}`$, and only then do the parties test that its entries are trits. The order matters: without the first test, a shift of one trit passes or fails according to the value of that trit. Gyre with ring-LWE multiplication is the outcome.

Opened in round 1, before the test, $`\mathbf{w}_1`$ is revealed by rejected attempts and not just by accepted ones. This is also true of two published signers, [Quorus](https://eprint.iacr.org/2025/1163) under an honest majority and [Trilithium](https://eprint.iacr.org/2025/675) with two signers and a helper. SHIELD ([Sedghighadikolaei et al., 2026](https://cse.usf.edu/~attilaayavuz/article/26/SP2026Yavuz.pdf)), with a dealer and all parties signing, withstands the corruption of all parties but one, and before acceptance the verdicts of the tests are all it opens.

### Security

If a standard signer would not have signed, the last mask stays closed. This is what lets the forgery bound, under static corruption, reduce from the messages to unforgeability of standard ML-DSA with $`\mathbf{t}_0`$ known. The reduction does not rewind and never programs $`H`$. This argument is a sketch. It would end with Gyre's [theorem on the online game](../../lean/Gyre/Online/Main.lean), a result stated for Gyre's own ninefold masks.

This leaves the forgery term resting on ML-DSA itself. The bound's other terms are MLWE for the masks, MSIS at norm 8, the channels, the preprocessing, and a statistical term for the matrix, with its smallness taken as a premise about ExpandA. Two of them reach past the lattice problems of ML-DSA-65: the masks depend on MLWE at other distributions or sizes, and the preprocessing on a different studied problem. With Gyre's [masks built on the key's distribution](../test-opened/gyre-reduction.md), the mask term reduces to those same lattice problems. [Band opening](../test-opened/band-opening.md) removes the term but adds one check and two rounds to every attempt.

### Cost

Bit decomposition is a heavy operation in MPC. An attempt splits the 2,816 coefficients of its nonce and commitment into bits and uses comparison circuits to compute $`\mathbf{w}_1`$ in secret. Step 4 removes precisely this.

## Step 4: a Gaussian nonce

Unaided Moulin takes over the preprocessing, conditional release and the three rules (one batch per ring-LWE key, the signing key entered last, one opening per MAC key), the exception being [one long-term MAC key](cover.md#one-time-mac-keys) on the stored signing key. It swaps out the circuit. The nonce is approximately Gaussian and assembled from secret signs, as in [tracked Moulin](moulin-tracked.md). All of $`\mathbf{w}`$ is opened, and acceptance is settled by the single-scalar test. No coefficient goes through bit decomposition.

The proof is where the difference shows. Signatures with such a nonce are not something a standard signing oracle can produce, and so the proof of [unforgeability of unaided Moulin](moulin-unaided.md) programs $`H`$ as a random oracle. It ends at a key-only forgery against ML-DSA-65 with $`\mathbf{t}_0`$ given, and through that at MLWE and SelfTargetMSIS. ML-DSA's proof ends the same way. Gyre with ring-LWE multiplication does not program the hash, while unaided Moulin is a great deal cheaper.

## Variants

### Honest-majority preprocessing for small groups

With 2 of 3 or 3 of 5 there are $`2T - 1`$ parties. Provided all are live and sign, the honest ones outnumber the rest. The preprocessing of step 3 can then run on replicated seeds and Boolean adders, and these are cheap. Keys and online rounds are unchanged from step 3, with the ring-LWE mechanism as the fallback.

A failed run must not be opened: a party that passed still uses the seeds, and a seed that is shown can reveal the key. One party, or the coordinator, can therefore abort any cheap run, escape identification and force the fallback. This makes the key's security claims depend on both mechanisms. This is a sketch, and its adders and its check are open. Honest-majority nonce preparation also appears in [TALUS](https://arxiv.org/abs/2603.22109) and [Quorus](https://eprint.iacr.org/2025/1163), and [helped Moulin](moulin-helped.md) brings the idea to large groups.

### Three rounds per attempt

In the single-scalar test, a hidden number $`r`$ passes when it falls in one of the cells that the opened value $`v`$ admits. Written out, the accept bit is a sum over cells, and the cells that count are known only when $`v`$ has been opened. That is the reason unaided Moulin has a third round, after $`v`$, in which the MAC check is opened.

With two changes, that round is no longer needed:

- The part of the check that does not depend on $`v`$ is sent in the same round as $`v`$.
- Each share of $`\mathbf{z}`$ is encrypted under a short seed, so that a small conditional release need hide only the seeds, close to what [Beskar](https://eprint.iacr.org/2026/3023) does.

For the second change to work, acceptance must take the form of a test for zero, made in the last round without a multiplication.

A test of that sort comes from a vanishing polynomial. Denote by $`\mathsf{cel}`$ the hidden index of the cell containing $`r`$. The parties share its powers up to the seventh in advance, each multiplied by a key. After $`v`$ is public, they choose seven admitted cells $`j`$. The seven factors $`\mathsf{cel} - j`$ multiply out to a polynomial of degree seven. Its coefficients are public, so it is linear in the shared powers and needs no multiplication. Its value is zero exactly when the cell holding $`r`$ is one of these seven.

Seven cells do not suffice. A second polynomial plays the same role for seven groups of eight cells. The two cover 55 to 63 cells between them, and 99% of the accepted mass.<sup>[computed](../../code/calc/moulin/three_rounds.py)</sup>

Vanishing polynomials are a standard way to test membership in private set intersection ([Freedman, Nissim and Pinkas, 2004](https://www.cs.princeton.edu/~mfreed/docs/FNP04-pm.pdf); on powers of the hidden value, [Chen, Laine and Rindal, 2017](https://eprint.iacr.org/2017/299)). Masking a seed by a random multiple of such a polynomial makes it a [conditional disclosure](cover.md) ([Aiello, Ishai and Reingold, 2001](https://iacr.org/archive/eurocrypt2001/20450118.pdf), section 3.1). One alternative is a test of nine equalities on prefixes of the bits of $`r`$.

In [the three-round form](../../specs/moulin-unaided-three-rounds.md), the MACs on $`\mathbf{w}`$ give way to committed seeds as well. A pass tells which polynomial vanished, the one on single cells or the one on groups, and the rejection theorem is applied with two accepting outcomes to account for it.

This form has fewer rounds, and fewer bytes after the message. In return, a random oracle now hides rejected responses, a signature costs more bytes in total from [about 32 signers](../../code/calc/moulin/three_rounds.py) on, and no theorem covers identifiable abort in this form. Majority Moulin gets to [three rounds](moulin-majority-three-rounds.md) with a similar change, folding the check and the accept bit into the release as one local product of sharings.

### Preprocessing usable by any quorum

A batch is prepared for one signer set and discarded along with it. Its makers can let it outlive that set by resharing its values to a larger set $`U`$ of holders. Every holder deals random polynomials of degree below $`T`$, and no deal is left out of the sharings formed from them. After both tests of loading, each maker sends its share of a value less its part of such a sharing, under a pad that cancels in the sum, and erases the share. A lower degree, a missing deal or a missing pad gives the key.

After the batch has been reshared, an attempt may be used by at most one signer set. If a nonce is used with two challenges $`c \neq c'`$, the two responses it produces differ by $`(c - c')\mathbf{s}_1`$, and the key can be computed from that difference. A vote guards against this. No attempt is used until more than $`(\lvert U \rvert + T - 1)/2`$ holders have voted for it. A holder votes only once on a given attempt, names the signer set in that vote, and keeps the record of its vote in memory together with the batch. A holder that restarts has lost both and cannot vote. A signer counts only votes that come from different holders and name that signer's set, since otherwise one quorum of votes could count for two sets. Each vote is a tag that names the batch, the attempt, the set, the voter and the receiver, and a signer counts its own vote only from its own record. The makers' own set needs the votes too. Two sets of voters of this size always have an honest holder in common, so an attempt has one signer set. Inside that set, each signer's marks on spent attempts and the pads on the request keep the attempt to one message. This overlap also appears in [Bracha's broadcast](https://doi.org/10.1145/800222.806743) and in the one-time keys of [PRAWNS](https://eprint.iacr.org/2026/2142).

When the threshold is 17 of 25 and all 25 parties are holders, an attempt must collect 21 votes before use. As a result, a batch is still usable if four holders are lost. The sketch is written for Gyre with ring-LWE multiplication, in which every kept value is a residue modulo $`q`$ that meets only public factors. It does not cover unaided Moulin, whose batch keeps values modulo $`P`$ beside the shares of the nonce modulo $`q`$. It helps against crashes and not against cheaters, who can stop signing by withholding their votes. Assuming an honest majority, [Moulin on a quorum](moulin-quorum.md) allows any quorum of the holders of a batch to sign.

### Optimizations not adopted

The changes listed here would save bytes or rounds. Each item says why it was left out.

- *Sharing step 4's secret signs among many nonces.* The batches grow large and repay their cost only after one set has signed many times. [Moulin in blocks](block-sessions.md) saves in a similar way, with signs on lines, and comes with a proof and code.
- *Reusing the leftover attempt from a pair run in parallel.* A nonce would be used with two messages. As shown above, that discloses the key.
- *A MAC key shared across a batch.* Many checks under one key would need a new lemma, and [a MAC key that serves twice is a hazard](cover.md#one-time-mac-keys). We keep to one key for one opening.
- *The same matrix $`\mathbf{A}`$ in all key generations.* Restarting key generation would add nothing to the SelfTargetMSIS term of the proof, on two conditions: no secret test reads the key, and aborted runs stay closed. The MLWE term still counts the restarts, and Moulin runs its key test in secret.
- *Merging a resharing into the new committee's first batch.* That would mean proving a second program, for an event that seldom happens.
- *Running each party twice and comparing the two runs.* The work doubles, and it has no proof.

## Identifiable abort with $`T - 1`$ corrupt parties

With $`T - 1`$ corrupt parties, unaided Moulin keeps the key secure. Its aborts do not say who is at fault, which leaves a few corrupt parties free to stall the key. An optional layer, unaided Moulin and local identifiable abort, identifies them. The layer replays failed preprocessing from seeds and resolves later failures with proofs on committed shares, as [tracked Moulin](moulin-tracked.md) does.

"Local" means that an honest coordinator is told the identities. With at most $`N - T`$ corrupt parties, identification works. [A separate page](moulin-unaided-identify.md) explains how the layer works, what it costs and what it misses. [A sketch](moulin-unaided-named.md) adds certificates that third parties can check, for all faults but one: a party that stays silent. The argument that the layer names cheaters and keeps unforgeability is a sketch.
