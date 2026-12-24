# Idea pages

<a id="the-notes"></a>Each page in this folder explains one idea: a design, a building block, a lower bound or a comparison. The pages are grouped as in the [overview](../README.md), by what a design does with ML-DSA's rejection test, and within each group they are listed in reading order. The [tour](../tour.md) introduces the main designs, [the map](../map.md) places the signers and aggregates by test and trust assumption, and [the cost comparison](across/frontier.md) prices them. [The list of terms](../terms.md) defines the names that recur. An entry uses the terms of its page, which defines them.

A page marked ◆ is about a main design, and that design has [a specification, proofs and code](../designs.md). The shortest path through the argument follows the bold titles. The remaining pages work out a building block or set out a variant. Some variants are built or costed, and others are offered as ideas. A page names the rules that explain its idea and is no specification: only a specification lists all that a safe build needs. When more than one design shares a page, the designs are listed under it; a name in italics is that of a design. In the usual notation, $`T`$ of $`N`$ parties sign and $`f`$ may be corrupt. An attempt pairs one nonce with one challenge. On the pages, the superscript after a claim names the evidence for it. For an argument this is Lean, proof (on paper) or sketch, and for a number it is measured, computed or estimated.

Sections: [background](#background), [lower bounds](#lower-bounds), [skipping the test](#skipping-the-test), [testing locally](#testing-locally), [testing in secret](#testing-in-secret), [testing in public](#testing-in-public), [across designs](#across-designs), [aggregation](#aggregation), [consensus](#consensus), [seeds and timelocks](#seeds-and-timelocks), [published work](#published-work), [methods](#methods).

## Background

- **[ML-DSA for threshold signing](ground/mldsa.md)**. The checks the verifier makes, the work it leaves to the signer, and the two noise budgets that constrain every design.
- **[Features of FROST and BLS](ground/yardsticks.md)**. The features we aim to match, the three properties of prime-order groups behind them, and four limitations of the classical schemes.
- **[Definitions: unforgeability, honest parties and progress](ground/definitions.md)**. One forgery game covering every design, parametrized by the step at which a message is considered signed.
- **[Simulating the honest signers in unforgeability proofs](ground/proof-recipe.md)**. The structure our proofs have in common. Each one programs the hash or else takes its signatures from a standard signer.
- **[Assumptions beyond ML-DSA](ground/assumptions.md)**. Assumptions ranked by how far they depart from ML-DSA, once for the signature distribution and once for the protocol computing it. Lemmas are included that bring a design closer to the standard.
- [A narrow nonce for shorter ML-DSA-65 signatures](ground/compact-signatures.md). With a narrow Gaussian nonce and a public encoding, a single signer's signatures shrink in transit, though more attempts are needed.

## Lower bounds

Every bound applies to a class of designs or of proofs. Its hypotheses mark the points where a cheaper design would need to differ.

- **[Lower bounds for threshold ML-DSA](walls/walls.md)**. The six proof techniques, plus every main bound together with its hypotheses and the known ways to circumvent it.
- **[Leaks and counts](walls/leaks-and-counts.md)**. If responses are never rejected, the key leaks and its use has to be capped. A cap can only be enforced by counting, and cloned processes or coalitions can combine their [allowances](../terms.md#cap).
- **[Lower bounds for local rejection in threshold ML-DSA](walls/local-nonces.md)**. All the signers' nonces draw on a single norm budget. Suppose every signer but one is corrupt, inputs go unchecked and $`2^{64}`$ signatures are produced. Then proofs by [key-independent simulation](../terms.md#key-independent-simulation) require at least 66 attempts for 9 signers and 60,000 for 17 at the [reference widths](../terms.md#reference-widths). For 17 at the best widths, under a [premise on hints](../terms.md#premise-on-hints), they require between 890 and 5,000 depending on how the commitment is [steered](../terms.md#steering) (160 for [local tests](../terms.md#local-test) under Rime's rule). By comparison, the known attacks force fewer than three.
- **[Single-round threshold signing for ML-DSA](walls/rounds.md)**. A corrupt coordinator working with one corrupt signer can enumerate hash inputs before the request and mount a birthday search on the challenge.
- **[Resharing a threshold key under unbounded delays](walls/handover.md)**. Assume the old committee departs while newcomers lag behind, the newcomers have received nothing private, and delays are unbounded. Then a reshared key's threshold drops to $`N - 2f`$. The bound has five hypotheses in total.
- [Sharing an ML-DSA key: uniform shares and short shares](walls/short-shares.md). Sharing with short shares requires many pieces, wide pieces or a gap between the privacy threshold and the signing threshold. Refreshing such a sharing leaks.
- [Lower bounds on jointly secret nonces](walls/joint-nonces.md). If every party but one is corrupt, local randomness conceals just a fraction $`1/T`$ of a short nonce. Concealing more calls for oblivious transfer.
- [Opened squares needed for a joint Gaussian nonce](walls/opened-squares.md). An opened square hides a single sign. Preprocessing of this kind therefore requires as many signs per coordinate as a Gaussian channel carries bits.
- [Lower bounds on the bytes a threshold ML-DSA signer sends](walls/signer-bytes.md). Suppose all signers except one are corrupt and the simulation is key-independent, on a perfectly hidden key part of standard width. A signer must then send roughly a kilobyte per signature.
- [Costs of proofs that do not program the hash](walls/rung-one-costs.md). A proof that leaves the hash unprogrammed can reveal nothing beyond what a standard signer supplied to it. This determines the nonce distribution, the hint count and the number of rounds.
- [Reductions for the game of two coset samples](walls/coset-bound.md). A simulator answering one query under two challenges can solve MSIS or recover the key with no help from the adversary. This rules out one class of reductions for two-nonce signing (sketch).
- [Prepared nonces and the two thresholds of threshold BLS](walls/two-thresholds.md). When 16 of 25 parties are corrupt, a preprocessed nonce cannot be made usable by every quorum of 17. Parties that stay silent can waste it.
- [Lower bounds on aggregating ML-DSA signatures](walls/aggregation-bounds.md). While SHAKE is a black box, an aggregate requires at least 767 bytes per signer. Once succinct proofs are nested, it requires a trapdoor in the setup.
- [The generic signer under threshold FHE](walls/generic.md). The entire signer run under threshold FHE. It shows that no general impossibility holds against static corruption, leaving aside the [strong notion](../terms.md#strong-form) that needs unique signatures.
- [The dispersed signer](walls/generic-dispersed.md). Under an honest majority, each party decrypts no more than a slice of the generic signer's output.
- [Published hint problems and the bound for local nonces](walls/published-hints.md). Surveys published MLWE problems with leakage. The most useful one lowers the bound on local nonces by roughly a factor of two.
- [More room from small changes to the verifier](walls/more-room.md). Editing a few lines of the verifier reveals which bounds stem solely from the signature format (*our signers under small changes to the verifier*).
- [Dealt tokens for local rejection tests](walls/dealt-tokens.md). Rejection coins correlated by a dealer reduce the number of attempts if every signer is honest. The bound on local nonces continues to hold when all signers but one are corrupt.
  - *A hidden coin on capped inputs:* one hidden coin compared with small secret inputs, with no proof that those inputs are correct.

## Skipping the test

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../figures/here-skip-dark.svg">
  <img src="../figures/here-skip.svg" width="480" alt="A small chart of the design space, with this region lit: skip the test.">
</picture>

Each released response leaks a small amount, so the designs here retire the key before that leakage starts to matter.

- **[Noise flooding under the stock ML-DSA-65 verifier](test-skipped/flooding.md)**. Whiteout, which pairs FROST's structure with noise flooding under the standard verifier, and why capping the number of signatures is a consensus problem.
- **[Short-lived keys without the rejection test](test-skipped/short-lived-keys.md)**. How much information each response carries, by when the key must be retired, and why the count may be held in memory along with the share.
- ◆ **[Nilas: a fresh key for exactly T signers](test-skipped/nilas.md)**. The signers jointly add up a fresh key, certify it using their long-term keys, and sign with no rejection test.
  - *Nilas on ML-DSA-87:* the signer above, instantiated at the larger parameter set.
- [Certifying short-lived Nilas keys under a long-term key](test-skipped/nilas-root.md). Cheap [short-lived keys](../terms.md#short-lived-key) are certified by an expensive long-term threshold key, and the proof handles both schemes as black boxes (*Nilas under a root key*).
- [Flurry: short-lived threshold keys for any T of their dealers](test-skipped/flurry.md). Signing is open to any $`T`$ of the parties that generated the key, and, as the lower bound requires, one leakage budget is split across the honest parties.
  - *Flurry with identifiable abort:* after a failure, dealers prove their dealings and signers prove their responses, convincing the coordinator but no other party.
- [Leakage budgets under a long-term key](test-skipped/flood-budget.md). Occasional flooding is affordable for a long-term key, and the cap can be extended by a [helper](../terms.md#helper) that holds no key share.
  - *A helper that adds noise:* an outside party supplies noise, which makes a flooded key last longer.
- [Keys that answer one request](test-skipped/one-request-keys.md). A key limited to a single batch of messages signs in one round after the request, at about half the security level.
- [Two halves with flooding: halves renewed each epoch](test-skipped/two-halves-flood.md). Flooding allows one half of the key to be wide. This lets the halves be redrawn every epoch, and the scheme recovers after a breach of the server holding one half.
- [Helped Whiteout](test-skipped/whiteout-helped.md). Holders who are not signing hand their nonce contributions to named signers in advance, and a capped key then remains usable for most of the time it would if all holders signed.
- [A smoothed rounding with no test](test-skipped/smoothed-rounding.md). An honest majority computes a coarse rounding of the commitment in secret, and publishing nothing more than that rounding extends the usable life of a flooded key.
- [Nilas with overlapping groups under an honest majority](test-skipped/nilas-groups.md). Groups that share a seed behave as virtual parties whose members split the messages between them. This relies on an honest majority (*Nilas on groups*).
- [Helped Nilas](test-skipped/nilas-helped.md). A helper can send the commitments in advance and go offline, or it can stay online and take on part of the transmission of commitments and responses.
- [Nilas with column-shared keys](test-skipped/columns.md). Each signer holds one polynomial of the key, which means any five honest signers carry the standard's MLWE instance and responses are shorter (*Nilas by columns*).
- [Mixed lots](test-skipped/mixed-lots.md). In the honest-majority setting, a sign matrix combines a few dealt vectors into many short nonces, and the resulting correlation is counted as leakage.
- [Masked groups: Nilas on groups with masks on larger groups](test-skipped/packed-seeds.md). A second family of masks allows each group that has no corrupt member to help hide the key (sketch).
- [Obstacles to a longer life for flooded keys](test-skipped/obstacles.md). Hidden signs, imported keys, relaxed formats and delegated commitments raise the cap or move bytes; none removes the cap.

## Testing locally

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../figures/here-split-dark.svg">
  <img src="../figures/here-split.svg" width="480" alt="A small chart of the design space, with this region lit: split the test.">
</picture>

The key here is a sum of short pieces, and signers apply the rejection test locally, each to its response.

- ◆ **[Rime: threshold ML-DSA with local rejection](test-split/rime.md)**. Two rounds for up to five parties, with local rejection on a key summed from short pieces.
- [Cheaper local rejection in Rime](test-split/rime-shorter.md). Five routes to a cheaper local test, trading rounds, the security notion or the assumption for bytes. One of the five, in which accept bits are announced before the responses, is a costed variant of Rime.
  - *Rime with a rebalanced key:* the key's two parts have sizes proportional to the two nonce widths.
  - *Rime with share estimates:* a signer subtracts an estimate of its share and hides only what is left.
  - *Shaped Rime:* the nonce covariance takes the shape of the share, and the proof for this form is conjectured.
  - *Rime in ML-DSA-87's format:* noise has more room under the larger parameter set.
- [Key generation, recovery and repair for Rime keys](test-split/rime-keys.md). How keys are generated with no dealer, recovered from a seed and repaired, and why refreshing their shares is not possible.
  - *Rime with share repair:* the other holders of a lost piece send it again.
  - *Rime with committees fixed at key generation:* key generation decides how many committees there will be later, and each of them derives its seeds from the one before it.
- [Identifiable abort for Rime](test-split/rime-cheaters.md). Pairwise masks split the key evenly but leave no way to tell who cheated. Two forms in which responses can be checked regain some of that.
  - *Open Rime:* whole pieces and responses left unmasked, so that each response can be checked.
  - *Clear Rime:* a response's fractional part is masked and the rest is left in the clear.
- [Local rejection with more signers](test-split/stretching-local-rejection.md). Three escapes from the bound on local nonces are a joint coin, a private choice among challenges, and matched tests.
- ◆ **[Local rejection for larger groups](test-split/rime-wider.md)**. A ramp sharing takes local tests to larger groups with an honest majority (*Rime on a ramp*).
  - *Rime with group estimates:* groups of parties hold estimates, and these make the shares shorter when a small subset of many parties signs.
- [The all-live signer](test-split/all-live.md). With all parties signing, the honest responses are visible only as a sum, and each test can be looser.
- [Correlated key parts when all parties sign](test-split/correlated-parts.md). A dealer hands out a common vector that shortens the key's parts when every party signs; in a linear model, shared seeds cannot do this once $`T \ge (N + 1)/2`$ (*the all-live signer on correlated parts*).
- [Committee signers](test-split/committee-signers.md). Committees that share seeds work as deterministic Rime parties. If corruptions are few, they sign each batch in two rounds and are stateless.
- [Rime in turns](test-split/rime-in-turns.md). Against at most $`f`$ corrupt parties, $`f + 1`$ signers take turns to run Rime and the others only approve.
- [Packed responses, grid commitments and second listings for small groups](test-split/packed-responses.md). Three techniques that shorten commitments and responses under an honest majority, and none of them adds an assumption.
- [Masked commitments](test-split/masked-images.md). If the commitments are revealed only through their sum, one reserve of noise suffices for all the honest signers together (sketch).
- [Rejection tests on shares of the nonce](test-split/windows-on-shares.md). With many corrupt parties, local tests on shares of a hidden nonce tell too little apart, but layered range checks work for three signers when one is corrupt (*windows on shares*; sketch).
- [Local rejection tests with preprocessed rounding](test-split/local-cores.md). Local tests on the response plus a secret rounding of the commitment (*local tests on cores*; sketch).
- [Sequential rejection tests with kept nonce pieces](test-split/kept-pieces.md). Signers test one after another and hold untested nonces back for a later challenge, if verdicts are committed in advance and proved (sketch).
- [Obstacles to cheaper local tests](test-split/obstacles.md). Barriers to local rejection for a consensus committee, mixed tests, wrapped nonces and published estimates of the share.

### Counted and limited keys

- [Rime under two counts](test-split/rime-capped.md). Two separate counts, one of attempts and one of responses, let a fixed signer set use looser tests. The counts must never roll back, and the key is retired at a cap.
- [Two counts for any signer set](test-split/rime-capped-any.md). The two counts are made to work for any $`T`$ of $`N`$ signers, and in small groups they keep their advantage.
- [Capped Rime with a centred row, chosen hash inputs and a third stage](test-split/rime-capped-levers.md). A reduced public basis and two rules governing hash inputs mean that fewer attempts are needed.
- ◆ **[Rime with earned responses: a credit in place of counts](test-split/rime-earned.md)**. One credit, kept in memory, does the job of both counts. The proof covers $`2^{44}`$ attempts per party. An attempt counts as signed from the moment it is announced. Counting by responses costs about 40 bits on SelfTargetMSIS.
- [Earned responses on a menu](test-split/rime-earned-nearer.md). With ML-DSA-87's verifier and a narrow key, the traffic shrinks through larger groups on chained seeds and through a parameter set for each number of signers present.
- [Earned responses for small groups, all-sign groups and ramps](test-split/rime-earned-wider.md). The same credit, used in three other settings and in a version where tables stand in for the [key check](test-split/rime-earned.md#signing-without-a-key-check).
  - *Rime with joined answers:* a handful of signers, under the strong notion.
  - *The all-live signer with earned responses:* no party sits out.
  - *Earned responses on a ramp:* an honest majority is assumed.
  - *Earned responses with matched tables:* the key check is swapped out for tests whose errors cancel.
- [Fewer signing rounds against 16 of 25 corruptions](test-split/corner-rounds.md). Signers who send messages speculatively use more bytes and fewer rounds when the majority is dishonest, and some rounds are unavoidable.
  - *Earned responses in fewer rounds:* signers answer several attempts concurrently.
  - *Glaze on samples in fewer rounds:* coins are pre-checked, and proofs are bundled with the test inputs.
- [Forced draws: identifiable abort for local tests](test-split/rime-forced.md). Coin tosses fix each nonce and rejection coin. After a failed session, signers prove their refusals and their responses, and a public board logs silence, so that cheaters are identified to an honest coordinator (*Rime with forced draws*, sketch).
- [Rime with two counters and a noise term of signs](test-split/rime-capped-term.md). Noise assembled from a few jointly secret signs, for which no MAC is needed, makes room for looser local tests (sketch).
- [A joint noise term beside local tests at ML-DSA-65's security level](test-split/joint-term.md). The gain for local tests from a jointly secret part of the nonce, under the constraint that the proof not drop below ML-DSA-65's security level.

### One round and outside servers

- **[One round after the message](test-split/one-round.md)**. One online round is within reach for two signers, or with large first messages, and a digest can optionally sit in the context string.
  - *Rime for two signers in one round trip:* if the coordinator is hosted on one signer's machine, that signer goes first.
  - *One-round Rime, with and without a stamp:* the nonce is formed from vectors sent in advance, combined according to digits of the request.
- [One-round signing with one open session](test-split/one-open-session.md). No signer has more than one session open at a time, so a rewinding proof's guesses show up in its running time. At best about half the security level is kept (sketch).
- [Batched tokens for one-round Rime](test-split/batched-tokens.md). One request lets one-round Rime sign several messages, and the security margin is smaller (sketch).
- [Two halves: one-round threshold ML-DSA with an outside server](test-split/two-halves.md). One half of the key sits with a server. The other half is shared among all holders, and each of them sends a slice of the response. The assumption is that the server and a holder are never both corrupt.
- [Two halves with corruption of both the outsider and a holder](test-split/two-halves-wider.md). A second server, pieces held by committees, or halves that are renewed loosen that assumption, and each comes with a cost.
- [The warded signer](test-split/warded-signer.md). The parties flood a fresh share while a helper rejects on the other. The key, dealt and long-term, can absorb a fixed number of breaches of the helper (sketch).

## Testing in secret

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../figures/here-hide-dark.svg">
  <img src="../figures/here-hide.svg" width="480" alt="A small chart of the design space, with this region lit: hide the test.">
</picture>

Every attempt is settled by a single hidden test, evaluated in MPC or under encryption, on either a jointly generated nonce or local nonces.

### Building blocks

- **[Opening the ML-DSA commitment with a second nonce](test-hidden/open-commitment.md)**. With a second short vector, all of $`\mathbf{w}`$ can be opened, so no rounding has to happen in secret; the hints absorb the extra error.
- **[Secret rejection tests with open high bits](test-hidden/exact-tests.md)**. Evaluating the FIPS 204 tests in MPC keeps the standard's distribution intact and lets security reduce to the standard signer.
- **[The single-scalar rejection test](test-hidden/one-scalar-test.md)**. When the nonce is Gaussian, the test hinges on one scalar, linear in preprocessed values, and is resolved by one masked opening.
- **[A Gaussian nonce from secret signs](test-hidden/nonce-from-signs.md)**. Secret random signs are obtained from opened squares. Applying a public orthogonal transform to their sums produces a nonce that is jointly secret and close to Gaussian.
- **[Preprocessing mechanisms for the single-scalar test](test-hidden/preprocessing-ladder.md)**. A comparison, in bytes, trust and assumptions, of the mechanisms able to generate these nonces.
- [The cover: conditional release from one-time MACs](test-hidden/cover.md). The response is masked by MAC check values, which cancel only when every opened value was correct and the attempt passed.
- [Reusing secret signs in Moulin's nonce](test-hidden/signs-on-lines.md). Because the nonce has to hide only small shifts, one secret sign can be reused across many coefficients.
  - *Majority Moulin on signs shared along lines:* the basic form.
  - *Packed Moulin on lines:* the same idea combined with packed sharing.
- [Reducing the number of signing attempts](test-hidden/fewer-attempts.md). Several challenges per nonce with a hidden choice among them, and a commitment row kept clear of rounding boundaries.
- [A lighter signing layer for Moulin with an honest majority](test-hidden/moulin-lighter-layer.md). Wider dithers and blocks of 32 almost halve the number of signs; the prime shrinks to 34 bits; a nonce is tested on two challenges and answers at most one.
- [Obstacles in preprocessing and under encryption](test-hidden/obstacles.md). Mechanisms between MPC and FHE, the carry, packed sharing and signers under encryption, each with its obstacle, and batch signing as a baseline.

### Moulin

- ◆ **[Majority Moulin](test-hidden/moulin-majority.md)**. If fewer than half of the signers are corrupt, openings of Shamir shares check themselves, which makes MACs, ring-LWE and conditional release unnecessary.
- [Honest-majority preprocessing for majority Moulin](test-hidden/moulin-majority-preprocessing.md). Products are computed under pads without checks, with one random test at the end covering the batch.
- [Packed Moulin](test-hidden/moulin-packed.md). Packing several secrets into one polynomial reduces what each party sends as the committee grows. A costed variant of majority and helped Moulin.
- [Moulin on a quorum](test-hidden/moulin-quorum.md). Attempts form a chain under the [sealed layer](../terms.md#sealed-layer) and are released by keys that any $`2f + 1`$ holders open, with one bound down to the binary for a shorter key life. A variant of majority Moulin.
  - *Chained Moulin:* the same chain, with every signer of the batch answering.
- [Identifying cheaters in majority Moulin](test-hidden/moulin-majority-identify.md). An honest coordinator replays the steps in which the key played no part and decodes the others. This usually lets it identify a cheater or a pair containing one.
- ◆ **[Helped Moulin: preprocessing by an honest majority for T signers](test-hidden/moulin-helped.md)**. An honest majority runs the preprocessing and departs, after which every signer but one may be corrupt. The preprocessing needs no assumption beyond the standards.
  - *Helped Moulin on outside helpers:* batches come from an outside committee, and the signers load the key into each one under masks.
- ◆ **[Unaided Moulin](test-hidden/moulin-unaided.md)**. Using ring-LWE multiplication, a large group signs under a key with the standard distribution even with all signers but one corrupt (*unaided Moulin*).
  - *Three-round unaided Moulin:* saves one round per attempt; described in [Moulin's steps](test-hidden/moulin-steps.md).
- [Preprocessing for unaided Moulin](test-hidden/preprocessing-engine.md). Each session preprocesses under fresh keys and opens values freely. The signing key is brought in only after a final check.
- ◆ **[Moulin in blocks](test-hidden/block-sessions.md)**. The cost of the session key is spread over many signatures by one long block of preprocessing with shared signs.
- [Key generation and resharing for Moulin](test-hidden/moulin-keys.md). Dealerless key generation and resharing, written as programs for the same MPC; the key is held modulo two primes.
- [Late leakage of stored shares in tracked Moulin](test-hidden/late-leaks.md). Trapdoor commitments are binding for the real parties, yet they let the proof explain a share after the fact, so the proof need not guess which stored shares leak (sketch, for tracked Moulin).
- [From a wrapped response to the single-scalar test](test-hidden/moulin-steps.md). The public-test circuit on three preprocessing mechanisms, followed by the scalar test and the concessions each proof makes.
  - *Unaided Gyre:* Gyre's circuit on unaided Moulin's preprocessing (sketch).
- [Majority Moulin in three rounds](test-hidden/moulin-majority-three-rounds.md). Masks that cancel on a common view, together with local products, cut an attempt's online rounds from six to three (*three-round majority Moulin*).
- [Moulin in two rounds](test-hidden/moulin-two-rounds.md). A late coin and garbled tables for the test leave two rounds after the message under an honest majority, or, in a sketch, with helpers.
- [Unaided Moulin in two rounds](test-hidden/moulin-unaided-two-rounds.md). Tags derived from a single product of keys reach two rounds with one honest signer and no helpers (sketch).
- [Identifiable abort in unaided Moulin](test-hidden/moulin-unaided-identify.md). Replay up to the point where the key enters, and proofs from then on, allow an honest coordinator to identify and exclude up to $`\min(N - T, T - 1)`$ cheaters (*unaided Moulin with identifiable abort*).
- [Unaided Moulin with certificates](test-hidden/moulin-unaided-named.md). Forced rounding noise and signed proofs provide third parties with evidence of a false message, given an honest coordinator on timely links, except when the cheater stops answering (sketch).
- [Tracked Moulin](test-hidden/moulin-tracked.md). Identifiable abort with all but one corrupt, built from per-party tags and seeds opened for replay before the key enters. An honest coordinator can then name a cheater or find that a party is silent. Presented as an open problem.
- [Moulin with a long-term MLWE preprocessing key](test-hidden/moulin-lasting.md). Moulin's nonces are generated by a long-lived preprocessing key without ring-LWE, provided that state is never rolled back (*unaided Moulin on a lasting engine key*).
- [Helped Moulin on lines](test-hidden/moulin-helped-lines.md). Helped Moulin with shared signs (sketch).
- [Robust signing on packed shares](test-hidden/robust-packed.md). Packed preprocessing that can be repeated safely, which lets signing finish with $`f \lt N/3`$ corrupt parties, an honest coordinator and timely links (*robust packed signing*).
- [Silent squares: preprocessing with all but one signer corrupt](test-hidden/silent-squares.md). Preprocessing is expanded from short seeds and checked with one polynomial identity rather than MACs (sketch).
- [Combining the savings on Moulin's single-scalar test](test-hidden/joined-scalar-test.md). The scalar test with four optimizations applied together, over batches of thousands (*Moulin on lines and long silent batches*; sketch).
- [Staged nonces: a local test before a joint one](test-hidden/staged-nonce.md). A cheap test on local nonces for one block screens attempts before an expensive joint nonce is used on the other (sketch, dealt key).
- [Staged nonce with swapped blocks](test-hidden/staged-swapped.md). The wide block gets local nonces and the narrow one a joint nonce (sketch, dealt key).
- [A staged nonce on a subset of rows, and a shorter prime](test-hidden/staged-rows.md). The openings get shorter with fewer joint rows and a smaller prime (sketch).

### Designs on pseudorandom secret sharing

These designs start from [the seed-based preprocessing](across/seed-engine.md) described below. At least $`2f + 1`$ parties run it, $`f`$ being the bound on the corrupt ones among them, and any $`f + 1`$ of them can recover the key.

- ◆ **[Serac](test-hidden/serac.md)**. The commitment is kept hidden. One part of a standard key is protected by a public range test, and the other by the scalar test.
- ◆ **[Frazil](test-hidden/frazil.md)**. The nonce is drawn entirely from small lookup tables, commitments are opened in advance and the attempts form a chain. The result runs in three rounds or in two.
- ◆ **[Robust Frazil](test-hidden/frazil-robust.md)**. An audited attempt, together with tags that make each refusal self-evident, lets an honest coordinator whose links are timely keep going among $`3f + 1`$ parties when $`f`$ of them are corrupt.
- ◆ **[Frazil for outside signers](test-hidden/outside-tables.md)**. A standard key sits with a committee that has an honest majority. The committee preprocesses and then leaves, after which signers from outside sign, and all but one of them may be corrupt.
- ◆ **[Yedoma: exact rejection tests on pseudorandom secret sharing](test-hidden/yedoma.md)**. The signer exactly as the standard defines it runs in MPC. Its proof does not program the hash.
- [Robust Serac](test-hidden/serac-robust.md). Because a signer's noise is fixed by seeds, an honest coordinator with a clock can replay unused attempts and identify cheaters.
- [Serac for outside signers](test-hidden/outside-serac.md). An honest-majority committee keeps the key and does the preprocessing for Serac. Signers from outside do not store any share.
- [Stateless Frazil: nonce noise generated in shares](test-hidden/frazil-stateless.md). The noise is all computed in shares from values that the message determines, so a given message has one signature (sketch, dealt keys).
- [Frazil in one round](test-hidden/one-round-on-seeds.md). One round is possible by announcing a message early and approving it late, which relies on nothing beyond the standards. Garbling the end of the hash or using two nonces also gives one round, but each needs a premise for which no reduction is known.
- [Reusing rejected nonces by subtracting the shift](test-hidden/moved-nonce.md). A second test selects most of the rejected nonces, and these can be shifted back publicly and reused (*Frazil with a moved nonce*).
- [Transferring a seed-based key between committees](test-hidden/seed-key-moves.md). A run produces the new seeds and is fully opened should it fail. One further step puts the key onto them.
- [Yedoma in fewer rounds](test-hidden/exact-fewer-rounds.md). Sending values encrypted before their check has passed removes the rounds spent waiting.
- [Yedoma in three rounds](test-hidden/exact-three-rounds.md). Before the verdict, the low part is opened as a uniform value.
- [Yedoma in two rounds](test-hidden/exact-two-rounds.md). Tables under one joint key are opened with garbled labels on three residues.
- [Yedoma with a pre-message filter](test-hidden/exact-filter.md). Preprocessing throws away attempts that will almost surely fail.
- [A cheaper batch for Yedoma](test-hidden/exact-cheaper-batch.md). The adders leave out the middle digits, and the exact result is recovered with a few secret corrections.
- [Robust Yedoma](test-hidden/exact-robust.md). When a check fails among $`3f + 1`$ parties, each sender proves its messages. An honest coordinator with timely links can then exclude cheaters and late parties.
- [Yedoma without a clock](test-hidden/exact-no-clock.md). A round ends when any $`2f + 1`$ answers have come in, so deadlines are unnecessary. Progress with $`f`$ corrupt parties is argued only in a sketch.
- [Stateless Yedoma with unique signatures](test-hidden/exact-stateless.md). Since an exact circuit assigns no roles, $`3f + 1`$ stateless parties give each message one signature, distributed as in the standard (dealt keys).

### Glaze

Signers draw their nonces locally, and each proves that its score, its contribution to the test, is correct.

- ◆ **[Glaze](test-hidden/glaze.md)**. One hidden test on the sum of proved scores, for 5 to 14 signers of whom all but one are corrupt.
  - *Glaze on standard pieces:* at $`N = T`$, with the signature distribution based on ML-DSA's lattice problems (sketch, dealt key).
  - *Glaze on oblivious transfer:* oblivious transfer makes the hidden coins, and no ring-LWE is used.
- [Glaze under ML-DSA-87's verifier](test-hidden/glaze-87.md). The larger format allows a narrower key at ML-DSA-65's estimated level, and with it fewer attempts.
- [Glaze with a centred commitment row](test-hidden/glaze-centred.md). A basis reduced once per key takes one row of the commitment out of the hint budget, allowing wider nonces (*Glaze with a centred row*).
- [Approximate norm proofs for Glaze](test-hidden/glaze-lean.md). The proof of a score uses random projections instead of digit decompositions (*Glaze with a lean statement*).
- [Glaze, joined form](test-hidden/glaze-joined.md). The optimizations that are compatible, combined under one theorem.
- [Glaze with a tossed proof](test-hidden/glaze-tossed-proof.md). The signers jointly toss two challenges of the score proof, so that a false proof weakens the reduction by only a small factor, and the proof gets shorter.
- [A narrower key for Glaze](test-hidden/glaze-narrower-key.md). Fewer attempts are needed with a narrower key, under an additional assumption on its width (*Glaze on a narrower key*).
- [Glaze keys from seeds of small groups](test-hidden/glaze-group-keys.md). The response is built on a Shamir share, and the short remainder under test is derived from seeds that groups of two to four hold.
  - *Glaze on a key of small groups:* seeds no longer grow in number with the signer sets.
  - *Glaze, joined, on small groups:* the joined form applied to such a key.
- [Glaze on a pool of squares](test-hidden/glaze-small-pool.md). Each product for the coins uses one square, which makes the first signature of a new signer set cheaper (*Glaze with a small pool*).
- ◆ **[Glaze with a lasting engine key](test-hidden/glaze-lasting-pool.md)**. All parties have shares of one preprocessing key and of its square, which lets any signer set make its coins when the message arrives, provided that records of failed tests never roll back and no process is cloned or started twice (*Glaze on a lasting engine key*).
  - *Glaze on finished coins:* if 21 of 25 parties sign or vote first, coins can be stored in finished form.
- ◆ **[Glaze with MACs read from module-LWE samples](test-hidden/glaze-lasting-samples.md)**. Each verifier reads distinct MACs out of one module-LWE sample, so a proof goes out once. Six optimizations approximately halve the preprocessing traffic (*Glaze with commitments by one sample*, or *Glaze on samples* for short).
- [Glaze with a lasting engine key: toward ML-DSA's own assumptions](test-hidden/glaze-lasting-ladder.md). How far the assumptions can be shifted toward ML-DSA's.
  - *Earned responses on a lifted key:* a wide key whose security reduces to ML-DSA-87's lattice problems.
  - *A lasting engine key with no ring-LWE:* a product is built from two module-LWE samples.
  - *Glaze on a lifted key:* capped at $`2^{44}`$ attempts, relying on ML-DSA-87's lattice problems at ML-DSA-65's level.
- [Hardening the lasting engine key](test-hidden/glaze-lasting-hardened.md). Forms that deal with new members, restarts, links held in memory and cloned processes (*Glaze on a lasting engine key, hardened*).
- [Glaze with identifiable abort](test-hidden/glaze-lasting-forced.md). Coin tosses set masks and nonces and parties prove their messages after a failed session, giving identifiable abort for up to $`N - T`$ cheaters provided there is a dealer, a public board and an honest coordinator (*names on samples*, sketch).
- **[Glaze with a bound of 2<sup>44</sup> attempts per party](test-hidden/glaze-sized.md)**. A proof that covers fewer attempts lets the test span seven standard deviations instead of nine. The page explains what is given up.
- [Glaze on a menu](test-hidden/glaze-menu.md). One key comes with a parameter set for each number of signers present, for $`2^{44}`$ attempts per party.
- [Glaze on a menu in fewer rounds](test-hidden/glaze-menu-rounds.md). Pre-checked coins, early proofs and a shorter session exchange bytes for rounds.
- [Glaze with a pooled pick](test-hidden/glaze-pooled-pick.md). A secret point selects which of many challenges a nonce answers, in proportion to their weights.
- [The mirrored pick](test-hidden/glaze-mirrored-pick.md). A secret sign on each nonce makes coarse comparisons exact on average and so eliminates the longest step of the selection.
  - *The mirrored pick with no dealer:* using seeds of small groups.
- [Fewer rounds for the pooled pick](test-hidden/glaze-pooled-levers.md). A coarse first test and less ranking mean fewer rounds (sketch).
- [Dealerless key generation for the pooled pick](test-hidden/glaze-pooled-keys.md). The key check gives way to bounds so wide that no share violates them.
- [Hardened forms of the pooled pick](test-hidden/glaze-pooled-hardened.md). Forms covering cloned processes, adaptive corruption and quantum queries.
- [The ranked pick on Glaze](test-hidden/glaze-ranked-pick.md). Of four forms, three leak, and the fourth, a sketch, is useful only where nonces dominate the traffic.
- [Glaze with more signers than the threshold](test-hidden/glaze-more-signers.md). Honest signers beyond the threshold each shorten what a nonce must hide.
- [Glaze with a key on two blocks](test-hidden/glaze-block-keys.md). Sharing the key inside two fixed blocks of parties calls for many fewer seeds and more bytes sent (*Glaze on a key of two blocks*).
- [Glaze with a count for each signer set](test-hidden/glaze-set-counts.md). Each signer set may use one pool of coins, relying on state that is never rolled back, and in the end the key is retired.
- [Glaze, joined and counted](test-hidden/glaze-counted.md). The joined form, with a count kept for each signer set in state that is never rolled back.
- [Key renewal for Glaze's key on small groups](test-hidden/glaze-renewal.md). A few new committees can take over a wider key. If any $`T`$ may sign without a cap and random parties are read in each epoch, no refresh of short shares is free (a bound on linear estimates).
- [Glaze, hardened](test-hidden/glaze-joined-hardened.md). Forms for cloned processes, adaptive corruption and quantum queries. Security under cloning needs, in each pool and in key generation, one party that is never cloned or corrupt and whose state is never read, and the form that does not guess the corrupt set is a conjecture.
- [Glaze with the second nonce on a grid](test-hidden/glaze-grid-nonce.md). A tree sampler puts each commitment on a coarse grid, making it shorter (*Glaze with a nonce on a grid*).
- [Glaze with designated-verifier proofs by vector OLE](test-hidden/glaze-cheaper-parts.md). Designated-verifier proofs are short and need only one honest verifier, under LPN (*Glaze with proofs by vector OLE*).
- [A widened latent for Glaze](test-hidden/glaze-shaped.md). Shaping the nonce along the key helps an individual test, but in a joint test the signers split the gain among them (*Glaze with a widened latent*).
- [Glaze with a forced nonce](test-hidden/glaze-forced.md). A norm bound does not show that a local nonce was drawn honestly (proved), so a public coin rotates a committed secret vector into the whole nonce (sketch).
- [Audited Glaze: identifiable abort with transferable evidence](test-hidden/glaze-audited.md). Unused nonces get opened, and statistical evidence against a signer builds up over a signed log, which lets an honest coordinator identify cheaters (sketch, dealt key).
- [Glaze with cheater identification after failed blocks](test-hidden/glaze-named.md). A signer proves its nonce only after a block of attempts has failed, and a public board identifies cheaters provided the coordinator is honest (*proofs on demand*; identification is a sketch).

### Local nonces with an honest majority

- [Glaze on a ramp](test-hidden/glaze-ramp.md). The joint test on a ramp-shared key, on which Pingo is based.
- ◆ **[Pingo: Glaze's joint rejection test with checks on secret shares](test-hidden/pingo.md)**. An honest majority checks each score on shares derived from seeds, which removes the need to send the shares.
- ◆ **[Pingo for helpers and larger groups](test-hidden/pingo-wider-check.md)**. A checker does not have to approve the message, and a prover can be the dealer of its masks. This way $`f + 1`$ [approvals](../terms.md#approval) suffice, while further holders stay online to check and sign without approving.
- [Glaze on committees: a joint rejection test for three signers without proofs of scores](test-hidden/glaze-committees.md). Each nonce piece is shared between two of the three signers, and a comparison stands in for the proofs.
- ◆ **[Ogive: three-round signing without discarded commitments](test-hidden/ogive.md)**. Pairs of parties in a chain hold the nonce pieces. One corrupt party cannot fake any verdict, and commitments that go unused are reused.
- [Pingo with helpers that leave before the message](test-hidden/pingo-helpers-ahead.md). Helpers can deposit their part and leave $`f + 1`$ parties to sign without them, because the check is linear in masks chosen early.
- [Robust Pingo](test-hidden/pingo-robust.md). A failed check narrows suspicion to a pair of parties. A hash tree over the seeds the two have in common singles out the cheater, and unused nonces undergo an audit.
- [Pingo checked by all](test-hidden/pingo-all-check.md). Seven or ten parties sign without deadlines or disputes (sketch).
- [Pingo in three rounds](test-hidden/pingo-three-rounds.md). Short proofs travel with the scores (sketch).
- [Pingo in two rounds](test-hidden/pingo-two-rounds.md). After the challenge, scores held in shares call for no prover (sketch).
- [Handed-on nonces](test-hidden/handed-nonces.md). If fewer than a third are corrupt, a few parties draw local nonces in advance and share them to be used in Frazil's three rounds (sketch).
- [Pingo limited to 2<sup>44</sup> attempts per party](test-hidden/pingo-sized.md). How Pingo and the other signers benefit from sizing for $`2^{44}`$ attempts (*Pingo sized for fewer attempts*, sketch).
- [Pingo under ML-DSA-87's verifier](test-hidden/pingo-87.md). Thanks to the surplus hardness of ML-DSA-87, a ramp-shared key can draw its security from the standard's lattice problems at ML-DSA-65's level (sketch).
- [A small key for ramp sharing](test-hidden/glaze-small-keys.md). A hash selects a short list of [holder sets](../terms.md#holder), which makes key generation cheaper and signing more expensive (*Pingo on a small key*, sketch).
- [A ramp key on small groups](test-hidden/glaze-ramp-groups.md). The tested shares are derived from seeds of groups of four or five, and no list of holder sets is used (*Pingo on small groups*, sketch).
- [Moving robust Pingo's long-term key across validator changes](test-hidden/pingo-key-moves.md). Newcomers can step into the places of old members while at most $`f`$ places are ever exposed, but each fresh committee eats into a fixed budget (*a ramp key for committees that change*, sketch).
- [Pingo on cores](test-hidden/pingo-on-cores.md). The joint test when the commitment is hidden (sketch, dealt key).
- [One signature per message from local nonces](test-hidden/stateless-local.md). Fixed groups draw Gaussian nonces from shared seeds. The result is a stateless signer under one hidden test (*the stateless signer on local nonces*, sketch).

### Graupel

- ◆ **[Graupel](test-hidden/graupel.md)**. Each party computes the same ciphertexts locally and only decryption shares are sent; the drawbacks are heavy computation, a large table and circular security.
- [From an encrypted seed to shares of a Gaussian nonce](test-hidden/graupel-seed.md). The generator, the local conversion to shares, and a chain of keys that would eliminate the key cycle.
  - *Graupel with no key cycle:* replaces circular security with a larger table (sketch).
- [The Graupel lock: an LWE mask that vanishes on a true pass](test-hidden/graupel-lock.md). Conditional release based on five long-term secrets, and what happens if the mask fails.
  - *Flat Graupel:* shared keys make the cost almost independent of $`T`$.
  - *Graupel with checked openings:* the LWE mask is replaced by one-time MACs.
- [Graupel: key generation and resharing](test-hidden/graupel-keys.md). Dealerless generation of the public table, and a resharing in which only the decryption key is moved.
- [Graupel with deferred responses and active sets](test-hidden/graupel-turns.md). Parties respond only once a pass is confirmed. Under an honest majority, $`f + 1`$ parties perform the work while the rest approve.
- [Identifying cheaters in Graupel](test-hidden/graupel-cheaters.md). A second mask exposes a spoiled attempt, and subsequent proofs point an honest coordinator to a cheating party or pair (*Graupel with disputes*).
- [Identifying cheaters in Graupel using spare parties](test-hidden/graupel-spare.md). Parties above the threshold identify cheaters, with no proof system needed.
  - *Co-held Graupel:* every message is determined by seeds, each held and recomputed by several parties.
  - *Graupel with masked points:* the noise is tested at spare Shamir points.
- [Robust Graupel](test-hidden/graupel-robust.md). If fewer than a third of the parties are corrupt, all noise is dealt on a code beforehand, and an honest coordinator removes false shares by decoding (sketch, dealt key).
- [Seeded Graupel](test-hidden/graupel-seeded.md). For a small number of corruptions and a dealt key, virtual signers on shared seeds give a robust, stateless Graupel with one signature per message.
- [Smooth Graupel](test-hidden/graupel-smooth.md). Using smooth functions under CKKS, the LWE error is hidden by the decryption noise of the parties themselves. The circuit's error bounds are unproved.
- [Graupel with opened powers](test-hidden/graupel-powers.md). A high power of each hidden value is opened, and tables are evaluated at the remaining root of unity (sketch).
- [Two further sources for opened powers](test-hidden/powers-sources.md). Hidden values obtained from sparse noise under a public code or from Graupel's generator (sketch, with a dealer).
- [Graupel with power residue classes](test-hidden/graupel-power-classes.md). Under a recent assumption, representing a hidden residue by a high power modulo a prime that splits makes a cycle-free chain of keys practical (sketch).
- [Outsourced evaluation for threshold-FHE signers](test-hidden/outside-evaluator.md). When a server performs the homomorphic computation, the key stays safe provided there is a single honest evaluator or a public proof. Tests on decrypted values reveal it if signers continue after a failure and the verdict is visible.
  - *Graupel with an outside evaluator:* a server performs the homomorphic computation.
  - *Graupel held by outsiders:* the key is held by servers behind an approval check.
  - *The whole signer under FHE with an outside evaluator:* a single honest evaluator is enough.

### Fewer rounds and offline dealers

- [One-round signing with two nonces](test-hidden/two-nonces.md). Using FROST's two nonces, a large group with an honest majority or helpers signs in one round, under a new one-more assumption (sketch).
- [One-round threshold ML-DSA by garbling the end of the challenge hash](test-hidden/garbled-hash.md). Running the last rounds of SHAKE as a garbled circuit prevents the challenge from being computed early (sketch, on [rung](../terms.md#rung) 4b; the hash is both oracle and circuit).
- [Two rounds with the stock tests](test-hidden/stock-two-rounds.md). Sending every masked value together with its garbled label lets the tests of FIPS 204 run in two rounds per attempt, given an honest majority (sketch).
- [Sealed attempts: threshold ML-DSA with an offline dealer](test-hidden/sealed-attempts.md). Each attempt is encoded in masked tables by an offline dealer who knows the key. Signing, for a bounded number of attempts, is done by a named set of $`T`$ parties, each holding one seed and state that is never rolled back.
- [Sealed attempts with Moulin's single-scalar test](test-hidden/sealed-scalar.md). The scalar test greatly reduces the storage needed, and the dealer can be split in two.
- [Sealed attempts with a hint check](test-hidden/sealed-gate.md). An added round counts the hints under masks. The proof then reduces to a standard signer, and no programmed hash is needed.
- [The offline half: sealed attempts with a dealer that does not hold the key](test-hidden/offline-half.md). Holding one half of the key, the signers act as the second dealer, and without them the offline dealer cannot recover the key.

## Testing in public

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../figures/here-publish-dark.svg">
  <img src="../figures/here-publish.svg" width="480" alt="A small chart of the design space, with this region lit: open the test.">
</picture>

The opened value wraps modulo $`q`$ and is uniform regardless of the key. The test can therefore be run in public.

- **[Wrapped responses: public rejection tests for ML-DSA-65](test-opened/wrapped-response.md)**. Taking the nonce as the top bits of a uniform residue makes both rejection tests public.
- **[Gyre: reduction to a standard ML-DSA-65 signer](test-opened/gyre-reduction.md)**. Through a public filter and fitted masks, the reduction obtains each signature from a standard signer and leaves SHAKE unprogrammed.
- ◆ **[Majority Gyre: robust signing with an honest coordinator](test-opened/gyre.md)**. Verified dealing and decoding allow signing to go on while the coordinator is honest and fewer than a third are corrupt.
- **[Band opening: wide masks opened only near the bounds](test-opened/band-opening.md)**. A costed variant of Gyre, with wide masks and a bound that contains no MLWE term.
- ◆ **[Helped Gyre](test-opened/gyre-helped.md)**. Helpers needing no key share, and with an honest majority among them, preprocess for signers all but one of whom may be corrupt.
- ◆ **[Nunatak: two-of-three signing with one secure addition](test-opened/nunatak.md)**. Three parties, one of whom may be corrupt. A binary addition is the only secure computation they perform.
- [Nunatak beyond three parties](test-opened/nunatak-wider.md). How larger groups perform the binary addition.
  - *Nunatak with leaders:* the leaders enter their sums one bit at a time.
  - *Nunatak by three helpers:* the addition is done by three outside helpers for signers who are named before each batch and open linear values only.
- ◆ **[Nunatak on cores](test-opened/nunatak-cores.md)**. Programming the hash allows most of the preprocessed rounding to be reused.
- ◆ **[Stateless threshold ML-DSA signers](test-opened/stateless.md)**. The nonces follow from the message and the masks from the transcript, so cloning and rewinding do signers no harm in signing (key generation is not covered), and each message has one signature.
- [Dealing random values in a stateless threshold signer](test-opened/stateless-dealing.md). The random values that a stateless signer may deal afresh, and the reasons seeds are hard to replace.
- [Gyre with a secret choice of rounding boundaries](test-opened/best-cut.md). Choosing secretly among public rounding patterns makes the public test pass about a quarter more often. The argument programs the hash (sketch).
- [Gyre on an untrusted log](test-opened/gyre-async.md). The coordinator is replaced by echoes, certificates of receipt and, after a failed check or a timeout, proofs of products. Each committee may contain up to $`f`$ corrupt parties, and the key then stays safe on any log and under any delays.
- [Helped Gyre on binary adders](test-opened/gyre-helped-adders.md). Most of the secret bits modulo $`q`$ are replaced by dealers, small extraction matrices and binary adders (sketch).
- [Encrypted Gyre: the public test on an encrypted seed](test-opened/gyre-encrypted.md). Gyre's circuit runs on Graupel's encrypted seed and a dealt key, with no helpers and all parties but one corrupt (sketch, under circular security).
- [Encrypted Gyre with packed points](test-opened/gyre-packed.md). Under an honest majority, one decryption share holds several values (sketch, on a dealt key of limited life, under circular security).
- [Nunatak on cores without a programmed hash](test-opened/nunatak-plain-cores.md). Opening and checking the full difference lets the proof reduce to the standard signer with an arbitrary hash function (the form with a band is a sketch).
- [Nunatak with truncated openings](test-opened/nunatak-unsent-bits.md). Bits that a signer keeps back function as the mask, and this takes the MLWE terms out of Nunatak's bound (*Nunatak with unsent bits*).
- [Exact public rejection tests for three parties](test-opened/exact-on-cells.md). The three parties send further bits just at the tests that remain undecided. When no false messages or aborts occur, the distribution matches the standard's exactly (*the standard's tests on cells*).
- [Nunatak on oblivious transfer](test-opened/nunatak-ot.md). The addition is done by oblivious transfer based on ML-DSA's MLWE instance, with no helpers.
  - *Nunatak with a band on oblivious transfer:* wide masks that are opened only close to a bound take the short masks out of the proof.
- [Nunatak for two signers](test-opened/nunatak-two.md). Two parties sign without a helper, using a passively secure adder, spot checks and a permanent record of failures.
- [Nunatak for many signers](test-opened/nunatak-many.md). The two-party design, generalised to larger groups.
- [Silent norms: binary adders with all but one signer corrupt](test-opened/silent-norms.md). AND gates are expanded from short seeds under ring-LPN and checked on commitments (without a stated theorem).
- [Capped window: a public low-bits test for a flooded signer](test-opened/capped-window.md). Gyre's public low-bits test is paired with a flooded response, so the leak is confined to one part of the key.
- [The capped window with oblivious transfer](test-opened/window-transfers.md). The same design with no helpers, relying on spot checks and permanent records, for a key whose use is capped (outline).
- [Stateless helpers for any quorum](test-opened/stateless-helpers.md). Four helpers with seeds but no key share and no state, at most one of them corrupt, let any group have both thresholds of BLS.
- [Stateless signing by 25 parties on checked seeds](test-opened/stateless-seeded.md). With aborts allowed, a stateless signer among 25 parties, eight of them corrupt, needs only 283 seeds, on condition that all 25 answer (sketch).
- [Staged openings: the stored value from helpers](test-opened/stored-value.md). Adding a term to the preprocessed value lets outside helpers arrange the openings in stages, with no programming of the hash.
- [A secret filter for the low-bits test on three helpers](test-opened/stored-value-filter.md). Coefficients that might fail are shuffled into secret positions by three helpers, at most one of them corrupt (sketch).
- [Band checks on three offline helpers](test-opened/stored-value-band.md). Any band can be checked with one masked vector, and so the MLWE terms drop out of Nunatak by three helpers (sketch).
- [Outside helpers on cores](test-opened/stored-value-cores.md). A committee holding no key shares preprocesses in binary on behalf of outside signers, without programming the hash.
- [Outside helpers that name the signers late](test-opened/outside-leaders.md). Because a sealed batch takes no input from the signers, helpers can preprocess before it is known who will sign.
- [The dealt wrap: Gyre's public test with a dealer](test-opened/dealt-wrap.md). The nonce is drawn and rounded by a trusted offline dealer, and the public tests are run by the signers. The dealer needs no key but can recover it from one signature.
- [A dealt band: public rejection tests without an MLWE term](test-opened/dealt-band.md). Wide masks from a trusted dealer take away the lattice term, so the argument (a sketch) ends at the standard signer alone.

## Across designs

Comparisons between designs, questions that concern all of them, and preprocessing that several of them share.

- **[Cost comparison](across/frontier.md)**. The origin of the bytes, which of FROST's properties each design keeps, and the cheapest design in each setting.
- [Cost tables](across/frontier-tables.md). The tables on which the comparison is based.
- **[Concrete security margins](across/margins.md)**. Estimated costs of the hard problems, losses in the proofs, and how the level of each design compares with that of a single standard key.
- **[Conditional release](across/conditional-release.md)**. Five methods that release a response only if the test truly passed.
- **[Identifiable abort under rejection sampling](across/cheaters.md)**. Why a failed session does not identify anyone, and the evidence that each design is able to offer.
- **[Key generation, resharing and compromise](across/keys.md)**. Key generation, storage and resharing in each design, and the coalitions that can recover the key.
- **[Adaptive corruption](across/adaptive.md)**. Most proofs need not guess the corrupt set under adaptive corruption, since the proof programs the pads late.
  - *Gated Flurry:* masked commitments give Flurry adaptive security.
- **[Cloned processes, repeated randomness and restored disks](across/state.md)**. One signer left unaffected can protect the rest; the last honest signer has nothing to protect it.
- **[Recurring patterns](across/patterns.md)**. Techniques and pitfalls that recur across designs, most of which are an aid in one place and a limitation in another.
- **[Open problems](across/open.md)**. Settings for which we give no construction and no lower bound that excludes one, with related results.
- ◆ **[Preprocessing on pseudorandom secret sharing](across/seed-engine.md)**. *The seed engine:* binary circuits on shared bits. Pads and coins derived from each party's view stand in for the rounds that would compare views.
- ◆ **[Preprocessing for large groups](across/large-groups.md)**. Covering designs that cut the number of seeds, preprocessing on pairwise keys, and Frazil for large groups.
- [Frazil for large groups with absent and misbehaving holders](across/large-robust.md). A batch that does not involve the key can be repacked and replayed: with an honest coordinator and timely links, signing proceeds while some holders are absent, and some cheaters are identified (*robust Frazil for large groups*).
- [Frazil for large groups with few signers](across/large-few-signers.md). A MAC in a larger ring lets $`f + 1`$ holders, or listed outside parties, sign unassisted once all holders have preprocessed.
- [Small groups: minimum communication per signature](across/small-groups.md). Which designs are appropriate for 3 to 13 parties with an honest majority.
- [Frazil, Serac and Yedoma on ML-DSA-44 and ML-DSA-87](across/other-sets.md). The other two parameter sets and their cost to these signers, plus Moulin on Shamir shares.
- [Threshold keys with a bounded number of signatures](across/longer-caps.md). Traffic as a function of a capped key's lifetime, for flooded signers and for tests sized to the cap.
- [Proactive resharing and the erasure of old shares](across/old-shares.md). What resharing accomplishes against a mobile adversary, and at what point an old share may be erased.
- [Publicly verifiable blame in helped Gyre](across/certificates.md). A checker's MAC key contains no secrets but the checker's, so it can be opened after a failed check to convince third parties (*helped Gyre with certificates*; a sketch, with Lean for its signing layer).
- [Unaided Moulin with an exact modulus switch](across/moulin-unaided-exact.md). An exact modulus switch makes every later message linear, so that, given an honest coordinator, a false one that enters a false sum leaves a certificate until an honest signer's MAC key is opened (sketch).
- [Robust threshold signing without a clock](across/robust-no-clock.md). Why the bound ROAST places on sessions breaks down for multi-round sessions, how many sessions open, and a pipeline of one-round tasks that works with no clock (sketch).
- [Derived keys, commitments and adaptor signatures](across/derived-keys.md). Child keys, commitments in keys and adaptor signatures under the standard verifier, obtained by a public shift of the key or of the commitment.
- [Key leakage through check outcomes](across/key-leaks.md). A resharing whose consistency check depends on a secret leaks key bits. The page sets out the attack, its fix and the classes of key loss.
- **[Recurring obstacles](across/obstacles.md)**. Six obstacles that natural ideas hit, short arguments close to the main open problem, and what an impossibility proof would need.

## Aggregation

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../figures/here-separate-dark.svg">
  <img src="../figures/here-separate.svg" width="480" alt="A small chart of the design space, with this region lit: separate keys.">
</picture>

One proof takes the place of many conventional signatures under separate keys.

- ◆ **[Moraine: aggregating ML-DSA signatures with a succinct proof](aggregate/aggregate.md)**. A succinct proof attests that all the signatures verify. The smaller the proof, the stronger the assumptions it needs.
- **[The extractable digest](aggregate/extractable-digest.md)**. A trapdoor extracts one signature from a digest in the statement, so nothing beyond soundness of the proof system is required.
- ◆ **[Two-layer Moraine](aggregate/moraine-two-layer.md)**. The long inner proofs are verified within one short outer proof. From the digest, the reduction obtains one signature.
- [Proving stock ML-DSA signatures in a hash-based proof](aggregate/proving-mldsa.md). The bulk of the work goes to Keccak, while the ring arithmetic reduces to a few sums.
- [The outer proof of two-layer Moraine](aggregate/outer-proof.md). Layered Keccak, a small field, grinding and sampled folding together keep the outer proof short.
- [Merging ML-DSA aggregates recursively](aggregate/merging.md). An intermediate statement can be true while no one holds the proof beneath it, which is why deeper merging needs a stronger assumption.
  - *Tree Moraine:* with that assumption, merging to arbitrary depth.
- [Aggregating ML-DSA-65 signatures under unregistered keys](aggregate/unregistered-keys.md). Position-indexed digest matrices, salts, and the impact of precomputation against the fixed table of matrices.
- [The lattice aggregate](aggregate/lattice-aggregate.md). The Keccak proof is tied to the ring relations through a lattice commitment read modulo 2 and modulo $`q`$. The security proof involves rewinding and is not tight.
  - *The lattice half-aggregate:* the hash is kept out of the proof.
  - *The lattice aggregate with a digest:* rewinding touches only problems with parameters of our choosing.
- [Obstacles to shorter aggregates](aggregate/obstacles.md). Why summed responses, half-aggregates, merging without an extractor and strong unforgeability fall short.

## Consensus

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../figures/here-chain-dark.svg">
  <img src="../figures/here-chain.svg" width="480" alt="A small chart of the design space, with this region lit: the cells that serve a chain.">
</picture>

Simplex, Commonware's consensus protocol, with threshold BLS replaced by ML-DSA.

- **[Replacing threshold BLS with ML-DSA in a consensus library](chain/commonware.md)**. Eleven features of a chain that uses threshold BLS, and how each fares under ML-DSA.
  - *Post-quantum links:* handshakes built from ML-KEM and ML-DSA.
- ◆ **[Lists of votes](chain/vote-lists.md)**. Certificates built as lists of conventional signatures, assuming nothing beyond the standards, with a measured comparison to BLS.
- [Announced lists](chain/announced-lists.md). A variant, with figures for its cost, where certificates are announced and lists are sent only when someone requests them.
- ◆ **[Freshet: a finalization that is one ML-DSA-65 signature](chain/freshet.md)**. In a Simplex view, the two votes open a salt and a response, so that finalization yields one standard signature under a short-lived key.
- [Range keys: robust signing with short-lived keys](chain/range-keys.md). Each block of a range is signed using nonces dealt as Shamir shares, and error correction discards false shares.
- [Tested batches: robust nonce preparation from mixed lots](chain/robust-lots.md). False dealings come to light when a few rows of the mixing matrix are opened, unless they cancel in pairs. With this, a robust committee can sign under short-lived keys. Progress is a sketch.
- [Nilas beside consensus](chain/side-signer.md). Final blocks are signed by short-lived keys, which their signers, a quorum or a root key certify. A light client checks one signature per header.
- [Light clients for committees without a group key](chain/committees-and-clients.md). Term-specific voting keys, and a light client that tracks the chain of committees.
  - *A client that reads one proof:* each list is replaced by an aggregate proof.
  - *A sampled list of attestations:* the client chooses at random the validators whose attestations it checks.
- [A group key beside consensus](chain/group-key-on-a-chain.md). How often such a key signs, how it is generated, what can stall it, and the unsolved problem of signing every block cheaply.
- [A long-term key on every block](chain/every-block-keys.md). Three designs that sign every block under one long-term key. Each closes off a cause of stalling found in the design before it, and what can still stall each one is counted (sketches).
- [Robust Frazil on a chain](chain/frazil-on-a-chain.md). Replies given as Shamir points, a key handed from one committee to the next, and a pool for each coordinator.
- [Frazil on the votes of a view](chain/frazil-votes.md). Frazil sends its three openings with the two votes and at finality.
- [Majority Moulin for changing committees](chain/moulin-majority-ahead.md). Resharing one epoch early, repair of late parties and disputes over the keys of one run allow a long-term key to outlive the committees holding it.
- [Resharing by enrolled pads](chain/enrolled-pads.md). Because each newcomer posts a pad in advance, a key can move at its full threshold while some newcomers are offline (*the newcomer encrypts*; the board's rules, progress and the join to each signer exist only as sketches).
- [Obstacles on a chain](chain/obstacles.md). Keys for changing committees and shorter votes face forks, stolen states and withheld votes. Light clients, beacons and timelocks follow.

## Seeds and timelocks

A chain uses the uniqueness of BLS signatures for a random beacon (one seed per view) and for timelock encryption. In these pages both are replaced by values prepared in advance.

- **[Seeds without unique signatures: requirements and lower bounds](seeds/seeds.md)**. The seed that elects a leader must not vary from one quorum to another, and an ML-DSA signature does not ensure this.
- ◆ **[Varve: a random beacon for consensus from hashes, Shamir sharing and ML-KEM](seeds/varve.md)**. A committee deals an epoch's seeds before they are needed, and each share is checked against hashes in a public table.
  - *Varve prepared on a chain:* with posting deadlines.
- ◆ **[Timelocks: encrypting to a view](seeds/timelocks.md)**. Encryption to the separate keys of each party with late release, to summed keys and to joint keys, and a lower bound.
- [Varve keys: ML-KEM keys released by votes](seeds/varve-keys.md). Each planned view is assigned an ML-KEM key, and the votes on that view release its secret.
- [Varve with enrolled pads](seeds/varve-enrolled-pads.md). Sharings of the quorum's degree keep an epoch's seeds hidden during preparation, on condition that the board cannot fork and honest deals meet their deadline (*Varve on enrolled pads*; a sketch).
- [Seed preparation for Varve: who binds a share, and when](seeds/seed-forms.md). Lower bounds for hash-checked shares, and ten alternative ways to prepare seeds.
- [Seeds from one key](seeds/seeds-from-one-key.md). A rounded lattice PRF value can be used for any view, and each party publishes its low-order parts ahead of time (*the split seed*).
- [Seeds checked by the committee](seeds/checked-seeds.md). The committee runs linear tests in place of the proof system, and two forms dispense with lattice functions: the first uses hash keys, the second links from ML-KEM.
  - *The committee-checked split seed:* linear tests on the split seed's published data.
  - *The all-keys seed:* hashes only, with exponentially many keys.
  - *Windows on pair keys:* the chain keeps running while seeds are dealt.
- [Term roots: committing to a whole term of check data](seeds/term-roots.md). One hash root for each party and term lets a vote bring its check data and path with it.
- [Threshold seeds from self-contained lattice votes](seeds/self-contained-votes.md). A seed for any view. Each vote is checked against fixed public data, and no message is sent beforehand.
- [Self-checking votes and verifiable unpredictable functions](seeds/checked-vote-vuf.md). A vote is a verifiable unpredictable function when fixed public data checks and determines it, and the post-quantum constructions for unbounded inputs that the page compares have long proofs or a large key.
- [Adaptive security of the split lattice seed](seeds/adaptive-seeds.md). Spare key coordinates with labels capped, or a cheaper guess of the corrupt set (sketches that address a key in module form rather than the ring form).

## Published work

- **[Published threshold signers for the stock ML-DSA verifier](published/published-stock.md)**. For each published scheme: its handling of the rejection test, its assumptions and the messages it sends.
- [Published threshold signers with their own verifiers](published/published-own-verifier.md). Flooding, larger moduli and trapdoors make short protocols possible once the verifier is modified.
- [Published aggregation of post-quantum signatures](published/published-aggregation.md). Published aggregates work by sending the hash input, proving the hash in a circuit, changing the signer or checking a sample.

## Methods

- **[Formal verification: what is checked and what is trusted](methods/formal-methods.md)**. Which of the steps leading from a lattice problem to running code are proved, and the way we check that a formal statement is not vacuous.
- [Security proofs down to machine code](methods/machine-code.md). How a bound on forgery is pushed down to the bytes a processor runs, in a game that includes timing and leftover memory.
- [Security proofs against quantum random-oracle queries](methods/quantum.md). Most steps of a classical proof are lifted losslessly to quantum queries by one argument. The page marks where a square-root loss or a sketch is left, and where a claim holds only for classical queries.
