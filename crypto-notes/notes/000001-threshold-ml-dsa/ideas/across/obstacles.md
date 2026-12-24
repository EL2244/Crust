# Recurring obstacles

Many natural ideas for threshold and aggregate ML-DSA run into one of a few obstacles. Some of these ideas are insecure. Most sacrifice too much for one property; several have a component that is useful elsewhere. Here we name the obstacles, give short arguments close to the main open problem and outline what an impossibility proof would need. For background, see the [tour](../../tour.md). Assumptions are sorted by the note's [rungs](../ground/assumptions.md): rung 1 for the standards, rung 2 for the lattice problems in ML-DSA's proof, rung 3 for those problems at other parameters, rung 4a for other studied problems and rung 4b for premises with no known reduction.

## Six obstacles

1. *Counting signatures needs agreement.* Every signature from a key that skips the rejection test leaks, so its signatures must be limited in number and counted. Two clones of an honest signer started from the same disk image know nothing of each other and both answer, and [no rule applied locally stops them](../../proofs/lower-bounds/copies.md).<sup>[Lean](../../lean/LowerBounds/Copies/Statement/Budget.lean)</sup> The count must live in a shared log, in the epochs of a single chain, in hardware that cannot be cloned, or in memory lost along with the key. [Nilas](../test-skipped/nilas.md) takes this last option. The rules for handing a key between committees need agreement for the same reason, and getting them right is harder than getting the lattice components right.
2. *Secret randomness is the expensive part.* If each signer tests the piece of the nonce it holds, every test has to pass in the same attempt, and the number of attempts grows exponentially with the number of signers. Ways of [stretching local rejection](../test-split/stretching-local-rejection.md) make the exponent smaller but do not remove it. [The bound behind this growth](../walls/local-nonces.md) limits proofs and breaks no scheme. When a key may sign without bound, the designs we know that keep the number of attempts constant all use a nonce that no $`T - 1`$ parties know. Against a dishonest majority, making such a nonce takes megabytes in MPC, or seconds of computation and a large table under FHE.
3. *A nonce is good for one use only.* From two responses on one lattice nonce [the key can be computed](../../proofs/lower-bounds/copies.md#3-one-nonce-two-challenges), and going from two rounds to one is expensive for this reason. In a one-round protocol the commitment must depend on the request, because a corrupt signer can search for two messages with the same challenge. In FROST the proof of that step rewinds and answers one commitment twice.
4. *Checking and hiding pull against each other.* Whatever others can check also leaks to them, and a mask that hides individual responses hides the incorrect ones along with the rest. A check that finds every wrong value still lets one bit through: whether it failed.
5. *Fixing material in advance weakens the threshold or liveness.* Dealt values that must survive $`f`$ silent parties among $`3f + 1`$ are shared at low degree, and then about $`f + 1`$ stolen states uncover them, while a BLS key takes $`2f + 1`$ shares. A signer set chosen beforehand fails if one of its members stays silent. Taking data off the critical path adds a second protocol, and that protocol's liveness needs a proof.
6. *Simple baselines are hard to beat.* Neither a list of $`T`$ standard signatures nor a single signature on the root of a hash tree adds a lattice assumption; several elaborate designs lose to one of the two. In aggregates, each assumption about the hash that a proof avoids adds to the size.

By topic, five pages follow these obstacles: [flooded keys](../test-skipped/obstacles.md), [local tests](../test-split/obstacles.md), [preprocessing and encryption](../test-hidden/obstacles.md), [chains and votes](../chain/obstacles.md) and [aggregation](../aggregate/obstacles.md). The third obstacle is the subject of [one round after the message](../test-split/one-round.md). [Another page](key-leaks.md) follows the fourth obstacle closely, in a case where the key leaks through the outcome of a consistency check.

## Short arguments near the main open problem

The main open problem is to produce a standard signature under one long-term key, with all signers but one corrupt, in kilobytes and milliseconds. Below, five groups of ideas each come with a short account of why they fail. Where an item links to no proof or program, it is a sketch.

Three reasons account for most of the failures. Because two responses to the same commitment and challenge would give an MSIS solution, [the response is unique](../../proofs/lower-bounds/leak.md#after-the-challenge-answer-or-abort). Regression recovers any long-term secret that enters a short value linearly. Like any other boundary, a boundary in a distribution at a position a cheater can choose [must be removed by rejection](../../proofs/short-kills.md#1-edges).

### Structured keys

- *Each party owning a row or column of $`\mathbf{A}`$, or a row without noise.* The MLWE rank [goes down by one](../../proofs/short-kills.md#3-an-owner-costs-a-rank) for each corrupt owner and for each noiseless row.
- *A fresh short part for each signer set.* By averaging its parts, one party finds the key.

### Cheaper nonces and tests

- *A long-term joint matrix multiplying fresh local vectors.* The matrix can be found by regression.
- *Secretly choosing which signer's piece is used.* The chosen piece belongs to a cheater in 16 of 17 cases, and that cheater recognises it.
- *Pieces that are uniform modulo the width, and a carry made public.* The carry introduces [a boundary](../../code/calc/security/attacks-short-kills-carry.py), placed where the cheaters choose.
- *Secret shuffles, urns and rotations.* Power sums are [fixed by a shuffle](../../code/calc/security/attacks-short-kills-leaks.py), sampling without replacement [leaks](../../code/calc/security/attacks-short-kills-urn.py), and rotations [leave invariant a length](../../code/calc/security/attacks-short-kills-nonces.py) that the first party knows.
- *Testing the nonce by halves or one row at a time.* The rejection constants of the separate tests multiply. [An unbalanced order](../test-hidden/staged-nonce.md) is the only one with a net gain.
- *A flat mixing matrix that has fewer inputs than outputs, under a hidden sign on each output.* As for [generators of degree two](../../proofs/lower-bounds/squares.md#7-generators-of-degree-two), moments of order [four or six persist](../../code/calc/security/attacks-short-kills-leaks.py) except when just one input is saved.
- *Unmasked moment-matched tables.* An estimate puts their cost at [thousands of attempts](../../proofs/lower-bounds/hidden-directions.md) with 17 signers, and a new premise underlies them.
- *Part of the response fixed in advance.* [Exact equations](../../proofs/lower-bounds/signer-bytes.md) in $`\mathbf{s}_1`$ follow from a parity check of the mask's matrix.
- *Leaving $`\lVert c\mathbf{s}\rVert^2`$ out of the test.* The pass rate then moves with that norm, so [the key's autocorrelation becomes visible in the rate](../../code/calc/security/attacks-sealed-scalar-autocorrelation.py), as happens in [Espitau et al., 2017](https://eprint.iacr.org/2017/505) (section 3.2).

### Cheaper joint tests

Glaze has two costs: a secret exponential variable $`E`$ for each attempt, and a proof for each [score](../../terms.md#single-scalar-test) of the passing attempt. The ideas below each try to do away with one of them.

- *Replacing the secret coin by interaction.* [Protocols that use only messages](../../proofs/lower-bounds/reject-talk.md) are as expensive as local tests if the proof simulates them statistically, and with many two-party calls the protocol becomes an MPC again.
- *One pool of finished coins that any signer set draws from.* [If two sets overlap only in cheaters](../../proofs/lower-bounds/coin-stores.md), both use the same coin. Giving a family of sets separate pools avoids this if a pool of $`L`$ makers serves a set of $`s`$ only when $`2s - L \ge T`$, but at 17 of 25, with up to eight absent parties, the count reaches 1,081,575 pools.
- *A failed session replayed under a lasting engine key.* A decryption phase, opened along with its sample, forms [an exact equation](../../code/calc/security/attacks-glaze-lasting-open-noise.py) in the key.
- *Resampling just the [latent](../test-hidden/glaze.md#the-latent-vector),* the Gaussian vector from which a signer's score is computed. To save bytes, two commitments must differ by an exact multiple of one image. Differences between latents then come into view, and the latent shows in their mean. Fresh rounding noise hides the differences under MLWE, but each commitment is then as long as before.
- *Proofs requested now and then, as in [covert security](https://eprint.iacr.org/2007/060), or in batches after the response.* The cheaters hold off until the honest part is low, and each lie that escapes a check [leaks a hint](../../proofs/short-kills.md#5-a-lie-on-a-chosen-attempt) about the key.
- *[The mirrored pick](../test-hidden/glaze-mirrored-pick.md) under a lasting engine key.* Each nonce that is tested has to be proved by every partner, whereas Glaze proves just the attempt that passes. Restricting proofs to the passing nonce lets the key's spectrum leak through the miss rate. For ML-DSA-65's verifier the combination is open.

### Recent secure-computation tools

- *Pairwise tools without an opening* (succinct tensor evaluation, laconic VOLE, multi-key HSS). Provided that values do not wrap, products of pairs leave some signer with [at most 2/<i>T</i> of the variance](../walls/joint-nonces.md) against an unbounded predictor. For degree four and higher the question is unresolved.
- *Lattice HSS among $`T`$ parties* (for two parties, [Boyle, Kohl and Scholl, 2019](https://eprint.iacr.org/2019/129)). At the next multiplicative level, a uniform factor multiplies the rounding error.
- *Key-homomorphic PRFs* ([Boneh et al., 2013](https://eprint.iacr.org/2015/220)). Their output is uniform; extracting a short value from it requires the carry.
- *Distributed point or comparison functions for the carry* ([Doerner and shelat, 2017](https://eprint.iacr.org/2017/827); [Boyle et al., 2021](https://eprint.iacr.org/2020/1392); [Half-Tree](https://eprint.iacr.org/2022/1431)). The point is shared bit by bit. Masking a sum, however, needs the point as an arithmetic share, and obtaining one again requires the carry.

### Other trust models

- *Refreshing key shares against leakage.* Because $`\mathbf{t}`$ determines $`\mathbf{s}`$, hints about $`\mathbf{s}`$ accumulate.
- *Audited covert preprocessing.* A single undetected cheat [reveals](../../code/calc/security/attacks-short-kills-trust.py) $`c\mathbf{s}_1`$ in the wrapped circuit, or the decryption key under FHE. Between two signers, [a lock and lasting records](../test-opened/nunatak-two.md) limit such a cheat in the wrapped circuit to one bit.
- *Groups with an internal honest majority, virtual servers ([Ishai, Prabhakaran and Sahai, 2008](https://www.iacr.org/archive/crypto2008/51570574/51570574.pdf)), or rotating dealers.* Even so, groups and servers have to run a dishonest-majority protocol among the signers. An honest dealer's secret is a local value of the signer who deals.
- *Graupel's evaluation split among the signers and verified on plaintexts,* following [Aranha et al., 2023](https://eprint.iacr.org/2023/1949). There, the verification result is explicitly assumed to be hidden from the prover (section 3.1). By contrast, the result is visible in our setting and becomes a reaction oracle, an attack that [Viand, Knabenhans and Hithnawi, 2023](https://arxiv.org/abs/2301.07041) describe and [Gama et al., 2024](https://eprint.iacr.org/2024/1684) recall.

## What an impossibility proof would need

Alternatively, one can try to show that no such design exists. Such a proof would target signing by any 17 of 25 parties on rungs 1 to 3 with sixteen corruptions, no helpers, no cap on signatures and no state beyond the share, within 100 kB sent and 100 ms per party and signature.

Taken together, the note's lower bounds rule out one class of designs. Designs in that class communicate only by messages; use independent Gaussian key parts that are hard by an estimate, and independent Gaussian pieces drawn fresh in each attempt; open $`\mathbf{w}`$; send messages that depend on $`\mathbf{w}`$ and $`\mathbf{t}`$ only through the challenge; use one challenge per nonce; and come with a proof by statistical, key-independent simulation.

The argument [extends](../../proofs/lower-bounds/any-law.md) to real-valued pieces of any key-independent distribution whose covariances sum to at most those of the reference widths on each transcript. Designs using ideal two-party calls, encryption or many challenges fall outside it.

| Step | What is shown | What is not covered |
|-|-|-|
| 1. The response is $`\mathbf{y} + c\mathbf{s}_1`$ | [assuming MSIS and three conditions](../ground/definitions.md) | shares that produce no short key |
| 2. A test must cancel the shift | [a key that never rejects has a bounded lifetime](../walls/leaks-and-counts.md) | nonces that wrap; a hidden $`\mathbf{w}`$ |
| 3. The nonce is local or jointly secret | independent pieces [define a short sharing](../../proofs/lower-bounds/local-nonce-sharing.md) | nonces that are [partly joint](../test-split/joint-term.md) |
| 4. Local pieces, messages only | [at least 4,900 attempts](../../proofs/lower-bounds/reject-counts.md#1-free-widths) on Gaussian pieces of any widths, in honest runs with no steering, under a premise on the verifier's hints; about 3.7 MB if the pieces are fresh | pieces reused across attempts, two-party calls, many challenges |
| 5. Local pieces, one joint test | on Gaussian pieces at the reference widths, 15 attempts at 17 of 17; [27 for some set](../../proofs/lower-bounds/masked-sharing.md) at 17 of 25, on equal pieces and one real sharing that acts alike on all coefficients, or [60](../../proofs/lower-bounds/whole-root.md) for tests that read each signer's piece along one vector held by that signer, at a factor of the sharing of at most $`2^{40}`$ | all of these are within the target budget |
| 6. The share is small | a mean variance of at least 4.40 hard keys on [two blocks](../../proofs/glaze-block-keys.md#1-the-class-and-its-least-factor) of 12 and 13 | [other sharings](../../proofs/lower-bounds/few-vectors.md) of that size do better |
| 7. The coin is generated during signing | within the budget, on fresh pieces and a fixed graph of calls, [at most 7 to 10 signers](../../proofs/lower-bounds/reject-talk.md#what-follows) can be pairwise without a call | [little is known about the bits per call](../../proofs/lower-bounds/call-bits.md) |
| 8. A joint nonce from ideal oblivious transfers | [counts of transfers and gates](../../proofs/lower-bounds/joint-engines.md) under the exact Gaussian test with $`\mathbf{w}`$ open, for proofs that cover all short shifts, with the transfer count [proved at Moulin's ratios](../../proofs/lower-bounds/pair-capacity.md#2-the-theorem); on free correlations that are fresh for each pair, 15 to 19 kB per signer at those ratios by a sketch | seeds shared by all pairs, more attempts, other tests |
| 9. A joint nonce from opened squares | [0.12 MB](../../proofs/lower-bounds/squares-bytes.md#2-the-theorem) at the costs of unaided Moulin's preprocessing | other costs: 0.06 MB if only openings of 47 bits are sent |
| 10. A joint nonce under encryption | nothing, since communication is small | would require a lower bound on computation |

A complete impossibility proof would need a lower bound on computation in step 10, which none of our techniques gives, together with bounds on communication in steps 5 to 9 and a treatment of each open case in steps 1 to 4. Even with all of these, most steps would exclude a proof technique rather than a scheme.

## Reusable components

Several components of these ideas may be useful elsewhere.

| Component | Mechanism | Property |
|-|-|-|
| [a private choice among challenges](../test-split/stretching-local-rejection.md) | public shifts give many challenges, and one signer chooses in secret by likelihood | that signer rarely rejects, but its co-signers bound the number of challenges; the joint version is [the pooled pick](../test-hidden/glaze-pooled-pick.md) |
| [a test in product form](../test-split/one-round.md#a-product-form-rejection-test) | the challenge selects hidden counts whose sum masks $`\mathbf{z}`$ | test and release in one opening |
| [masks keyed on a claim](../test-hidden/obstacles.md#a-stateless-signer-in-three-stages) | a mask keyed on the claim and on the input that fixes the nonce, times the difference between claimed and true values | by a sketch, any claim about earlier openings can be answered safely at a stage whose output carries such a mask |
| [a salt that only a quorum opens](../chain/obstacles.md#antiphon) | shares of $`\kappa + H(M)\kappa'`$ | a value bound to one proposal, from hash functions alone (a sketch) |
| [a cap derived from the epoch](../chain/obstacles.md#counting-by-epoch) | one signature per epoch and a tail bound | a flooded key with no counter, on one chain |
| [one matrix for all runs](../test-hidden/obstacles.md#a-common-matrix-across-key-generation-runs) | one target embedded in every run | forced retries incur the SelfTargetMSIS term once, if no secret test depends on the key and aborted runs are not opened; the MLWE term is incurred in each run |
