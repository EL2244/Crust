# Glaze, joined form

The *joined form* of Glaze is a single protocol that applies every saving for Glaze that is worthwhile, together with the reordering of the pool that combining them requires. Familiarity with [Glaze](glaze.md) is assumed.

Glaze signs for a stock verifier, one that runs unmodified FIPS 204. It tolerates the corruption of all signers but one, $`f = T - 1`$, and uses no helper. Signers prepare *attempts* in advance, each attempt pairing one nonce with one challenge, and keep them in memory in a *pool*. A joint test decides which attempt may be released. For the attempt that passes, each signer checks a proof from every other signer.

Hence the cost of Glaze is determined by two quantities: the number of attempts per signature, which grows exponentially with $`T`$, and the length of a proof.

Each of several other pages reduces one part of that cost. The joined form combines those six savings and contributes five more: three ways to shorten the proof, wider steering, and one rotation per block. Glaze's setting, assumptions and single long-term key are unchanged. Like Glaze, the joined form aborts after a false message and does not identify a cheater.

## The combined savings

The six savings act on three quantities: the width of the nonces, the proof, and the work of each signature.

### Nonce width

Because the number of attempts grows exponentially as the nonces narrow, any widening of the nonces lowers the number of attempts.

1. [A centred row](glaze-centred.md) widens the nonces. A public offset moves one row of the commitment to the centres of its rounding cells.
2. [A widened latent](glaze-shaped.md). Each nonce is computed from a *latent*. In this saving the nonce depends on its latent with a slightly larger coefficient, which makes it wider along the multiples of the signer's secret. The joint test computes a *score* for each attempt, and the upper tail of the score sets the test's *level*. To compensate for the widening, the score gains an additional term, a small negative multiple of the latent's squared length. This term cuts the upper tail and thereby lowers the level, while the distribution of the score remains independent of the key.

### Proof length

Each signer commits to *directions*, vectors that its proof must show to be short. Once the commitments are made, a joint coin called the *toss* applies a random rotation to each direction, so that a cheater cannot choose the rotated direction.

3. [The lean statement](glaze-lean.md) shows by random projections that a committed direction is short. It proves the range of the key's part $`\kappa`$ once per pool, and it links attempts four at a time.

### Work per signature

Glaze runs the joint test in an *engine*, a computation that the signers carry out jointly on shares. A *session* of the engine ends in a *final check*: one joint proof that every value opened in the session was correct.

4. [Links inside the engine](glaze-audited.md). The test uses an exponential variable $`E`$, which enters each attempt's total together with the scores. A *link* ties a signer's committed shares of $`E`$ to the engine's shares. Because Glaze opens its links after the final check, they must be protected by MACs. The joined form opens them before the final check, which covers them, and it drops the MACs.
5. [The coordinator sends the challenges](glaze-cheaper-parts.md#recomputing-the-challenge-from-one-sum). To derive each challenge, a signer in Glaze downloads the sum of the rounded commitments for every attempt. In the joined form, when the coordinator calls for one attempt, a signer fetches one sum and checks that attempt's challenge before it proves its score.
6. [Fewer verifiers](glaze-more-signers.md#checking-proofs-on-a-ring). Since a single honest refusal prevents a release, each signer checks only $`T - 1`$ proofs when more than $`T`$ parties sign.

### Order of operations in the pool

Used together, these savings constrain the order of the steps. A signer must commit to its directions and its shares of $`E`$ before the toss. No link can be opened until the toss is over. These requirements place the commitments, the toss and the links in one session of the engine, all before its final check.

The ordering bears on the security argument, in which the engine is allowed to leak until the final check. On a pass, the reduction resamples the shares of one honest party, choosing among all shares consistent with the values opened up to that point, the links included. The commitments to those shares, though, had been sent earlier. Even so, the step is sound, since an honest commitment is a hash value that the reduction does not open until later, by programming the hash.

## Proof size

The three changes to the proof are all internal to Glaze's proof system. That system arranges the witness as a matrix and interpolates a polynomial through each row, taking the row's entries as its values at fixed points. The coefficients of these polynomials fill the columns of a table; each row of the table is padded with random values and encoded as a long codeword. Commitment to the codewords is by a Merkle tree, in which a leaf holds the symbols of all the codewords at one position. This Merkle tree is distinct from the one built over the attempts. A proof includes the evaluations of the polynomials at five random points and opens a few leaves.

- *One check polynomial.* Some constraints must hold at each position along a row; the test that an entry is a bit is one. Others apply to a sum over positions, as an inner product does. Glaze batches each kind into a check polynomial, and the two polynomials carry different masks. But a bit test is a sum too, over one position. Weighting each position at random lets the bit test join the second polynomial, which already includes weighted products of two entries. The degree is no higher than before, and the first polynomial is no longer needed.
- *Bits sent as bits.* The prover sends some values in the clear. It commits to a random mask before the value is known and afterwards sends the value minus that mask, as 44 bits. For a bit $`\beta`$, the mask is instead a random bit $`u`$, and the prover sends the single bit $`d = \beta \oplus u`$. Written as $`\beta = d + (1 - 2d)u`$, the bit is linear in the committed $`u`$, and the proof establishes that $`u^2 = u`$. The 215 bits of the witness now occupy 27 bytes rather than 1,183.
- *A blinding column.* Glaze puts a salt on each leaf so that the values of an unopened leaf stay hidden, and the salts of the opened leaves travel with the proof. The joined form dispenses with the salts: one further column of random values, which no constraint uses, hides the unopened leaves. Its entries are the 22 coefficients of an additional polynomial, and the proof contains that polynomial's values at the same five points. There remain 17 free dimensions, along which the column can vary while what is sent stays fixed, if the padding and the masks of the proof system are adjusted to match. An unopened leaf cannot be guessed, since it varies with the column.

One parameter changes with these three. Rounding the rotation of the latent at 13 bits in place of 14 halves the inner product in the shortness test. That inner product must lie in a fixed range, its *cut*. The room freed in the range lets the cut admit directions written over a common denominator of up to 6, where Glaze's limit is 3. Each random projection is now worth more bits, and the test gets by with fewer of them.

## Steering and rotations

### Wider steering

After an attempt's commitment is opened, a public rule, the *steering*, picks its challenge in two stages. In the first, it chooses one of many offsets, moving the commitment away from the rounding boundaries. In the second, it decides for each of the few coefficients closest to a boundary whether to round it up or down. Either rounding is accepted by the verifier, whose sole demand is that the hints lead to the hashed high bits. Each choice defines a candidate challenge. The rule screens the candidates with a public test and, of those that pass, retains the one for which a public estimate predicts the fewest hints. On a small fraction of attempts it settles for the first candidate to pass, so that each such challenge stands some chance of being chosen.

In Glaze the search is kept small, at 4,096 offsets and six coefficients for 64 candidates, because there each signer steers each attempt. When the coordinator sends the challenges, the steering of all attempts falls to the coordinator, and a signer repeats it only for the attempt that is called. In this setting the search can grow to 16,384 offsets and ten coefficients, for 1,024 candidates. Thanks to the better placement of the commitments, the hints pass as often as before with wider second nonce parts $`\mathbf{y}'`$, while the centred row is held at the same width.<sup>[computed](../../code/calc/variants/glaze_joined_passes.py)</sup> With wider nonces, fewer attempts are needed.

### One rotation per block

Attempts are prepared in *blocks*, and from a block at most one attempt is released. Glaze draws rotations signer by signer and attempt by attempt. One rotation for each signer and block suffices. The traffic does not grow by a byte, and a block costs a signer one matrix expansion.

Whichever rotation is fixed, the honest directions remain independent, but within a block a cheater's attempts lose their independence. The change touches one step of the argument. There the real test passes slightly less often than the ideal one, with the gap largest after a toss that favours the cheaters. To compensate for the missing probability, the reduction biases the coin. Glaze applies this bias separately to each attempt. When a signer's rotation is fixed across a block, one bias must cover the whole block. The reduction never needs to make up for the shortfalls of two attempts jointly, as a block releases at most one attempt. It biases the coin by the sum of the block's shortfalls, and linearity of expectation holds for that sum whether or not its terms are independent.

Each parameter set has [constants of its own](../../proofs/glaze-joined.md#8-the-rows), the bound $`B`$ on the key vector and the test's level among them.

## Security argument

The argument uses Glaze's sequence of games and Glaze's lattice instances. A signature passes through four stages, and the reduction acts at each.

1. On receiving the commitments of a pool, it extracts each cheater's directions. A direction that is a short vector over a common denominator of at most 6 is read as that vector, and any other counts as a failed proof.
2. It simulates the honest proofs. The step that trades the sampling programs for exact sampling also trades the honest shortness tests for ideal ones.
3. At the toss it draws the cheaters' rotations and the honest totals block by block, from the slightly biased distribution given above. An honest total is the sum of $`E`$ and the honest scores of one attempt.
4. At a release it computes the response using only the public key.

## Cost

The two quantities behind Glaze's cost both go down. Proofs are shorter and fewer attempts go into a signature, and a signer has less to do in each call. Even so, the structure does not depart from Glaze's. The number of attempts remains exponential in the threshold, and for ML-DSA-87's verifier, proofs are still [most of the bytes received](../../code/calc/variants/glaze_joined_prices.py).

For 17 of 25 on ML-DSA-65, [Moulin in blocks](block-sessions.md) computes the test inside one circuit, sends less and works without a dealer.

The joined form does best on ML-DSA-87's verifier when combined with [a narrower key](glaze-87.md). ML-DSA-87's key sits high above the security level at which the proofs bind, and narrower widths use that margin to cut the number of attempts, at a small loss in the reduction. The goal is a different one: the public lattice estimator places the narrower key above ML-DSA-65's level and a long way under ML-DSA-87's, on an instance that is a separate assumption.

## Limits

- **Each key is tied to one form.** A key dealt for Glaze cannot be switched to the joined form later, as the deal checks each signer's part of the key at the scale of this form. For $`N \gt T`$, a dealt key works only for the signer sets listed before the deal. Glaze's [key generation](../../specs/glaze-keygen.md), a five-round protocol, can also be used for this form when $`N \gt T`$.
- **The dealer is a trusted party.** A party's tests on a deal find faults, but they miss a false part of the key of about the true length, two such parts or two shares that have been swapped, and a key with too little noise. If the random bytes behind a deal are known, so is the key. A party holds a share for each signer set and parameter set, so one mistake that delivers an honest party's share to a cheater, or encrypts it to a cheater, can disclose the key as well. None of the calls runs [the guard against it](../../specs/glaze-joined.md#8-what-the-caller-must-ensure).
- **No nonce may ever be disclosed,** whether or not its attempt was answered, because the widened nonce depends on the key. [Forms that audit](glaze-audited.md) by opening nonces work only with the widening set to zero.
- **No slack in the ranges.** With six times the inner product's cut filling $`0.998P`$, the range of its high part $`n_1`$ must end at an exact bound. With a plain range of 22 bits in its place, a fractional value wraps and moves the score by nats.
- **Large pools, lost at a restart.** The caller raises a count on disk before each start of a pool and never repeats it under one key. If a start reuses its random bytes along with its count, the coordinator alone can replay the run and read $`\kappa`$. If the random bytes that follow repeat as well, two releases on one nonce reveal the share. [A further theorem](../../proofs/glaze-lasting-repeats.md#2-chosen-bytes) covers known or chosen bytes of pool starts and signing calls, though not those of a dealer, provided that a key which only the signer holds, and which each of these draws hashes, stays secret and that the count never repeats.
- **More work for the coordinator.** It steers each attempt under the wider search, but that work is public and can be divided among cores.
- **The argument is a static, classical one,** and cloning or resetting a signer is not allowed. It does not give strong unforgeability. Beside [other deals on the same hosts](../../proofs/glaze-lasting-second.md#4-proof-of-theorem-1) the bound counts once for each deal, provided that hosts keep the rules on names and that timing reveals nothing of a public key before its deal goes ahead.

## Savings left out

These ideas are not part of the theorem. Each of them needs more rounds, waiting messages, a signer at the coordinator, or a further assumption.

- *Common positions.* Provers open leaves of their respective Merkle trees. If they all open the same positions, part of their proofs can be summed by the coordinator. That adds a round to each call, or two if the positions are tossed jointly.
- *One proof for several messages* works only when several messages are waiting at the same time.
- [*The ranked pick*](glaze-ranked-pick.md) makes one test do for several challenges of the same nonce. It adds seven rounds to each block and about a dozen to a signature, and it can be worthwhile only where nonces account for most of the bytes, as happens at 17 of 25 on ML-DSA-65.
- *A signer that tests its own nonce first* must run beside the coordinator, in a process that the coordinator cannot read. For a menu there is [a proof](../../proofs/glaze-menu.md#8-a-host-tests-first) of this option, given a premise about its random draws; in the joined form there is none.
- *Proofs [by vector OLE](glaze-cheaper-parts.md)* lower the amount a signer receives. They need LPN and a setup with each partner, and each restart repeats that setup.

## Related work

[SmallWood](../../references.md#smallwood) is the proof system in use. Glaze uses [its first version](../../specs/glaze.md#10-the-argument), with a polynomial devoted to each kind of constraint; the standalone paper already batches the two kinds together and accepts sums of products as constraints. Proofs by vector OLE, [FAEST](../../references.md#faest) among them, begin by committing to random values and sending differences later. A random bit in a large field, masked by a bit that is sent, is a [daBit](../../references.md#edabits) that only one party holds. Salted leaves are as in [Ben-Sasson, Chiesa and Spooner](../../references.md#bcs16). The other sources are credited in [the proof](../../proofs/glaze-joined.md#11-sources).
