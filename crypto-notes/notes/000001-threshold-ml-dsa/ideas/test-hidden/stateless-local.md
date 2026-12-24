# One signature per message from local nonces

Below is a sketch of a threshold signer for $`3f + 1`$ parties, four to thirteen in number, of whom as many as $`f`$ may be corrupt. Its signatures are made under one long-term ML-DSA-65 key. The signers are stateless, and a message gets exactly one signature from them. It builds on [stateless signers](../test-opened/stateless.md), [committee signers](../test-split/committee-signers.md) and [Glaze](glaze.md).

A chain can take its random beacon from this signer. The beacon value for a view is the hash of the signature on the view's number, and it can be checked publicly with the standard verifier. The hard part is the nonce. Our [stateless signers based on adders and on Gyre](../test-opened/stateless.md) derive it by secure computation among the parties, which is heavy on communication. This signer instead draws the nonce from seeds that several parties hold, and those parties can compute the same nonce without interaction. A few fixed groups of parties, each with a nonce derived from the seeds the group shares, are the signers of a small threshold scheme. A single hidden test, taken over all the groups, decides whether an attempt passes.

## Committee signers and their limits

The design grows out of the [committee signer](../test-split/committee-signers.md). A *committee* is a set of parties who share a seed. From that seed its members compute the same nonce with no messages exchanged. For that reason committee signers send few bytes. They are limited in three ways:

- the rejection test runs separately in every committee, on that committee's response, so the overall pass rate is a product of the individual rates;
- to keep signing while $`f`$ parties are silent, the scheme must have a committee for every set of $`f`$ parties that might be corrupt;
- nothing stops a coordinator from collecting several signatures on the same message.

The design below still uses shared seeds, and it is free of all three limitations. The many committees become a few groups, the separate tests become one joint test, and a fixed order of attempts means that each message ends up with one signature.

## Seeds and groups

A seed is attached to every set of $`f`$ parties and held by every party outside that set. However the $`f`$ corrupt parties are chosen, there is a seed that none of them knows.

The seeds are divided among fixed groups. A group has $`f + 1`$ *holders*, the parties who hold all of its seeds. A seed can go into a group only when no party lacking it is among that group's holders. The groups are arranged so that every set of $`f`$ parties is disjoint from the holder set of some group. This property makes the complements of the holder sets a [covering](../../terms.md#covering).

An example has seven parties and $`f = 2`$. The seeds correspond to the pairs of parties, so there are 21, and five groups do the job. The holder sets are the triple 5, 6, 7 and the four triples drawn from parties 1 to 4. For any two parties, some triple contains neither. Accordingly, the seed missing from parties 1 and 5 can go to the group whose holders are 2, 3, 4, and the seed missing from 1 and 2 to the group whose holders are 5, 6, 7. Ten groups suffice for ten parties, and eighteen for thirteen.

A bit of a group is formed by XORing one bit from each of the group's seeds. The holders compute the bit directly, and each party gets a Shamir share of it without communicating. A party that lacks one or more of the group's seeds cannot compute the bit. The *honest group* is the one containing the seed that no corrupt party knows. Its holders are all honest, and its bits are unknown to the adversary.

## Nonces and key pieces

Every group holds a single short piece of the key and plays the role of one signer of [Rime](../test-split/rime.md). From its bits on the message it samples a Gaussian nonce. Since no party makes any choice here, every holder who computes the nonce obtains the same one. There are two options for drawing the key piece. If it is drawn as a standard ML-DSA-65 key, the required MLWE assumption is the one for ML-DSA-65's lattice problems. If it is drawn as one of Rime's [Gaussian pieces](../test-split/rime-shorter.md#rebalanced-key), MLWE has to hold at other widths.

## The joint rejection test

A signer's *score*, in Glaze-style signing, is the term it contributes to the joint rejection test. An attempt passes if the scores add up to a value inside an acceptance range. Testing each group's score separately would make the pass rates multiply once more. [Glaze](glaze.md) runs a single test on the sum, which requires every score to be drawn honestly. In this design the seeds fix the scores.

That leaves a corrupt party one freedom. It could search for messages on which the nonces known to it are long, because long nonces spread the scores more widely than the test permits. This is prevented by opening a common coin first, after the message has been approved. Each nonce is drawn from the group's bits on the message, the number of the attempt and the coin together. Because the coin is a sum of values from all the seeds, no party knows it beforehand.

In Glaze each score carries a pad, which lets its test value be opened in the clear. Here the scores are unpadded. Consequently the accept bit is the one value that may be opened and the rest stays hidden, following [Moulin](one-scalar-test.md#computing-the-accept-bit-with-one-masked-opening). Hiding suffices because the seeds determine every score, even in attempts that fail.

The accept bit is computed like this. For group $`j`$, $`\theta_j`$ denotes its score minus its share of the acceptance level, rounded to a grid of ten-bit integers with wraparound. This rounding uses more of the group's bits and keeps the mean of $`e^{\text{score}}`$ unchanged, [like the rounding on committees](glaze-committees.md#the-rejection-test-on-a-grid). In place of the secret exponentially distributed random variable added in Glaze's test, this test adds a secret geometric variable $`E`$. It accepts if and only if $`E + \sum_j \theta_j`$ falls within the acceptance range.

The variable $`E`$ comes from a small circuit on shared bits. To $`E`$ the circuit adds one mask $`r_j`$ per group and a uniform value $`R`$ unknown to every party, then opens the result. After that, every group opens its score less its mask. When all the opened values are added, the masks drop out:

```math
\underbrace{E + R + \sum_j r_j}_{\text{from the circuit}} + \sum_j \underbrace{(\theta_j - r_j)}_{\text{from group } j} = E + \sum_j \theta_j + R .
```

Because $`R`$ is uniform, the sum reveals nothing. In addition, the circuit outputs a shared bit per possible value of $`R`$'s top bits, which is 1 at the true value and 0 at all others. The opened sum lets anyone list the top-bit values that put $`E + \sum_j \theta_j`$ in the acceptance range regardless of the low bits of $`R`$. Summing the shared bits for those values gives the accept bit, and only the accept bit is opened. Each attempt has its own $`E`$, $`R`$ and masks. The circuit runs on the engine of [the signer on fixed groups](../../proofs/stateless-seven.md#2-the-protocol): the masks of its gates depend on all replies so far, a party refuses a list that names an attempt twice, and all replies are checked before the output opens. Otherwise false replies reveal bits of $`E`$, $`R`$ and the masks. Since the circuit uses neither the nonces nor the key, it runs concurrently with the first three steps of a block (below).

## Checking the challenge

Because a coordinator can replay any step, and accept bits for the same nonce under many challenges would leak the key, no score is opened before its challenge is known to be correct.

An attempt's challenge is derived from its summed commitment. The coordinator computes this sum, and no party knows all of its terms. The check on it uses a random linear form:

1. The coordinator lists digests of the summed commitments. Each party hashes the whole list itself, and the hash gives the form and a weight for each attempt.
2. The holders of each group report the form's value on that group's commitments, with MACs for authentication.
3. The parties that fetch a sum, $`f + 1`$ of them, are its *readers*. They reject any entry outside $`[0, q)`$, since an entry lifted by $`q`$ keeps the form's value and changes the challenge. They test the sum on its digest, and report the challenge and the form's value on the sum. A received value is accepted only in one fixed encoding and at one fixed length, since a sum let through in another byte order gives a second challenge on the same nonce, and with it the key.
4. All parties check that the groups' values, each taken over the attempts with their weights, sum to the weighted sum of the readers' values. A party takes a value only if it computed it, if $`f + 1`$ holders or $`f + 1`$ readers report it alike, or if a proof (below) establishes it. With $`f`$ reports, or without the weights, a second challenge on one nonce passes and gives the key.

Having been fixed before the form was known, a false sum almost never passes.

## Proofs when holders disagree

A value reported alike by all $`f + 1`$ holders of a group is correct, because one of them is honest. If a holder is silent or disagrees, one of the other holders must give a *consistency proof*, a proof that the value follows from the group's bits.

The proofs cover form values and masked scores. These depend on nothing but the group's bits and its key piece, which the prover knows and of which all parties hold shares. That lets the prover run a layered sumcheck over $`\mathrm{GF}(2^{256})`$ unaided, following GKR. Masking each message with bits from the group's seeds gives all parties a Shamir share of that message to check. The masks are drawn on a hash of the whole request: the version of the rules, the message, the block, the list of digests, the challenges, the set of groups and the prover. Leave the challenges out, and two requests reveal differences of secret sums on one nonce. A party takes a proof as established only when $`2f + 1`$ parties state that it fits their shares, and the masks of the scores open only on challenges that the party has accepted.

The nonce enters the values, so the proof passes through the Gaussian sampler, and that sampler must be a shallow circuit. [Rime's sampler](../../specs/rime.md#9-the-accept-test-masks-and-the-sampler) is already shallow. A modified version of it uses a smaller table and a biased coin that involves no comparison. In this version each coefficient is a large multiple of a signed draw from a small table, plus a sum of fair bits, weighted $`1, 2, 4, \dots`$, which fill in the gaps between those multiples. Each weight goes to several bits, and the table is shaped to hold the Rényi divergence of order 4,096 from the discrete Gaussian under $`2^{-90}`$. A straightforward Gaussian table manages only $`2^{-23}`$.<sup>[computed](../../code/calc/variants/stateless_local_sampler.py)</sup> Bits come out of the sampler, and [a product in the exponent](../across/seed-engine.md#bits-and-residues) ties them to residues modulo $`q`$.

## Signing in blocks

Attempts are grouped into blocks of a fixed size, and their number is capped at a count for which the probability that all of them fail is below $`2^{-64}`$. A party answers only on a message that it approves, hashes the message itself, and refuses attempts above the cap or outside the block that the request names. Each MAC on a report names the sender, the receiver, the version of the rules, the step, the message, the block, the hash of the list of digests, the groups and attempts concerned and the values, and each sender counts once. A party joins an opening only if the conditions of the step hold for it, tests them before any MAC of the opening and, the coin apart, takes an opened value only from an opening that it joined. Without these rules the coordinator obtains a signature that nobody approved, a false accept bit, or two responses on one nonce. A block has six steps:

1. *Coin.* After the earlier blocks have all failed, the parties open the block's coin.
2. *Commitment.* Since the coordinator needs nothing beyond the sum of the groups' commitments, parties send that sum in coded parts, each of them a fraction of a vector.
3. *Forms.* Holders and readers report their form values, together with any consistency proofs.
4. *Scores.* A holder reports its groups' masked scores only after it has accepted the block's challenges. A party takes a masked score only if it computed it, if $`f + 1`$ holders report it alike, or if it is opened from a consistency proof on the challenges that the party accepted.
5. *Accept bits.* A party joins the opening of the block's accept bits once it has taken the challenges, exactly one masked score for each group and attempt, and the circuit's checked output. The MACs of this opening also name all these scores and outputs. With $`f`$ reports on a score, or with a score for a further group, a rejected attempt signs.
6. *Response.* A party sends its part of the response of an attempt in the block only if it has joined the opening of that attempt's accept bit, the bit is 1 and all earlier attempts have failed. It uses the coin and the challenge that it accepted itself. Otherwise a response leaves on a nonce that no test passed, or a message gets two signatures.

A response *combines* when it gives a valid signature, and an attempt that passed still fails if its response does not combine. A party counts this failure only if it has taken the accept bit 1 and either, as a reader, saw a response that fits the commitment but does not combine, or holds reports of $`f + 1`$ readers that say as much and name the attempt. Without the test of fit, or without the attempt in the reports, a message gets two signatures. This makes the signature that of the first attempt that passes and whose true response combines, and that signature is unique.

## Group structures for particular sizes

Under the five groups above, one silent party among seven forces consistency proofs. Seven groups improve on this. Each group's holder set is the complement of one line of the Fano plane, so it has four parties. Any two parties lie together on some line, and neither is a holder in the group formed by that line's complement. With four holders in a group, a single silent party forces no proof.

For four parties, the groups are the individual seeds, each with three holders. In this arrangement a value is always confirmed by two honest holders, and no proof is needed. The circuit can be swapped for four local tests. The resulting form is the robust committee signer, with an order imposed on its releases: a party responds only if all four tests passed, each by its own computation or by the report of two holders, all earlier attempts have failed and the block lies under the cap. Since this form uses no coin, a corrupt party can search messages offline, and progress for chosen messages is no longer guaranteed.

If signers are permitted to abort when a party does not answer, a group can make do with one holder, who always acts as prover, and $`f + 1`$ groups are sufficient. This accommodates 25 parties, eight of them corrupt. At that size, [stateless Frazil](frazil-stateless.md) works without aborts.

## Security

Consider an adversary holding all seeds except one. An honest party acts only on values that an honest party has stated, that a consistency proof has established, or that have been opened robustly. All summed commitments are checked in the random form, and the circuit is checked before its output is opened. This ensures that in all replays the honest group's nonce goes with one and the same challenge. The adversary's view of this nonce consists of its commitment, one bit and, on a pass, a response.

Following Rime, a simulator with no access to the key draws the response first, solves for the commitment and programs the hash. The hard case is rare. It arises when the scores known to the adversary are so large that they almost pass unaided. The simulator weights such attempts slightly more heavily, as in [Glaze](glaze.md#security). Weighting is simpler in this design, because nothing chosen by the adversary is part of an attempt. The next step invokes MLWE to replace the image of the honest group's key piece with a uniform vector. A signature at a hash input that the simulator never programmed is then a SelfTargetMSIS solution. At a programmed input, the true response is unpredictable until it is released. A valid signature carrying a different response would let one extract a short kernel vector of $`[\mathbf{A} \mid \mathbf{I}]`$, as in the argument for [seeded Graupel](graupel-seeded.md).

*Uniqueness* means that the adversary can produce no valid signature on a message other than the one that the signers release. It holds if that MSIS instance is hard. The instance allows some coordinates above the standard's bound, so it is MSIS at other parameters. The principal reason is that the true response may be too long to verify. The bound is a bound on attempts, and a message enters the count as soon as one honest party approves it. Expressing it as a count of $`2^{64}`$ messages calls on a lower bound for the rate at which true responses combine and, once more, on the same MSIS instance. Through this second use of MSIS, a false response cannot make a good attempt fail. The argument models the hash as a random oracle and programs it. Queries to the oracles are classical. Corruption is static, or adaptive if one accepts a loss of $`\binom{N}{f}`$.

## Costs and limits

With shared seeds no secure computation of the nonce is needed, and the design would send considerably less than the stateless signers based on adders and Gyre. The coordinator can trace a false bit or proof back to its sender, but a false response cannot be traced. The design is limited in these ways:

- *Any $`f + 1`$ parties can work out the signing key from their stored keys.* Even one wrong computation on a replayed request is treated as a corruption, the same rule as for [all stateless signers](../test-opened/stateless.md#limits). Holders and readers must therefore agree bit for bit on the nonces, scores and challenges they compute. Every software build is a new version of the rules, and the version goes into everything derived from the seeds, apart from the key pieces and their shares, which every version keeps. Leave the version out, and two builds give two responses on one nonce, and the key.
- *The design goes no further than thirteen parties.* For signing to continue with $`f`$ parties silent, a group requires $`f + 1`$ holders. Such a group can be hidden from at most $`\binom{2f}{f}`$ of the $`\binom{N}{f}`$ sets of corrupt parties. With nonces local to groups, the spread of the summed score is then at least $`\binom{N}{f}/\binom{2f}{f}`$ times the shift of the part of the key that each set of $`f`$ parties lacks, measured in widths of the whole nonce.<sup>[proof](../../proofs/stateless-local.md#1-a-bound-for-local-nonces)</sup> For 19, 22 and 25 parties, the ratio is 29, 50 and 84 respectively. Under the formula of the bound on checked inputs, proved for parties with individual parts, these ratios correspond to about 110, 3,100 and $`9 \cdot 10^5`$ attempts.<sup>[estimated](../../code/calc/bounds/local-groups.py)</sup> The number of attempts rises exponentially with the number of groups as well, and for 13, 16 and 19 parties the best coverings in [the La Jolla Covering Repository](https://ljcr.dmgordon.org/cover/table.html) use 18, 34 and 72 groups respectively. Stateless [Frazil](frazil-stateless.md) and [Yedoma](exact-stateless.md) scale to 25 parties.
- *An absent or lying party makes consistency proofs necessary* for its groups in every signature, unless groups have $`f + 2`$ holders, and these proofs are large. A signature needs $`f + 1`$ honest approvals of its message, and any member can request proofs repeatedly. To handle this, the host of each party must bound the requests of each coordinator, counted by the link on which they arrive and never by the name alone, and let approvals expire. Progress needs no clock, but it needs an honest member as coordinator. With those measures, it is guaranteed only while $`2f + 1`$ honest approvals are unexpired and the honest coordinator's bound has not run out.
- *The argument programs the hash.* By contrast, the signers based on adders leave it unprogrammed and reduce to a stock signer.
- *A dealer sets up the keys* and tests each piece, and also a sum over all pieces, a value held by no party. If the test of the sum is left out, signatures need more attempts. The dealer draws the keys of the MACs apart from the seeds, since a party that could derive another pair's key could obtain two responses on one nonce, and the key. Resharing is not addressed.
- Constant-time code is mandatory for table draws, counts and consistency proofs.

[Seeded Graupel](graupel-seeded.md) achieves the same goal with encryption instead, under a problem for which no reduction to the standard's lattice problems is known.

## Use as a random beacon

Every step except the last can be done before the view. The first honest response is enough to compute the beacon value, so the last step has to wait for the view's certificate. Accordingly, each party includes its part of the response in the vote after the certificate. This puts the beacon value one vote behind a BLS beacon value. When the first response does not combine, it arrives some rounds later.

Verification is public and needs an unmodified verifier and a single key. Under any one version of the protocol's rules, uniqueness holds. Consequently, apart from the dealer, biasing the value requires the stored keys of $`f + 1`$ parties or a change of rules. [Varve and some of the other beacon designs](../seeds/seeds.md) use shorter votes and output their value the moment the quorum forms. Their verifiers, however, depend on tables or rows published beforehand.

## Related work

The starting point of this design is the technique of [Cramer, Damgård and Ishai, 2005](../../references.md#pw-prss), replicated seeds, which the threshold Schnorr scheme [*Arctic*](../../references.md#arctic) uses to derive its nonces. The placement of groups on a covering comes from [Micali and Sidney, 1995](../../references.md#ms95) and [Benhamouda et al., 2021](../../references.md#gprss). Short key pieces combined with rejection are modelled on the threshold lattice schemes [*Finally!*](../../references.md#finally), [*Mithril*](../../references.md#mithril) (nonces drawn from a ball) and [*Pebble*](../../references.md#pebble) (Gaussian nonces). A variant of Glaze for three stateful signers, [Glaze on committees](glaze-committees.md), also does without the proofs of scores, since seeds determine them. As in [*MuSig-DN*](../../references.md#musig-dn), the consistency proof shows that a nonce is derived from its seeds. It is built from [GKR for data-parallel circuits](../../references.md#thaler13) together with [proofs on shared data](../../references.md#bbcgi19).
