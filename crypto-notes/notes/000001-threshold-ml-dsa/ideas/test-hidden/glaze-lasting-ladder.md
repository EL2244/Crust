# Glaze with a lasting engine key: toward ML-DSA's own assumptions

This page studies how far Glaze with a lasting engine key can move toward the assumptions of ML-DSA itself, and what each change costs. It extends [the lasting engine key](glaze-lasting-pool.md) and [commitments by one sample](glaze-lasting-samples.md).

A Glaze signer draws its nonce locally and proves its inputs well formed; on those inputs the group runs one joint rejection test. Glaze does without helpers and without an honest majority. Before signing, a multiparty preprocessing protocol generates the preprocessed randomness that the joint test consumes.

In the variant with a lasting engine key, the preprocessing works under a secret distinct from the signing key, the [engine key](../../terms.md#engine-key) (below, the preprocessing key), which is generated once for each signing key. Each party stores its shares of the preprocessing key and of its square, the list of products of pairs of the key's elements. Randomness for each signing session is drawn from this stored state. Any 17 of 25 can then sign under a long-term signing key, without FHE, even if sixteen of them are corrupt. Each commitment to a value is a single module-LWE sample.

## Assumptions of the base design

[Our classification](../ground/assumptions.md#the-rungs) groups assumptions into rungs according to how far they are from the standards:

- Rung 1: ML-DSA itself, with ML-KEM and SHA-3.
- Rung 2: ML-DSA-65's own lattice problems.
- Rung 3: the same problems at other sizes or distributions.
- Rung 4a: other studied problems, including ring-LWE and LPN.
- Rung 4b: premises for which no reduction is known.

Each design is [placed twice](../ground/assumptions.md#the-rungs). Its core, the assumptions needed for the distribution of the signature, stands on one rung; its machinery, the assumptions behind the generation of preprocessed randomness, proofs and channels, stands on a second.

This design is a long way from the standards on two counts:

- The machinery is on rung 4a. The setup forms the square of the preprocessing key by homomorphic multiplication in a large ring, and ring-LWE underlies this step.
- The core is on rung 3. The signing key is Gaussian. By its widths we mean the standard deviations of the coefficients of its two parts $`\mathbf{s}_1`$ and $`\mathbf{s}_2`$ that are left once the corrupt parties have everything the proof gives them. They are $`(1.0, 0.663)`$ for our wider key and $`(0.7, 0.45)`$ for [the narrower key](glaze-narrower-key.md). Neither pair is used by any standard.

We weigh three changes:

1. Taking out the ring, with a signature costing what it did. The machinery ends up on rung 3.
2. Putting the machinery on the standard's own instance. It stays on rung 3.
3. Dispensing with the separate assumption on the key, on the grounds that a sufficiently wide Gaussian is close to a stock key (one of unmodified FIPS 204) plus noise. The core reaches rung 2\*, defined below. The cost of this change turns on the number of signers.

<a id="on-ml-dsa-65s-verifier"></a>
The first change is also possible under ML-DSA-65's verifier. It relies on [a menu by the number present](glaze-menu.md), a form of Glaze whose key picks its parameter set according to the number of signers. The menu works with this setup on [marks](glaze-lasting-hardened.md#setting), records on disk that a partner failed a test, and also when links held in memory replace these marks. This replacement is made by [the hardened key](glaze-lasting-hardened.md), a form of the long-term key that does away with several of its limits. Links in memory take [an anchor](glaze-lasting-hardened.md#a-public-anchor-for-the-engine-key), a list of public samples of the preprocessing key. With such links, [the proof for the menu](../../proofs/glaze-menu-modules.md#1-setting) assumes two counts that no step maintains, so the caller keeps them. For the life of the key, no pair starts more than $`2^{10}`$ or $`2^{20}`$ links in either direction. No pair makes or renews the base of its oblivious transfers more often than that in both directions combined, failed starts being counted in both counts. Under an anchor, corrupt parties can make a store with each honest party separately. The caller therefore also [caps its starts of setups and joins](../../proofs/glaze-menu-modules.md#5-limits), at 113 for 17 of 25, which keeps the number of stores below $`2^{10}`$.

## Multiplication from module-LWE samples

The preprocessing key is a module-LWE secret of 32 elements of ML-DSA's ring, independent of the signing key. Its square has 528 entries, which correspond to the pairs of elements, including the pairs of an element with itself. Computing the square means multiplying hidden values. No ring is needed for this. Two lists of module-LWE samples suffice, under a public matrix $`\mathsf{B}`$ common to all parties.

Start with two parties, one holding a short value $`x`$ and the other a short value $`y`$. During the setup, these are pieces of two elements of the preprocessing key.

The first party places $`x`$ in the first entry of a vector $`\mathsf{X}`$ and fills the other entries with fresh short values that hide $`x`$. It publishes $`\mathsf{L} = \mathsf{B}^\top\mathsf{X}`$ plus noise.

Symmetrically, the second party puts $`y`$ in the first entry of a vector $`\mathsf{Y}`$. It publishes $`\mathsf{R} = \mathsf{B}\mathsf{Y}`$ plus noise, minus $`\Upsilon y`$ in the first entry, for a large scaling factor $`\Upsilon`$. This first entry is the one paired with $`x`$ in an inner product with $`\mathsf{X}`$. These choices give

```math
\langle\mathsf{L}, \mathsf{Y}\rangle - \langle\mathsf{X}, \mathsf{R}\rangle = \Upsilon xy + \text{noise} .
```

The terms in $`\mathsf{B}`$ drop out, as $`\langle\mathsf{B}^\top\mathsf{X}, \mathsf{Y}\rangle`$ and $`\langle\mathsf{X}, \mathsf{B}\mathsf{Y}\rangle`$ are equal. The leftover noise is each sample's noise times the other party's vector, which keeps it well below $`\Upsilon`$ when all of these are short. The first inner product can be computed by the party holding $`y`$ and the second by the party holding $`x`$, and the two results are additive shares of $`\Upsilon xy`$ plus noise. Division by $`\Upsilon`$ followed by rounding recovers $`xy`$. As a scalar check, $`\mathsf{B} = 7`$, $`x = 2`$, $`y = 3`$, $`\Upsilon = 100`$ and noise 1 on both sides give $`\mathsf{L} = 15`$ and $`\mathsf{R} = 21 - 300 + 1 = -278`$. The difference is $`15 \cdot 3 + 2 \cdot 278 = 601`$, which rounds to $`xy = 6`$.

**The multiparty case.** An element of the preprocessing key is the sum of one piece from each party. Samples are additive, and the protocol exploits this. For each of its pieces a party publishes two samples, an $`\mathsf{L}`$-sample in the role of $`x`$ and an $`\mathsf{R}`$-sample in the role of $`y`$. The coordinator adds these into a sum $`\mathsf{L}`$ and a sum $`\mathsf{R}`$ for each element, giving 64 sums in total.

The expression is linear in $`\mathsf{X}`$ and in $`\mathsf{Y}`$. This linearity lets each party compute its term for any product of two elements from two of the sums and its vectors, and summed over the parties the terms come to $`\Upsilon`$ times that product, plus noise. From the sums, a party subtracts its own samples, and it multiplies its own two pieces directly. In this way no product of two of its own secrets is ever opened under a mask too narrow to hide it.

The noise is removed at the total, the one place where rounding applies:

1. For each coefficient of a product, $`T`$ parties add to their terms two secret masks: $`\Upsilon`$ times a wide value, and another value that hides the noise.
2. The coordinator adds up the terms, each of which arrives under a pad that cancels in the sum.
3. Each party divides the sum by $`\Upsilon`$ and rounds.

The opened value is the product plus the wide values. Each owner of a wide value keeps that value's negation, and these negations, with the opened value, are additive shares of the product. Next, the parties convert the shares of the preprocessing key and of its square to Shamir shares, and each of them commits toward its partners to its Shamir share of the key. A second matrix of codewords is small and is committed at the beginning with the matrix of the proof below. It [ties these committed shares](../../proofs/glaze-lasting-setup-modules.md#4-lemmas-and-theorem) to the key that the pieces sum to.

Each pair of parties gets its base oblivious transfers from products of the same kind, on samples that one party hands to the other. The party that receives such samples tests their projections itself.

**Security against malicious parties.** Built on LWE, this inner-product computation is secure only among parties that follow the protocol. An honest party's term contains products of its secrets with the others' noise and of its noise with their secrets, and the masks added before opening are sized for short values. Long noise from a corrupt party would make the honest party's term reveal its secrets.

The protocol guards against this. No party sends a term, or any other product of the setup, until all parties have proved that the secrets and the noise of their samples are short and all these proofs have passed. A refused proof ends the run. A party commits to its secrets by hashing them, encoded in one matrix of codewords, in the manner of Ligero. After committing, it opens random projections of secrets and noise, each under a mask, and proves the linear relations that underlie them.

For the samples of the preprocessing key, projections are opened summed over all parties and never one party at a time. The resulting bound is on the total of the other parties' pieces and on no one piece, and an honest party's term depends on exactly that total.

A corrupt party has at most $`T - 2`$ accomplices, fewer than the $`T - 1`$ partners that receive each proof, so the proof of any corrupt party reaches an honest party.

Nothing changes in the signing sessions, as the stored state has the same fields as before. Against an adversary that queries the hash classically, and in [the late form](glaze-lasting-pool.md#the-late-check) at degree 256, the only form that this setup serves, the theorems of the lasting engine key [hold on these stores](../../proofs/glaze-lasting-setup-modules.md#4-lemmas-and-theorem), without a ring-LWE term.

The setup brings in its own module-LWE instance of rank 18, made up of the fresh values that fill $`\mathsf{X}`$ and $`\mathsf{Y}`$. A rank this low is enough because the instance's errors are very wide. A run of the setup uses this instance many times, which is the reason for a cap of $`2^{10}`$ on the number of starts, failed ones included.

## The machinery stays on rung 3

Once the ring is taken out, the machinery is module-LWE in ML-DSA's ring, apart from ML-KEM, ML-DSA-87 in key generation, KMAC and random oracles. It works with one instance for the preprocessing key, one for the secrets that the parties commit to, and one of rank 18 that belongs to the setup. Rung 2 calls for the instance that the standard defines. Ours depart from it in their secrets, their errors, their number of samples and their size:

- The secrets can be brought close to the standard's. Using [the normal form of module-LWE](../../proofs/glaze-lasting-instances.md#2-the-secret-is-free), one can base the security of an instance whose secret is distributed like its errors on the same instance with a secret from any distribution a reader trusts, the standard's included. The preprocessing key has this property. The secrets the parties commit to do not have it, their errors being far wider. With a shared rank of 43 or 44, for a setup among all parties, at most 26 signers and no hardened form or menu, the proof can still [end at one instance](../../proofs/glaze-lasting-instances.md#2-the-secret-is-free) instead of the three.
- It is also possible to bring errors close to the standard's. A discrete Gaussian that is wide enough is [bounded](../../proofs/glaze-lasting-instances.md#3-errors-that-hold-stock-values), up to a factor close to 1, by the sum of at most three values uniform on $`[-2, 2]`$ (as in ML-DSA-87) and an independent offset. If the constants are made wider, the proof ends at stock secrets and at errors that are sums of three such values, for sessions with [carries and tossed projections](glaze-lasting-samples.md#six-optimisations-of-the-preprocessing-session) and with no anchor, hardened form or menu. The lattice estimator has no entry for this instance. With this many samples, linearisation would break a lone value. The same bound is used in the sketch on samples below.
- The number of samples can be made to approach it in a [sketch](../../proofs/glaze-lasting-steps.md#4-hints-in-both-directions-and-many-samples-from-few), subject to a new cap on sessions and to [session identifiers drawn jointly](glaze-lasting-hardened.md#quantum-random-oracle-queries). The more samples, the larger the overhead. At $`2^{44.7}`$ samples, the errors of the preprocessing key widen from 3.2 to $`2^{26}`$, its modulus rises with them, and its rank has to cover a loss of 49 bits. These figures are for the preprocessing key alone, and the sketch does not size the secrets that the parties commit to.
- The size cannot approach it. No product of two 44-bit values may wrap, which forces a large modulus. For the preprocessing key and the secrets of the parties, the noise is then [2<sup>−130</sup> of the modulus or less](../../code/calc/variants/lasting_instances_limits.py), compared with $`2^{-22}`$ in ML-DSA.

A reduction might attempt to build our samples from the standard's instances through one linear map, for example a modulus switch that rounds first. For the class of such maps that the proof defines, [it cannot get](../../proofs/glaze-lasting-instances.md#4-where-known-routes-to-rung-2-stop) the ratio of noise to modulus this small for as many values as the stored state must provide. At such a ratio, the standard's instances leave the map almost no freedom in its output, and they hold too few bits of entropy. We find no room for a masked product at the modulus the standard specifies. Neither finding rules out an approach of a different kind.

One alternative gets the randomness for the test [from oblivious transfer](glaze.md#preprocessing-by-oblivious-transfer), whose base transfers reduce to the MLWE instance of ML-DSA-65. It comes with two disadvantages:

- If the base transfers are run once per key, the randomness comes from pools, each of which belongs to one signer set. That is practical only for a set that signs often.
- The proof calls on the standard's instance many times over for each pair of parties with an honest member. By [a count of these uses](../../code/calc/variants/lasting_instances_limits.py), among 25 parties with sixteen corrupt the bound would end up 16.5 bits below ML-DSA-65's level after one setup.

This alternative goes no further than a sketch. Four steps are outstanding: base transfers whose ends are stored on disk under the rule on signer records, the proof of the form on transfers using such links instead of fresh base transfers, the two-stage coin for the parameter sets and keys of this design, and base transfers at ML-DSA-87 sizes.

## The core on ML-DSA-87's problems

ML-DSA-87's problem is harder than ML-DSA-65's by a wide margin, which leaves a group aiming only at ML-DSA-65's level with bits to spare. We spend them on a *lift*, a proof that treats our Gaussian key as an honestly generated ML-DSA-87 key plus independent noise. [Pingo](pingo-87.md) also uses a lift, in its form for ML-DSA-87.

Each coefficient of an ML-DSA-87 key is uniform on $`-2, \dots, 2`$, a set holding one value from each residue class modulo 5, and has standard deviation 1.41. A discrete Gaussian that puts equal weight on its five classes is distributed exactly as such a coefficient plus independent noise. In a wide Gaussian the class weights are already almost equal, which lets the proof treat it as this sum at a loss that shrinks as the width grows.

A key is said to be *lifted* if it is wide enough that the spare bits can absorb the loss of [the lift](../../proofs/sums.md#3-from-a-gaussian-piece-to-ml-dsa-65s-own-instance). The linked section states the lift for the nine classes of ML-DSA-65, and modulo 5 the argument is identical. The widths used are 2.7 for $`\mathbf{s}_1`$ and 2.055 for $`\mathbf{s}_2`$. According to [the formula for the class weights](pingo-87.md#a-standard-coefficient-inside-a-wide-gaussian), the weights then differ from 1/5 by at most about 0.6% and 7%.

For the proof, this form has to hold in the part of the key missing from the corrupt parties. Such a part arises in two ways of sharing the key:

- [Replicated pieces](../test-split/rime.md) write the key as a sum of pieces, each held by all parties outside one set of $`T - 1`$, so that any set of $`T - 1`$ parties is missing a piece.
- [Small groups](glaze-group-keys.md) divide the parties into groups, here of four or five, and within each group the parties share a seed. A set of $`T - 1`$ is missing the seeds of the groups disjoint from it.

Conditioned on everything the proof hands to the corrupt parties, the hidden part of each sharing is a discrete Gaussian with a known centre (for small groups, [up to a factor very near 1](../../proofs/glaze-group-keys.md#3-what-stays-hidden)). The lift applies to such a distribution. Once the lift is applied, the core reduces to the problems on which ML-DSA-87 is built. The verifier is ML-DSA-87 precisely as specified, and the group targets the level of ML-DSA-65. No reduction from the problems of ML-DSA-65 to those of ML-DSA-87 is known to us, and the rung is marked 2\* to note this gap.

**Cost.** A lifted key has about three times the width of our wider key $`(1.0, 0.663)`$, and the attempt count rises exponentially with the width. Of 17 signers, it may be that only one is honest, and that signer's nonce must then hide all of the hidden part. [More signers](glaze-more-signers.md) ease this, as several honest nonces then split the hiding between them. We consider the lifted key only as a short-lived form, for 2<sup>44</sup> attempts by each party, attempts that no party keeps count of.

Before the lift, a reduction might also change the basis of the standard's instance to move more of the key's weight onto its wider part. We have no change of this kind that makes the key narrower. If all $`N = T`$ parties must sign, no lift is needed, because each party can hold a piece distributed like an honestly generated key.

Here is how the lifted key, at exactly 17 signers, compares with designs whose core is on rung 1 or 2:

- A set that signs often is better off with [Moulin in blocks](block-sessions.md), which works with the standard's key and ML-DSA-65's verifier.
- When a new set signs for the first time, Moulin in blocks and [unaided Moulin](moulin-unaided.md) first run a preprocessing for that set, which the lifted key's stored state spares. Their keys are long-term, whereas the lifted key is a short-lived form for $`2^{44}`$ attempts.
- [Graupel](graupel.md), which uses FHE, sends a great deal less than either form of Moulin.

**Without preprocessing.** In [earned responses](../test-split/rime-earned.md) each nonce is tested locally, which places their machinery on rung 1, and their keys admit the same lift. For a short-lived form, sized for $`2^{44}`$ uncounted attempts by each party, two more changes reduce the cost:

- The spare bits of ML-DSA-87 go partly to the lift and partly to a looser test.
- If all parties sign, only the sum of the honest parts has to be spread evenly over the classes modulo 5. Among 25 parties with at most sixteen corrupt, that sum has nine or more parts, which lets each party's coefficients be confined to three values. A single part of three values misses two of the five classes, so the change rests on many honest parts and does not hold beside 24 corrupt parties. Each run of key generation includes a check of the key, which must pass before the key signs.

This cheapest key works only when all 25 parties sign, so one absent or lying party stops it.

## Limitations

- The margin of the lifted key is thin. It passes verification as an ML-DSA-87 key but does not offer ML-DSA-87's security, because most of the spare bits go to the lift and the key targets only the level of ML-DSA-65. The bound has the number of key generations as a factor, and each time that number doubles, one more bit is lost. No party counts the attempts made under a lasting engine key. The bound is valid for $`2^{44}`$ such attempts from each party. Beyond that count, [the loss in bits doubles with each doubling of attempts](glaze-sized.md#limits). A lifted key already spends several bits on attempts at the count, so one or two doublings take it below ML-DSA-65's level. The lift is stated for classical queries and leaves no room for guessing the corrupt set. The hardened key relies on such a guess to handle later corruption.
- A key set up in this way must never go through a setup of a different form, whether earlier or later. It must also never run a pool on session keys, whether that pool brings the ring back or runs [on modules](../../proofs/glaze-modules.md). No theorem covers a key that has run this setup and either of these. No step tests this rule; keeping to it is [a duty of the host](../../proofs/glaze-lasting-setup-modules.md#5-rules-and-limits). As no other form may serve the key, a veto, a spoiled square, a mark, a lost party or the cap on setups can end a key in use. A dealer or the coordinator alone can spoil the square while all parties store it, so trial pools must sign before the public key is put to use.
- The limits of [the lasting engine key](glaze-lasting-pool.md#limits) and of [commitments by one sample](glaze-lasting-samples.md#limits) stay. Under a menu, [its limits](glaze-menu.md#limits) and [those of its proof on this setup](../../proofs/glaze-menu-modules.md#5-limits) hold too, and on ML-DSA-65's verifier the level bears one run of key generation and $`2^{44}`$ attempts by each party. Earned responses under the lift keep [the limits of that design](../test-split/rime-earned.md#limits). Signer records and the counts of setups, of pool starts and of runs of key generation must never roll back, and memory must never be cloned or reset. A process that has been cloned leaks the key. This setup and the clone-tolerant log have not been combined in any proof.
- One corrupt party can abort every run of the setup while escaping identification. All runs reuse the setup's rank-18 instance, so each failed run eats into the margin.
- The proofs take static corruption, and reading the log of hash calls restricts them to classical hash queries. Forms that have to withstand quantum queries leave the preprocessing on ring-LWE.
- The margins are estimated, for sizes that appear in no standard.

## Related work

The multiplication from two samples is adapted from the non-interactive inner product of [Couteau and Zarezadeh, 2022](https://eprint.iacr.org/2023/072), later reframed as a special case of [non-interactive multiplication](../../references.md#bdss25). [QuietOT](../../references.md#quietot) supplied the model for the ring-based setup. Over LWE, both are secure only against semi-honest parties. Over LPN, proofs of low noise have given the inner product security against malicious parties. Over module-LWE, the same role is played here by the proof that samples are short.

The shortness proof pairs [Ligero](../../references.md#ligero) with masked openings of random projections, in the manner of [Lyubashevsky, Nguyen and Seiler](../../references.md#lns20), [Gentry, Halevi and Lyubashevsky](../../references.md#ghl22) and [Lyubashevsky, Nguyen and Plançon](../../references.md#lnp22). Shares are distributed in the setup with the technique of [Damgård and Nielsen](../../references.md#dn07). Freedom in choosing the secret is [the normal form](../../references.md#acps09) of Applebaum, Cash, Peikert and Sahai. The lift derives from [Bai et al.](../../references.md#blrsss18) and [Hint-MLWE](../../references.md#klss23). [Glaze on modules](../../proofs/glaze-modules.md) runs its preprocessing over module-LWE and reaches rung 3, with each pool restricted to one signer set. Mechanisms are listed by rung in [the classification of preprocessing](preprocessing-ladder.md).
