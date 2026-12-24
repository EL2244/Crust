# Glaze keys from seeds of small groups

The subject here is a key for [Glaze](glaze.md) drawn from seeds that pairs, triples or slightly larger groups share, when all signers but one are corrupt. Readers are assumed to know the description of Glaze.

In Glaze a signer responds with its nonce plus the challenge times a short vector, its *rest*. The joint rejection test decides if the nonces hide these products well enough for the response to be released. The number of attempts (one nonce used with one challenge) grows exponentially with the length of the rest, which is why rests must be short.

Glaze obtains short rests through *replicated pieces*. With $`m = N - T + 1`$, the key is a sum of short pieces indexed by the sets of $`m`$ parties, each piece known to all members of its set, so any $`T - 1`$ corrupt parties miss at least one piece. A signer's rest is its share of the pieces for the signer set. The catch is the number of seeds. At 17 of 25, $`m = 9`$. A party holds a seed for each set of nine that it is in, which makes $`\binom{24}{8}`$ = 735,471 seeds. [A key on two blocks](glaze-block-keys.md) cuts the number of seeds sharply but doubles the variance of the rest.

In Glaze one vector has two roles, and here each role goes to a different vector. A signer responds with a conventional Shamir share of the key, which may be long. The rejection test looks at another vector, the rest, which the signer computes from a few seeds and which changes with the set of absent parties. The signer hashes its seeds with *labels* that name the absent parties, and in this way one seed gives a fresh value for each pattern of absence. Only small groups, say triples, receive seeds. With triples at 17 of 25, a party is in $`\binom{24}{2}`$ = 276 of them and holds a seed for each.

## Separating the test from the response

Any two parties have a common seed, their *pair key*. Masks drawn from pair keys hide each response as it is sent. They cancel in the sum, and the sum of the responses is all that can be seen. That is why a Shamir share, multiplied by its Lagrange weight, can take the place of a short share. *Threshold Raccoon* does the same.

Several conditions apply to the rests. Here $`\mathbf{x}^{(i)}`$ is the rest of signer $`i`$ and $`\mathbf{s}`$ the key. Conditioned on a pass of the rejection test, the nonce of signer $`i`$ is centred on $`-c\mathbf{x}^{(i)}`$ (minus the challenge times its rest). The weighted Shamir shares sum to the key, which puts a term $`c\mathbf{s}`$ into the summed response. The signatures of a signer set $`S`$ end up centred on $`c(\mathbf{s} - \sum_{i \in S}\mathbf{x}^{(i)})`$, and many of them reveal that vector.

Nothing requires this vector to be zero. It must be short enough to pass the verifier's bounds, and arranging that is easy. It must not reveal the key, even to someone who knows the vectors of all signer sets and what $`T - 1`$ parties hold. The rests are still a short sharing, which brings them under the [lower bound on short sharings that local nonces induce](../walls/short-shares.md#leakage-of-short-sharings) in the same way as Glaze's pieces. The one advantage is that rests need not be stored, and they need not be the values that the signers add up.

## Rests as weighted copies of the key

The security argument fixes at the start what the adversary is handed, and then shows that signatures disclose no more than that.

Consider independent random vectors of large width, and suppose the adversary is handed the difference between each vector and the key. These differences exist only inside the security argument, and no message of the protocol carries them. They pin down everything except one degree of freedom, a joint shift of the key and of all the vectors. Seen this way, each vector is a noisy *copy* of the key and an independent measurement of it. The copies combine as measurements do, by adding precisions: the inverse of the key's residual variance is the sum of the copies' inverse variances.

Each rest is a weighted sum of copies. If the weights that the honest signers put on the hidden copies sum to one, the key cancels out of what signatures disclose, and the honest rests add to the key plus values already handed to the adversary.

**An example at 2 of 3.** Let party 3 be corrupt. Party $`i`$ draws its copy $`n_i`$ from its seed, and the pair $`i, j`$ draws $`n_{ij}`$ from the pair key of $`i`$ and $`j`$. The key is half the sum of the $`n_i`$. Party 3 knows $`n_3`$, $`n_{13}`$ and $`n_{23}`$. The hidden part of the key is $`s^\ast = (n_1 + n_2)/2`$. The three hidden copies are $`n_1`$, $`n_2`$ and $`n_{12}`$, and each is $`s^\ast`$ plus a difference handed to the adversary.

A signer's rest is half the copy from its seed plus half the copy from the pair key it shares with the absent party.

- Signers 1 and 3, with party 2 absent. The rest of party 1 is $`(n_1 + n_{12})/2`$. Both copies in it are hidden and carry weight one half each, which puts exactly one $`s^\ast`$ into this rest.
- Signers 1 and 2, with party 3 absent. The copies $`n_{13}`$ and $`n_{23}`$ are known to the adversary. In the two rests the hidden parts are $`n_1/2`$ and $`n_2/2`$, and together they amount once more to one $`s^\ast`$.

A rest's length is measured by its *factor*, the rest's variance over the key's residual variance. The smaller the factor, the fewer the attempts. The variances of the copies can be chosen freely. Up to a common scale, the factor is smallest when a party's copy has variance $`2 + \sqrt{2}`$ and a pair's has $`1 + \sqrt{2}`$. For the three hidden copies this gives inverse variances of $`(2 - \sqrt{2})/2`$ for $`n_1`$ and $`n_2`$ alike and $`\sqrt{2} - 1`$ for $`n_{12}`$. Their sum is 1, so by the combination rule the key's residual variance is 1 as well. A rest has variance $`(3 + 2\sqrt{2})/4`$, giving a factor of 1.46 after rounding.

**General thresholds.** With $`T - 1`$ parties corrupt, $`m = N - T + 1`$ parties are honest. A copy belongs to each set $`Z`$ of $`z \le m`$ parties. That copy enters a member's rest, with weight $`1/(z\binom{m}{z})`$, when none of the other members of $`Z`$ signs. For 2 of 3, $`m = 2`$ and both weights equal one half. The key is the sum of the copies belonging to single parties, weighted $`1/m`$ each. Every subset of the absent parties contributes one copy to a rest, which gives $`2^8`$ = 256 copies at 17 of 25.

The following argument shows the weights are right. Suppose $`t`$ of the $`m`$ honest parties sign, and single out one of those signers. The hidden copies in its rest are those of the sets $`Z`$ of honest parties in which it is the sole signer. Order the $`m`$ honest parties at random. The weight of $`Z`$ equals the probability that the parties before our signer are exactly the other members of $`Z`$. Adding these weights over all such sets gives the probability that our signer comes first among the $`t`$ signers, equal to $`1/t`$. Each honest rest therefore contains the hidden key divided by $`t`$, and between them the $`t`$ honest rests contain it once. The argument goes through for each value of $`t`$, so it holds for every signer set of size $`T`$ or more.

## Copies from seeds of small groups

A copy for $`Z`$ must be derived from a seed known exclusively to the members of $`Z`$. If every set of $`m`$ parties had a seed, the seed count would be that of replicated pieces again. To avoid that, seeds go only to groups of $`h`$ parties, where $`h \le m`$ is small: pairs, triples or groups of four.

- A singleton's copy comes from a seed that no other party knows.
- A set with between 2 and $`h`$ members hashes together the seeds of every group of $`h`$ that contains it and derives its copy from the hash, under the set's label. Since $`m`$ parties are honest, a set with only honest members is contained in some all-honest group of $`h`$, and the coalition does not know that group's seed.
- A set of more than $`h`$ parties orders its members around a circle. Runs of $`h`$ neighbours, the *windows*, each derive a copy from their group's seed under the label $`Z`$. As its copy for $`Z`$, a member takes the mean of the copies of the windows of $`Z`$ that include it. These windows have no connection to the window in Glaze's test.

Windows begin every $`\gcd(z, h)`$ positions. When the groups are triples, a six-member set gets two adjacent windows and a four-member set gets four overlapping ones. For a large set this amounts to about $`z/h`$ independent copies instead of one, and every additional copy reduces the variance left in the key. With variances chosen optimally, the factor is

```math
\frac{1}{m}\Big(\sum_{z=1}^{m}\frac{1}{\sqrt{\min(z, h)}}\Big)^2 .
```

Without shared seeds ($`h = 1`$) the factor equals $`m`$, which comes to 9 at a threshold of 17 of 25. Small values of $`h`$ put it near $`m/h`$, at about 3.7 for triples. If groups of every size up to $`m`$ receive seeds, it is 2.46. Copies of pairs and triples can also serve several signers at once, under [weights fixed for each size of signer set](../../proofs/glaze-group-keys.md#2-the-key). At 17 of 25 this lowers the factor to 3.60 for triples and to 2.40, Glaze's factor, for groups of every size up to $`m`$.

As a benchmark, look at rests that are linear in independent draws, where each draw is known to at most $`h`$ parties and no public vector is subtracted. The *least factor on small groups* of this class is the optimum of [a small convex program](../../proofs/glaze-group-keys.md#1-the-least-factor-on-small-groups), which [a script](../../code/calc/variants/group_keys_bound.py) solves. Its value is between $`m/h`$ and the formula above, and it converges to the formula as $`T`$ increases with $`m`$ fixed. When $`h = 1`$ it equals $`m`$. Our keys are close to this least factor. That said, independent seeds with no public vector fall short of the best sharing that a dealer can distribute.

## Key generation

The parties run the five key-generation rounds of Glaze, using seeds for groups of $`h`$. Each party proceeds as follows.

1. *Part.* The party divides its own copy by $`m`$, the weight carried by one party's copy, and rounds the quotient to integers at random. The outcome is the party's *part*, and the key is the sum of all parts.
2. *Key check.* Following Glaze, the party tests each of its rests, of which there is one for every signer set it may join, before the key is final.
3. *Shares.* The party deals Shamir shares of its part. With $`T - 1`$ of the shares derived from the seeds that it shares with their receivers, it transmits only $`N - T`$, each under a cover derived from the same kind of seeds. The saving is known, and is reviewed in [*ATLAS*](../../references.md#atlas) (section 2.4).
4. *Image.* The party opens the *image* of its part under $`[\mathbf{A} \mid \mathbf{I}]`$, blinded by masks that cancel in the total. The sum of the images is the public key.

All weights are exact fractions, and every rest is rounded to the scale on which Glaze's programs already operate.

## Security

The argument parallels Glaze's and is built around the construction above. Where a copy's set is made up only of honest parties, the adversary receives that copy with the honest part of the key subtracted. Copies outside that case are handed over in full. The copies can shift with an integer key, their grid containing the integers. How the key is split among the parts stays hidden behind their random rounding. Hidden from the adversary at this point is the honest part of the key, a discrete Gaussian of known centre whose width is no less than that of a key with an MLWE instance of the required hardness. Any honest rest equals a known vector plus this hidden key divided by $`t`$, and the honest signers' weighted Shamir shares sum to the hidden key plus a known vector.

For the last step, the reduction is to MLWE with continuous errors. The real-valued error of an MLWE sample acts as the leftover degree of freedom, a joint shift of the key and all the copies. This places the core's security on that problem (rung 3, MLWE at another distribution) and SelfTargetMSIS. Glaze's machinery is reused for everything else (rung 4a), with ML-KEM and ML-DSA-87 in key generation. Corruption is assumed static, the adversary is classical, and no trust is placed in the coordinator. [The theorem](../../proofs/glaze-group-keys.md#4-the-theorem) covers fourteen parameter sets, with key generation or a dealer, under Glaze's premise on programs. Other sizes need parameter sets of their own.

The verifier is ML-DSA-87 exactly as standardised, matching Glaze at these sizes, except for one parameter set at 13 of 19 on ML-DSA-65. Despite the ML-DSA-87 verifier, [the estimated security level](../../proofs/glaze-group-keys.md#5-prices) is about that of ML-DSA-65 rather than category 5. When ML-DSA-65's verifier is used at 17 of 25, the longer rests of small groups need [hundreds of attempts or more](../../code/calc/variants/group_keys_costs.py) for a signature, and the proof has no parameter set there.

## Cost

A party holds hundreds of thousands of seeds under replicated pieces and a few hundred under small groups. Key generation sends substantially less as well. For a new signer set, a rest is formed from a few hundred draws, while replicated pieces need more than a million. The drawback is that rests are longer, so that a signature needs more attempts and more bytes. Most of that difference is won back by larger groups. At 17 of 25, triples send [fewer bytes than two blocks](../../code/calc/variants/group_keys_costs.py) and use fewer seeds than [two blocks need](../../code/calc/variants/block_keys_key.py). In their favour, two blocks keep shares short and confine the key check to a much smaller number of rests. On the downside, a rest on two blocks reads more vectors.

None of Glaze's costs for a new signer set go away. The key check spanning all sets is lengthy. Before signing, a signer set still needs Glaze's pool, or a set-up that replaces it, like the one for [a lasting engine key](glaze-lasting-pool.md). The construction falls short of [kilobytes and milliseconds under one key](../across/open.md#cheap-signing-with-a-dishonest-majority).

## The joined form

Glaze's joined form runs with this key, and not one of its messages changes. Responses in that form are sent modulo the prime $`2^{20} - 3`$, and to match, the Shamir shares there are taken over that prime. The narrower key, whose estimated level under the category-5 verifier is that of ML-DSA-65, is where the joined form is most useful. Since that key gets by with a low number of attempts, the longer rests of small groups add little cost in that setting.

## Limitations

Each party keeps its secrets (its own seed, its shared seeds and its pair keys) in its *store*.

- No mask may ever fail. If a pair key leaks, the mask comes off an honest signer's response, which carries a complete Shamir share. The key follows from a few such responses together with the stores of $`T - 1`$ parties ([two on a model](../../proofs/glaze-group-keys.md#7-rules-limits-and-open-steps), modulo $`q`$). Responses under another set's Lagrange weight, or a share read back as zero, lead to the key in the same manner. These stores, a recording of key generation and the lasting seed of one honest party are together enough to uncover such a pair key in nearly all cases when groups are pairs, and in [3 to 37% of cases](../../code/calc/variants/group_keys_rules.py) for groups of three to five, at 17 of 25.
- Labels, windows and sizes leave no room for error. The weights stop cancelling, and the key is revealed, whenever a label fails to name its set or a signer set is one party short with its rest left unchecked. In an implementation that reads a sign the other way, the key is left with only [0.12 to 0.22 of its variance](../../code/calc/variants/group_keys_key.py) at sizes ranging from 3 of 5 to 7 of 10, unless a digest in key generation blocks this.
- A single party can keep a veto. Nothing in the protocol binds the shares a party deals to the image it opens. If it deals shares of a different vector, a session signs only if that party or a coordinator corrects the sum. The protocol identifies no one. As an option that costs one or more extra rounds, the parties open a random projection of the key under a short shared mask, following [*Pelican*](../../references.md#pelican). Provided no run is copied and no more than $`N - T`$ parties are corrupt, each listed set of honest parties [holds shares of a short key](../../proofs/glaze-group-keys.md#9-an-option-against-the-veto). This fails with chance at most $`2^{-39}`$ in each run, beside the error terms of key generation. A key at that bound lowers the pass rate by [an estimated two points or less](../../code/calc/variants/group_keys_veto_pass.py) in one run, or by up to about 8.4 if the cheaters restart as often as the cap on runs allows, leaving no veto. The projection does not bind every share. The option is specified for ML-DSA-87's verifier and for Shamir shares modulo $`q`$, which leaves out the joined form's shares modulo $`2^{20} - 3`$.
- The argument makes no claim for a copied run of key generation. Each replay of one party shows a new verdict of the key check on hidden copies that stay fixed, so many replays can uncover part of what a rest hides.
- When a store is lost, the party's own seed goes with it. The other parties can send the shared seeds again and rebuild the share. A replacement own seed is another matter: it adds a copy, which trims the variance that the key keeps, and it makes a new key check necessary.
- The limitations of Glaze hold here too. If a process is copied and answers twice, its share is lost. One honest party's approval makes a message count as approved. For this key strong unforgeability is unsettled. So are adaptive corruption and quantum queries under the argument above, while [on a lasting engine key](../../proofs/glaze-group-keys.md#7-rules-limits-and-open-steps) each has a proof for the five rounds modulo the joined form's prime, the adaptive one by a guess of the corrupt set, and the quantum one for static corruption, under further rules and wider constants.

One question is open. Few seeds do not mean few shares. A party can form millions of different vectors, and it is only because a hash derives them that its store stays small. For vectors distributed by a dealer, [the least factor is open](../walls/short-shares.md#known-sharings-and-bounds). Equally open is the least factor for a given number of seeds.

## Related work

- *Masks.* The source of Shamir shares sent under pairwise masks is [*Threshold Raccoon*](../../references.md#raccoon-t). Early versions of [Kao's preprint](../../references.md#kao) use them for ML-DSA's verifier. [*Hermine*](../../references.md#hermine) checks each response individually, and for that it needs short shares that reconstruct the key with short weights.
- *No shared seed, in quantum query complexity.* In that field the case $`h = 1`$ was known, with $`m`$ equal to the squared adversary bound of the threshold function, divided by $`T`$. For this case our copies and weights coincide with the dual adversary solution of [Belovs, 2014](https://arxiv.org/abs/1402.3858) (Proposition 3.32), whose entries are the reciprocal of the overlap. Its value was established by [Reichardt, 2009](../../references.md#reichardt09) (Proposition A.4) with another proof.
- *No shared seed, the weights.* Labels indexed by absent sets, the weights on them and the optimal variances match those of an adaptive learning graph in Belovs's thesis (section 5.1). The random order beneath the weights is that of [Shapley, 1952](https://www.rand.org/pubs/papers/P295.html).
- *Seeds for subsets.* Assigning independent seeds to subsets of parties is the model of [Gilboa and Ishai, 1999](../../references.md#gi99), in the formulation of [Benhamouda et al., 2021](../../references.md#gprss) (section 3.2). Attaching a public offset to each minimal qualified set was proposed by [Cachin, 1995](../../references.md#cachin95) (section 3).
- *Groups of one size.* For such groups, exact bounds on the length of independent keys over finite fields are known in secure aggregation, from [Zhao and Sun, 2024](https://arxiv.org/abs/2205.08458) for colluders and from [Wan et al., 2024](https://arxiv.org/abs/2204.11364) for dropouts, when a group outnumbers them. Wan et al. also assign keys to runs of neighbours on a circle, the same arrangement our windows use.
- *Copies.* Precisions (the inverse variances) are additive, as they are in [Hint-MLWE](../../references.md#klss23).

See also: [Glaze](glaze.md) · [a key on two blocks](glaze-block-keys.md) · [Glaze on a lasting engine key](glaze-lasting-pool.md) · [lower bounds on short sharings](../walls/short-shares.md)
