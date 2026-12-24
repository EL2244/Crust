# Combining the savings on Moulin's single-scalar test

This page merges four separate savings on Moulin's single-scalar test into one design for the hardest setting: one signer is honest, all the others are corrupt, and there are no helpers. The design is built on top of [silent squares](silent-squares.md) and [one sign for eighteen entries](signs-on-lines.md). It is a sketch, as is the engine of silent squares that it uses.

Even in this hardest setting, unaided Moulin produces one standard ML-DSA signature, which the unmodified FIPS 204 verifier accepts. It does so with megabytes of traffic per signature. Several other pages each save on one part of that traffic. We stack four of these reductions to find how far toward kilobytes this approach can go. The outcome is far lower than unaided Moulin's traffic, yet several times higher than Graupel's.

We work in the setting of unaided Moulin: any $`T`$ of $`N`$ signers, $`f = T - 1`$ static corruptions, a corrupt coordinator, and classical queries. Key generation and resharing are idealized, and the argument programs $`H`$, the hash inside the signature.

## Costs of Moulin on silent squares

Moulin [assembles its nonce from secret signs](nonce-from-signs.md). Moulin on silent squares obtains these signs from a silent engine. Seeds are shared pairwise between signers, and a signer expands the seeds it holds into a long batch. The batches together define *hidden values*: each signer holds an additive share of a hidden value, and the value itself is known to no party. The engine also gives out the square of every hidden value, and that square may be opened. From an opened square one learns the magnitude of the value, but not its sign, which remains secret. The engine's security assumption is a variant of ring-LPN with leakage on positions and regular noise, in a ring of polynomials in two variables. In [our ordering of assumptions](../ground/assumptions.md) this is rung 4a, another problem that has been studied. The engine's other ingredients are oblivious transfer (rung 2), ML-KEM, KMAC and SHA3 (rung 1), an ideal cipher and random oracles.

Each signature therefore costs a signer:

- *openings*, 22 per coordinate, most of them of the nonce's secret signs;
- *seeds*, a set per partner, amortized over the batch.

## The four savings

Each saving cuts down one of these two costs. An *attempt* consists of one nonce and one challenge, and the test accepts it or rejects it.

1. *Opening the accept bit.* Unaided Moulin puts its response behind conditional release: a mask, made from MAC check values, that vanishes only if every opening was correct. Here each party computes the sums of the opened values itself and checks the MAC tags attached to the openings after every round, by one hash of tags from each partner. The hash also covers the round, the sender, the receiver, the attempt and the message, and a party sends no share before the round before has passed this check. Then the bit that accepts an attempt can be opened in a round reserved for it, as in [Tang et al., 2023](https://eprint.iacr.org/2024/1067) (Protocol 9) and [Trilithium](https://eprint.iacr.org/2025/675) (Algorithm 14), and there is no further use for conditional release.
2. *Fewer signs.* [One sign for eighteen entries](signs-on-lines.md) puts the signs on lines and needs 8.4 signs per coordinate, not 22, in blocks of 238 attempts. Its theorem holds when the variance of the nonce is $`G = 165`$ times the variance of the honest noise, the noise that one honest signer provides. For the original engine of unaided Moulin, this saving is proved completely on paper, in [Moulin in blocks](block-sessions.md).
3. *Fewer attempts.* Openings spent on a rejected attempt are lost. Using a reduced basis of a public lattice, one can shift the nonce so as to move one row of the commitment $`\mathbf{w}`$ to the centres of its rounding cells. This permits a wider nonce, and with it fewer attempts. The [centred row](fewer-attempts.md#centring-one-row-of-the-commitment) comes at one lattice reduction and a file per key. Each batch fixes its file before $`\mathbf{w}`$ opens, and the pick ends an attempt, before any hash, if two of its first 16 offsets give equal values of $`\mathbf{w}_1`$. If both rules hold and the centring step needs little work, [any file is safe](../../proofs/joined-scalar-test.md#why-it-is-secure). A file named later lets the coordinator search for two equal challenges and forge.
4. *Longer batches.* A longer batch amortizes the seeds further, as they grow only logarithmically in its length. Here a batch holds 21 blocks in place of three. The prime that permits this is the topic of the next section.

The combined design takes its name, *Moulin on lines and long silent batches*, from the second and fourth savings.

A fifth saving is not part of the design. The [ranked pick](fewer-attempts.md), which makes a hidden choice among eight challenges for one nonce, would reduce the number of attempts further. Whether it can be safely combined with signs on lines is an open question: the theorem for signs on lines assigns one shift to all outcomes of an attempt, but the ranked pick has as many shifts as challenges.

## Choice of the prime

The engine works modulo a prime $`P`$, and an opening is one residue modulo $`P`$. The choice of prime governs both the maximum batch length and the size of an opening.

As for the batch length, a batch associates one hidden value with each root of a polynomial modulo $`P`$, so its length can be no greater than the roots of unity modulo $`P`$ allow. Multivariate polynomials escape this limit ([Bombar et al., 2023](https://eprint.iacr.org/2023/845), sections 1.1 and 5.2). The engine uses bivariate polynomials; whether a third variable works is open.

Moulin puts a second condition on the prime. Shares of the nonce [are moved to the modulus <i>q</i>](nonce-from-signs.md) through a scaling and rounding step that divides each part of the nonce by $`2g`$, with $`g`$ a small scale particular to that part. The exact lift needs $`P \equiv 1`$ modulo $`2gq`$ for all of these scales. Both conditions hold for the 47-bit prime $`105 \cdot 2^{17}q + 1`$. A ring of the engine's form, modulo $`Y^n + 1`$ with $`n`$ coprime to $`q`$, needs $`2n`$ to divide $`P - 1`$. The largest such ring that this prime supports has degree $`105 \cdot 2^{16}`$, with room for 21 whole blocks of $`5 \cdot 2^{16}`$ roots each. Moulin's 44-bit prime $`15 \cdot 2^{17}q + 1`$ allows a seventh of that degree and a seventh as many blocks.

Openings can be shortened further in two ways:

- Doubling the length of a ring of this form would force a 48-bit prime with $`P \equiv 1`$. *A nearly exact lift* saves that bit by using $`P \equiv -159`$ in place of 1: the 47-bit prime $`98{,}860{,}762{,}398{,}721`$ is $`-159`$ modulo $`160q`$, which serves the scales 4, 5, 16 and 20, and $`15 \cdot 2^{21}`$ divides $`P - 1`$. This leaves the lifted nonce too large by a relative $`159/P \approx 2^{-39}`$, and the test corrects for it by changing the unit of its exponential noise $`E`$ by the same factor.
- Moving to [a ring of order <i>q</i>](staged-rows.md#a-ring-of-order-q) allows an even shorter prime, and openings shrink to 38 bits.

## A common pool for all signer sets

A batch is bound to one set of 17 signers. If all 300 pairs among the 25 parties share seeds instead, any set can draw hidden values and their squares from *one pool for all signer sets*, mirroring how [Faust et al., 2023](https://eprint.iacr.org/2023/1076) let any signer set draw products for threshold BBS+. Summing the shares of a set's members gives that set's hidden value.

Their scheme (section 4.2) imposes a rule that applies here too: a party must not use a hidden value in more than one set. Say an honest share takes part in two sets that differ only in corrupt parties. The hidden values $`a`$ and $`a'`$ of the two sets differ by $`\delta = a - a'`$, and the corrupt parties know this difference because it lies in the shares they hold. With the two opened squares in hand, they compute $`a = (a^2 - a'^2 + \delta^2)/2\delta`$ and, from it, the secret sign.

Four more rules guard the pool. The set-up cuts the pool into parts once, since parts of two cuts would share hidden values, and each part is checked with one set. All 300 pairs are set up and checked before any square opens, each party testing its own 24, and no pair joins later or is dropped after a stall, because a pair set up after openings would test honest noise that has been seen. The squares that a check uses come from another draw, by oblivious transfer inside the set. The noise and the records of spent parts live in memory, end with the process, and end for every set at the first failed check; stored records do not make a pool safe across a restart, since checks cut off by restarts test digits of a tag key.

The pool also has three weak points. A party must either keep its shares partner by partner, in a very large store, or re-expand its seeds on each run. The setup stalls if even one party is absent. If one party cheats, the pool is lost to all sets.

## Lower bound for this approach

The cost of seeds tends to zero for longer and longer batches, and so the minimum cost is decided by the openings. At the same ratio $`G = 165`$, the [bound on opened squares](../walls/opened-squares.md) forces 3.7 openings per coordinate of a signature, and the product with the key adds two per coordinate of each attempt. Here an opening is 47 bits long, and a sign in unaided Moulin costs 162. The [bound in bytes](../../proofs/lower-bounds/squares-bytes.md#2-the-theorem), taken at its best ratios for engines, proofs and widths of this class, is 0.06 MB if the only traffic is 47-bit openings, one for each sign and two for each coordinate of an attempt. Charging unaided Moulin's prices, 162 bits per sign and 158 per coordinate of an attempt, raises the same bound to 0.12 MB.

At 47 bits per opening this minimum is still several times the cost of [Graupel](graupel.md), where an encrypted seed takes the place of the engine. In its favour, the design is one rung closer to the standards than Graupel as implemented. Its engine is on rung 4a. The assumption behind Graupel's encrypted seed is on rung 4b, for which no reduction is known. Forms of [Graupel on chains of keys](graupel-seed.md#assumptions-closer-to-ml-dsa) also come closer to the standards in this ordering, through a proof that assumes a correct evaluator.

The design inherits the limitations of silent squares, on a larger scale:

- Nothing is opened before each signer has expanded its seeds for the whole batch and the expansion has cleared its checks. The whole set-up comes before the first signature, and a set that quits early throws its batch away.
- A message is considered signed as soon as one honest signer has begun signing it. This notion is weaker than unaided Moulin's, which waits for all honest signers of the set.
- A deviating party forces an abort. The batch and all prepared attempts are lost, a failed check also destroys the signer's tag key and its transfers before any further verdict, and the protocol identifies no cheater.
- We have no published LPN noise weight for 192 bits or for our ring to rely on. One table for other rings, over binary fields, puts the weight of [silent squares](silent-squares.md) at roughly 128 bits, below the level of ML-DSA-65.
- A signer computes its weights, modulo $`P`$ and modulo $`q`$, from the places of $`T`$ or more distinct parties in its stored list. Weights computed on other places can be right modulo $`P`$ but wrong modulo $`q`$. Such weights pass the test of the key, and one response discloses the key.
- A signer holds back its response until it has itself added up the shares of the accept bit, under tags that it has checked. If it did not, a coordinator would show it a false 1, and a rejected response would go out.
- The hidden values, the masks, the squares kept for a check, the coins, the records of what is spent and the attempts are all one-time state: a repeated or restored attempt, a copied process or a hidden value used under a second coin gives the key. If the LPN instance of a batch is solved at any later time, the solver learns the key.

## Credit

Tang et al. and Trilithium are the source for opening the accept bit, Bombar et al. for the bivariate polynomials, and Faust et al. for the pool that covers all signer sets. Signs on lines are based on the designs of [Nisan and Wigderson, 1994](https://doi.org/10.1016/S0022-0000%2805%2980043-1). The generator is due to Boyle, Couteau, Gilboa, Ishai, Kohl and Scholl ([ePrint 2022/1035](https://eprint.iacr.org/2022/1035)), and here it is combined with [the quotient check](silent-squares.md#the-quotient-check) from silent squares.

[Tang, Pang, Chen and Zhang, 2023](https://eprint.iacr.org/2024/1067) (Protocol 9, steps 7 and 8) arrange the online phase in the same order. They check all openings, open the accept bit and check it, and leave $`\mathbf{z}`$ to be opened last. They do this for any $`T`$ of $`N`$ with $`T - 1`$ corrupt, build on SPDZ's MACs, and target a different verifier. [Trilithium](https://eprint.iacr.org/2025/675) (Algorithm 14), which has two signers and a helper, opens the bit under pairwise tags. These are the tags of [Bendlin et al., 2011](../../references.md#bdoz). Letting one hash cover many tags is an idea from [TinyOT](../../references.md#nnob12) (section 3). [Triptych](https://eprint.iacr.org/2026/3084) (section 3.3) allows all but one party to be corrupt, opens its online values under tags of this kind, and releases $`\mathbf{z}`$ under a label.

The original BGV selected a prime congruent to 1 modulo the smaller modulus. Such a prime makes the remainder $`r_t(Q)`$ of BFV's scaling equal to 1 ([Kim, Polyakov and Zucca, 2021](https://eprint.iacr.org/2021/204), section 3). Picking primes so that a rescaling comes out close to exact is akin to the full-RNS variant of CKKS ([Cheon, Han, Kim, Kim and Song, 2018](https://eprint.iacr.org/2018/931), section 3.1).
