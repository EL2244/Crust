# Lower bounds on jointly secret nonces

We give two lower bounds here on generating an ML-DSA nonce that no coalition of signers can predict, in the setting of [local nonces](local-nonces.md). If every signer except one is corrupt, local randomness cannot yield a short nonce that stays hidden from every coalition of $`T-1`$ signers. When no coalition may know more than a few bits of the nonce, producing one by secure multiplication requires thousands of oblivious transfers between every pair of signers.

In FROST, every signer contributes a uniform residue to the nonce. Their sum wraps around the group order and is uniform provided one term is unknown. This leaves any $`T-1`$ signers knowing no more of it than an outsider does.

ML-DSA uses a short nonce. Every coordinate lies in an interval of width $`W`$. For the standard's nonce, $`W`$ is roughly $`2^{20}`$, slightly more than an eighth of the modulus $`q`$. A short sum cannot wrap. If every signer draws a separate short piece, the remaining $`T-1`$ signers subtract their pieces. That leaves only the honest signer's [one narrow piece](local-nonces.md) to hide the key. Preventing this calls for a nonce that appears as wide to any $`T-1`$ signers as it does to an outsider. Such a nonce must have its randomness split across the parties, and secure multiplication is needed to recover all of it.

The first bound quantifies how much variance local randomness can hide; the second counts the oblivious transfers needed to hide more bits than local pieces hold. Both concern the best predictor of the nonce, which is allowed to be slow and to read the honest signers' keys. Hence a bound translates into an attack only where a real coalition is able to run that predictor.

## Bound for local randomness

### Hidden variance

Consider a single coordinate $`Y`$ of the nonce and a single honest party $`h`$. A party's view is its coins together with the messages it has received. The parties other than $`h`$ join the [coordinator](../../terms.md#coordinator), which relays messages and has no secret, in pooling their views to predict $`Y`$ as accurately as they can. The hidden variance $`V_h`$ of party $`h`$ is defined as the mean squared error of the best such prediction. The nonce is jointly secret if each $`V_h`$ stays a fixed fraction of $`\mathrm{Var}(Y)`$ regardless of how large $`T`$ is.

The predicting parties are computationally unbounded and read all long-term keys. Because of this, $`V_h`$ is the variance that the fresh coins of $`h`$ protect. The predictors' views are captured immediately before the commitment is opened. After opening, the commitment discloses to such predictors a FROST nonce in full and a quarter of the bits of an ML-DSA nonce.

The range is shown by three examples:

- FROST's sum of uniform residues gives $`V_h = \mathrm{Var}(Y)`$ for all $`h`$.
- For a sum of $`T`$ independent short pieces, each party hides just the variance of the piece it drew. Hence the $`V_h`$ add up to $`\mathrm{Var}(Y)`$, and with equal pieces each party hides one part in $`T`$.
- A sum is beaten by other functions of the coins. Suppose two parties each draw a uniform sign and the nonce is the product of the two signs. Knowledge of one sign says nothing about the product, so each of the two parties hides the full variance.

### Order of a function

Hoeffding's decomposition writes a function of independent inputs as a sum of uncorrelated components, with one component per set of inputs that interact. If the function is a sum of pieces, all of its components sit on single inputs, whereas the product of two signs forms a single component on two inputs. We define the order of the function as the size of the largest set that carries a nonzero component.

A component on three inputs cannot be seen by any coalition missing one of those three parties, which is why such a component contributes to three of the $`V_h`$. It follows that the $`V_h`$ add up to no more than the order times $`\mathrm{Var}(Y)`$ ([Lean](../../lean/LowerBounds/Joint/Statement/Nonce.lean)). For a nonce to keep a large share of its variance hidden from every coalition, its order must be high.

### Short nonces have low order

Shares are taken modulo $`q`$. There a simple sum can have order $`T`$, as in FROST, because the wrap-around makes the terms interact. Keeping the nonce short rules this out.

For two parties whose pieces satisfy $`Y \equiv y^{(1)} + y^{(2)}`$ modulo $`q`$, with $`Y`$ confined to an interval of width $`W`$, fix two values $`a`$ and $`a'`$ of the first party's coins and two values $`b`$ and $`b'`$ of the second's, and form the alternating sum

```math
Y(a,b) - Y(a',b) - Y(a,b') + Y(a',b').
```

Every piece cancels in this sum, which leaves a multiple of $`q`$. The sum is made up of two differences of values of $`Y`$, each at most $`W`$ in absolute value, so it must be zero when $`2W \lt q`$.

That it vanishes means a change in the first party's coins moves $`Y`$ by an amount that does not depend on what the second party holds. Hence the two parties do not interact, and $`Y`$ [splits into a sum of pieces over the integers](walls.md), which has order 1.

The same reasoning works at higher degree. Assume that $`Y`$ is congruent to a sum of terms, each reading the views of no more than $`D`$ parties (products of $`D`$ shared values behave this way), and refer to $`D`$ as the degree. A sum of local pieces has degree 1, while a product of values from two parties has degree 2. In the alternating sum over $`D+1`$ parties, with two coin choices for each, every term cancels, because each term leaves out one of these parties. The sum is built from $`2^D`$ differences, hence vanishes when $`2^D W \lt q`$, and in that case the order is at most $`D`$.

### Statement

The statement covers protocols with any number of rounds that meet the following four hypotheses:

- *All but one*: every party except one is corrupt, which lets the coalition see every message.
- *One sender*: every message comes from a single party, computed from that party's independent coins and the messages it has received.
- *Low degree*: modulo $`q`$, $`Y`$ is congruent to a sum of terms, none of which reads the views of more than $`D`$ parties.
- *No wrap*: $`Y`$ takes values in an interval of width $`W`$, and $`2^D W \lt q`$.

Under these hypotheses, local randomness cannot produce a jointly secret nonce:

```math
\sum_h V_h \le D \cdot \mathrm{Var}(Y), \qquad \text{so some signer has } V_h \le \frac{D}{T}\,\mathrm{Var}(Y).
```

The bound is independent of the number of rounds. Because a message constrains only its sender's coins, conditioning on the transcript leaves the coins independent, and the argument above applies to them ([Lean](../../lean/LowerBounds/Joint/Statement/Nonce.lean)).

Small tails have only a minor effect. When a sum of pieces falls outside its interval of width $`W`$ with a small probability $`p_{\mathrm{out}}`$, clipping it to the interval raises the sum of the $`V_h`$ by no more than $`4 p_{\mathrm{out}} W^2`$ per party (see [Lean](../../lean/LowerBounds/Joint/Statement/Nonce.lean)).

The decomposition also yields a bound in the opposite direction. Since each component contributes to at least one $`V_h`$, with independent inputs the $`V_h`$ add up to at least $`\mathrm{Var}(Y)`$. This lower bound is the Efron-Stein inequality. It explains why [hashes and VRF outputs of own keys cannot agree on a hidden seed](../seeds/seeds.md) computed by any quorum of more than two thirds, provided each value reads only its owner's secrets and earlier public data and each hash names its party. Given these data, such values are independent, and anyone can fabricate them, up to pseudorandomness in the case of a VRF. Among four parties, a pairing gets around this ([proof](../../proofs/lower-bounds/own-keys.md#1-own-keys-cannot-agree)).

### Reach for the standard's nonce

The no-wrap hypothesis demands $`2^D W \lt q`$, which caps the degree the bound can cover. The standard's nonce has width $`W \approx 2^{20}`$, slightly above $`q/8`$, giving $`4W \lt q \lt 8W`$. Hence the argument holds through degree 2 and fails at degree 3 by a tenth of a percent.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/bounds-hidden-degree-dark.svg">
  <img src="../../figures/bounds-hidden-degree.svg" width="640" alt="For degrees 1, 2 and 3, the reach of the alternating sum against the modulus q, and the share of the variance that the weakest of 17 parties can hide: at most 1/17, at most 2/17, and all of it for a parity once the sum reaches q.">
</picture>

**Figure 1.** How far the alternating sum reaches relative to $`q`$, and how much of the variance the weakest party can hide, for degrees 1, 2 and 3 with $`T = 17`$. At degree 3 the figure exaggerates the margin.

This width condition is tight. Suppose each party holds a uniform bit and $`k`$ of these bits equal one, and consider their parity, which every party hides completely. Modulo 2 the parity equals $`k`$, the sum of the individual bits. Modulo 4 it equals $`k - 2\binom{k}{2}`$, with $`\binom{k}{2}`$ the sum of all pairwise products. For $`k = 2`$ this is 0, and for $`k = 3`$ it is $`-3 \equiv 1`$. Modulo $`2^D`$ it contains products of as many as $`D`$ bits. After scaling by $`q/2^D`$, the parity becomes a degree-<i>D</i> value modulo $`q`$ whose width satisfies $`2^D W = q`$ with equality ([Lean](../../lean/LowerBounds/Joint/Statement/Nonce.lean)). At degree 3 this value is one hidden step of height $`q/8`$, very unlike a smooth nonce.

That is no accident. If $`2^D W`$ exceeds $`q`$ only slightly, as it does here at degree 3, then the alternating sum over four parties can reach $`q`$ only when all of its values sit at the two ends of the interval, a region a smooth nonce seldom occupies. Consequently, a bound holds at degree 3 too. For the standard's uniform nonce, at least one signer out of 17 hides no more than 27% of the variance ([Lean](../../lean/LowerBounds/Joint/Statement/NearWrap.lean)), and as $`T`$ increases this bound drops to 9.4% ([computed](../../code/calc/bounds/joint.py)).

### Pairwise correlations without messages

Pairwise correlations that need no messages help only slightly. Every party has a seed, and every pair obtains a fresh correlation derived from its two seeds, for instance shares of the product of two values, where each side's output conceals the other's seed. Nothing is transmitted. From its seed and its outputs every party computes a piece, and $`Y`$ is congruent to the total of these pieces. When $`4W \lt q`$, the $`V_h`$ add up to at most twice $`\mathrm{Var}(Y)`$, and hence some signer hides no more than $`2/T`$ of it ([Lean](../../lean/LowerBounds/Joint/Statement/Nonce.lean)).

### Designs outside the hypotheses

Each of the four hypotheses can be circumvented. Restricting attention to predictors that a coalition can actually run yields a fifth option:

- a nonce that wraps modulo $`q`$ escapes *no wrap*;
- an honest majority, *all but one*;
- a message that no single party could have computed, *one sender*;
- terms that read many parties' views, *low degree*;
- and the bound amounts to an attack only if a real coalition can run the predictor, in feasible time and without the honest party's keys (*feasible predictor*).

[Rime](../test-split/rime.md), whose signers each test the response for their short share, [Glaze](../test-hidden/glaze.md), [Nilas](../test-skipped/nilas.md) and [Flurry](../test-skipped/flurry.md) retain local pieces and accept the factor $`T`$. Each design in the table instead produces a joint nonce in a preprocessing protocol run before the message is known, and each of them sidesteps at least one of the hypotheses.

| Design | Hypothesis avoided | Mechanism |
|-|-|-|
| [Gyre](../test-opened/wrapped-response.md), [Nunatak](../test-opened/nunatak.md) | no wrap; all but one | The response is computed from $`\xi`$, uniform modulo $`q`$, so $`W = q`$. The commitment still needs shares of the short $`\lfloor \xi/8 \rfloor`$, which an honest majority computes. |
| [Unaided Moulin](../test-hidden/moulin-unaided.md) | one sender | It opens the square of a shared value, which no single party could have sent. Dividing by its root gives a sign that all parties hide in full. |
| [Majority Moulin](../test-hidden/moulin-majority.md), [helped Moulin](../test-hidden/moulin-helped.md), [Frazil](../test-hidden/frazil.md) | all but one | The preprocessing runs under an honest majority, so honest parties share values that the coalition does not see. |
| [Graupel](../test-hidden/graupel-seed.md) | feasible predictor | An encrypted seed fixes the nonce up to each party's small noise, so little is hidden given the keys, but the predictor needs the decryption key. |

Two of these exceptions are proved as theorems as well. Every party fully hides any function of a uniform sum, and also the sign of a value whose square is opened ([Lean](../../lean/LowerBounds/Joint/Statement/Nonce.lean)).

Unaided Moulin withstands $`T-1`$ corrupt signers. The one-sender hypothesis is avoided only if the products underlying its squares are assumed given. In its real preprocessing these products are computed by encryption. With that preprocessing it escapes the bound for the same reason as Graupel, namely that the coalition cannot run the predictor.

## Oblivious transfer against all-but-one corruption

Opening a square needs products of secrets held by different parties. The basic primitive for such products is oblivious transfer (OT), in which a sender offers two bits and a receiver learns whichever one it chooses. The choice stays hidden from the sender and the other bit stays hidden from the receiver, so each side is missing one bit of the other's input.

If ideal OT is added to the model above and any number of rounds is allowed, [an entropy count](walls.md) bounds how many transfers two signers $`i`$ and $`j`$ must make with each other. The nonce is taken to have $`K`$ coordinates. Each has width $`W`$, with $`2W \lt q`$, and each is congruent to a sum of pieces.

### Counting transfers

The proof undoes the transfers and counts the bits needed to do so. All messages are revealed. So are the views of every party other than $`i`$ and $`j`$, and what $`j`$ put into and obtained from each OT with $`i`$. These values are the only channel through which an OT couples the two parties. With them fixed, each value amounts to a condition on one party's coins, which makes the coins of $`i`$ and $`j`$ independent again. Under this conditioning, the argument above makes each coordinate a sum of two pieces over the integers. Both pieces can reach their largest values together, and their smallest values together. The ranges $`r_i`$ and $`r_j`$ therefore add up to no more than $`W`$.

With at most $`r + 1`$ possible values, a piece of range $`r`$ can hide no more than $`\log_2(r+1)`$ bits. The bound concerns two coalitions:

- The coalition of every party except $`i`$ contains $`j`$ and knew all the revealed values beforehand, so the only piece it faces is that of $`i`$.
- The coalition of every party except $`j`$ was missing one bit from each OT, so it faces both the piece of $`j`$ and those bits.

Denote by $`\mathcal{H}_i`$ the entropy of the full nonce conditioned on the views of all parties except $`i`$. Assume the pair carries out $`\mathsf{ot}`$ bit transfers on a schedule fixed in advance. Averaging over the coordinates gives the inequality below, which prices hidden bits in oblivious transfers:

```math
2^{\mathcal{H}_i / K} + 2^{(\mathcal{H}_j - \mathsf{ot}) / K} \le W + 2
```

The mean of $`r_i + 1`$ bounds the first term from above, and the mean of $`r_j + 1`$ bounds the second. When $`i`$ hides close to the full range, the piece of $`j`$ gets almost no room, and any bits that $`j`$ hides have to come from the transfers.

The count concerns entropy rather than hidden variance. If all parties jointly hide one sign and multiply by it a public vector with a symmetric distribution, every coordinate keeps its full variance hidden, using one transfer of residues modulo $`q`$ between each pair of parties, while the nonce hides a single bit, as [checked](../../code/calc/bounds/joint.py) for three parties.

### Values for the standard's nonce

An ideal draw on the standard's range has $`K = 1{,}280`$ coordinates, each with 20 fresh bits, for a total of 25,600 bits. (In FIPS 204 these are expanded from a seed, and an unbounded coalition would guess the seed.) A coalition's deficit is defined as the number of these 25,600 bits that it knows. This makes $`\mathcal{H}_i`$ equal to 25,600 minus the deficit of the coalition formed by all parties except $`i`$. A coalition with zero deficit knows nothing about the nonce.

With every coalition's deficit at most 10, the first term occupies $`2^{-10/1280} = 99.46\%`$ of the range. The second term is confined to the remaining 0.54%, equal to $`2^{-7.5}`$. The range hidden by $`j`$ is also close to full, so the transfers are the sole means of pushing the term of $`j`$ down that far. Consequently each pair of signers needs 7.5 bit transfers per coordinate, at least 9,590 altogether ([Lean](../../lean/LowerBounds/Joint/Statement/Nonce.lean)). For a signer in a group of 17, this comes to more than 150,000 transfers per nonce that has to stay hidden from the others. A FROST signer makes none.

[Harnik, Ishai and Kushilevitz, 2007](https://www.iacr.org/archive/crypto2007/46220279/46220279.pdf) (section 3.2, Theorem 4) prove that general MPC with statistical security against all but one party needs an OT between every pair. The counting of transfers behind a correlation is credited to Beaver (1996) and to Dodis and Micali (1999). The bound in this section applies the count of Wolf and Wullschleger (2005) and [Prabhakaran and Prabhakaran, 2014](https://arxiv.org/abs/1206.1282) to the generation of a jointly secret nonce. The proofs give additional credits. [Nonces and transfers](../../proofs/lower-bounds/joint.md) covers the count of transfers, and [seeds and packing](../../proofs/lower-bounds/joint-seeds.md#5-sources-of-the-method) covers seeds, helpers and computational forms.

### Scope of the count

As the deficit grows, the per-pair count decreases. At a deficit of zero it is 25,600; at 10 bits, 9,631 (Lean proves 9,590); at 64 bits, 6,176; at 1,280, zero ([computed](../../code/calc/bounds/joint.py)). A deficit of 1,280 amounts to one bit per coordinate, a level that two local pieces, each half as wide, already attain without any transfer. That is where the per-pair count stops, and for a Gaussian nonce it stops at the entropy of a Gaussian of half the variance. Past that point, the bound holds for the mean over pairs rather than for each individual pair. For a Gaussian nonce clipped to a box, the same bound holds once ranges are replaced by variances, up to a correction term for the clipped tail ([Lean](../../lean/LowerBounds/Joint/Statement/Sides.lean)).

This count is what additive sharing of the nonce requires. XOR-shared bits are hidden at no cost. Two parties can turn them into a sum modulo $`q`$ with one correlated transfer per bit (following [Demmler et al., 2015](https://www.ndss-symposium.org/wp-content/uploads/2017/09/08_2_1.pdf), section IV-E). This approach achieves the bound of 25,600 ([Lean](../../lean/LowerBounds/Joint/Witness/Stock.lean)).

The count concerns the moment just before the commitment is opened, by which time the pieces are fixed. After $`\mathbf{w}_1`$ is opened, it discloses 4 bits on each of 1,536 coefficients. That is a deficit of 6,144, and at that deficit the inequality above imposes no requirement.

However, at that point the low part of $`\mathbf{A}\mathbf{y}`$ is a second short block. Heuristically applying [the same argument to both blocks](../../proofs/lower-bounds/joint.md#7-helpers-and-accepted-responses) suggests that transfers account for almost all of the information that stays hidden (estimated). With the exact Gaussian test and all of $`\mathbf{w}`$ opened, the cost persists for proofs that handle every short shift with a single simulator, across $`2^{60}`$ attempts in independent batches of at most $`2^{17}`$, when nonces come from fresh randomness (the theorem does not cover a nonce hidden by dealt or long-term material). In that setting [each pair continues to need](../../proofs/lower-bounds/joint-engines.md#2-under-the-exact-test-each-pair-pays-capacity) between 8,300 and 10,300 bit transfers per signature at Moulin's ratios, or no fewer than 2,740 one-out-of-two transfers of long strings ([proof](../../proofs/lower-bounds/pair-capacity.md#2-the-theorem); [computed](../../code/calc/bounds/pair-capacity.py)).

The bound is stated in ideal bit transfers against an unbounded coalition, rather than in bytes. Converted to other units at a 10-bit deficit, it amounts to roughly 419 oblivious multiplications over $`\mathbb{F}_q`$ or roughly 2,540 long-string transfers ([proof](../../proofs/lower-bounds/joint.md#6-the-price-in-calls); [computed](../../code/calc/bounds/joint.py)). OT extension derives the transfers from a small number of base transfers plus a hash. Encryption-based preprocessing uses none.

Even when transfers cost nothing, the nonce has a cost. When every pair draws its correlations afresh, [each signer nevertheless sends 4.0 bits per coordinate, <i>T</i> − 2 times over](../../proofs/lower-bounds/joint-engines.md#4-messages-when-correlations-are-free), or 9.7 kB in a group of 17 at a 10-bit deficit. This message count leaves out seeds that determine a party's inputs toward every partner simultaneously. For such seeds, the bound obtained is only 9 bytes from any three signers jointly at this deficit, or 44 for a nearly Gaussian nonce ([proof](../../proofs/lower-bounds/joint-engines.md#4-messages-when-correlations-are-free); [computed](../../code/calc/variants/joint_engines.py)).

A supply of nonces generated a single time cannot be reused linearly, since a secret can support at most as many exact linear answers as its dimension. If ten shared nonce vectors are stored and every response is a public combination of them, fixed before its challenge and without fresh noise, then there is a combination of eleven responses that cancels all ten vectors, leaving the key multiplied by a combination of challenges ([Lean](../../lean/LowerBounds/Joint/Statement/Votes.lean)). When every challenge is answered, that combination of challenges is non-invertible with probability only about $`256/q`$, one in $`q`$ for each of the ring's 256 prime factors ([computed](../../code/calc/bounds/joint.py)). For a signer that accepts an attempt with probability $`p`$, this bound is multiplied by $`1/p`$ ([proof](../../proofs/lower-bounds/linear-votes.md#2-each-answer-spends-secret-material)).

### Oblivious transfer from a hidden nonce

Conversely, oblivious transfer can be built from a hidden uniform nonce. Hence the transfers counted above are not an artefact of the proof, because preprocessing that produces such a nonce with no dealer or helper, among at most $`2T - 2`$ parties, can also produce OT.

We divide the parties into two sides, either of which may be the corrupt coalition. Since a coalition has at most $`T - 1`$ parties, the same bound holds for each side, and at most $`2T - 2`$ parties are involved. The two sides hold shares $`y^{(1)} + y^{(2)} \equiv Y`$ modulo $`q`$, where, for instance, $`Y`$ is uniform on $`0, \dots, 7`$ conditioned on everything either side sees.

The first side encodes a bit 0 or 1 by adding 0 or 4 to its share, and sends the result. The second side adds its share to this and gets $`Y`$ or $`Y + 4`$, a number between 0 and 11 inclusive, as there is no wraparound. A result from 0 to 3 shows the bit was 0 and one from 8 to 11 shows it was 1; for a result from 4 to 7 the two bits are equally likely. Since the sender does not know $`Y`$, it cannot tell whether the bit got through ([Lean](../../lean/LowerBounds/Joint/Statement/Transfer.lean)).

A bit that is erased with probability one half, unknown to its sender, is OT in Rabin's sense, in this case against semi-honest parties. The same argument goes through for hiding against efficient parties. It also extends in three ways:

- A nonce cut from a value modulo $`q`$, like the one in Gyre, is flat over most of its range, and the same argument runs on three sets of equal mass ([proof](../../proofs/lower-bounds/engine-transfer.md#3-terms)).
- [A second argument](../../proofs/lower-bounds/joint-engines.md#6-a-hidden-term-gives-oblivious-transfer) applies to any value with one known distribution in the view of either side, unless that distribution is a point or a uniform residue ([proof](../../proofs/lower-bounds/joint-engines.md#6-a-hidden-term-gives-oblivious-transfer); [proof](../../proofs/lower-bounds/engine-transfer.md#3-terms), also for efficient parties). The *joint term*, the part of a nonce left once each side removes the noise it added, qualifies whether it is drawn from a table on shared bits or is Gaussian.
- Preprocessing that shares products implies OT directly. For ideal shares this is proved in Lean ([Lean](../../lean/LowerBounds/Joint/Statement/Transfer.lean)), and a separate proof covers efficient parties ([proof](../../proofs/lower-bounds/engine-transfer.md#2-products)).

Accordingly, we turn to preprocessing in which the nonce is exactly uniform, the joint term has such a known distribution, or products are shared. When messages are classical and there is neither a dealer nor any [helpers](../test-hidden/moulin-helped.md), [such preprocessing admits no proof from hashes, signatures and encryption used as black boxes](../test-hidden/preprocessing-ladder.md) ([proof](../../proofs/lower-bounds/engine-black-box.md#2-the-theorem), for the class of proofs and the terms that it states).

[The proof](../../proofs/lower-bounds/engine-black-box.md) handles hashes, signatures, a KEM and encryption in a single argument, relative to the oracle of [Mahmoody, Maji and Prabhakaran, 2013](https://eccc.weizmann.ac.il/report/2013/137/), and relies on their Theorem 1. Two published separations give the individual reasons, and a published construction marks where the result ends.

- In the case of hashes and signatures, OT implies key agreement (folklore, proved in [Gertner et al., 2000](https://doi.org/10.1109/SFCS.2000.892121), Theorem 5 of the authors' full version), yet no proof valid relative to every oracle builds key agreement from a one-way permutation ([Impagliazzo and Rudich, 1988](https://doi.org/10.1007/0-387-34799-2_2)). Their section 1 draws the same boundary, noting an oracle relative to which signatures and collision-free functions exist but OT does not.
- In the case of encryption, there is no black-box construction of OT from plain public-key encryption (Gertner et al., Theorem 4).
- Encryption whose keys can be sampled without a secret does give OT (Gertner et al., Theorem 3). [Masny and Rindal, 2019](https://eprint.iacr.org/2019/706) construct actively secure OT from Kyber's keys, in a variant that lets a cheater choose its outputs (Theorem 4.1 and Corollary D.7, in the programmable random oracle model).

## Honest majority

An honest majority can dispense with transfers, though the expense turns up somewhere else. Suppose two coalitions hold the nonce as a sum between them, as Shamir shares of degree $`f`$ do, and take the helpers to be the parties in neither coalition. The bits that transfers would carry must instead be routed via the helpers ([Lean](../../lean/LowerBounds/Joint/Statement/Sides.lean)). This is proved for three parties in [Data et al., 2014](https://arxiv.org/abs/1311.7584) (Theorems 1 and 9), and for a pair of coalitions that compute an inner product in [Damgård, Larsen and Nielsen, 2019](https://eprint.iacr.org/2019/220) (Theorems 4 and 6). Our preprocessing protocols, which expand shared keys with a PRF, sidestep this bound through the feasible-predictor exception: lacking those keys, the coalition cannot run the best predictor.

Shared seeds lighten the helpers' load but do not take it away when the nonce is almost uniform on its range. Allow any set of parties to share random strings without cost. Two shares that each hide a short sum must each look nearly uniform modulo $`q`$, yet their sum is confined to $`W`$ values. Per coordinate, the two shares must have about $`\log_2(q/W) = 3`$ bits in common, and a third party is the only one able to supply them ([Lean](../../lean/LowerBounds/Joint/Statement/Seeds.lean), for public messages; [one-time pads](../../proofs/lower-bounds/engine-transfer.md#5-private-messages-in-public) carry it to private ones).

If shared seeds are free, the helpers must send [three bits per coefficient](../../proofs/lower-bounds/joint-seeds.md#1-helpers-with-free-shared-seeds) as the deficit approaches zero, and 2.0 at a deficit of 10 bits ([computed](../../code/calc/bounds/joint-seeds.py)). Any deficit of 252 bits or more makes the bound vacuous. A Gaussian nonce obeys a bound of the same form, with the deficit taken with respect to the Gaussian.<sup>[proof](../../proofs/lower-bounds/joint-seeds.md#1-helpers-with-free-shared-seeds)</sup> At a deficit of 10 bits the helpers send at least 1.8 bits per coefficient on 1,280 coefficients and 2.3 on Moulin's 2,816. At Moulin's widths the bound is almost 6 in the limit of zero deficit. These bounds are vacuous from 166 and 365 bits.<sup>[computed](../../code/calc/bounds/joint-seeds-any-law.py)</sup> Spreading the load over more spare parties lowers the bound on each helper in proportion. [Packed sharing](../test-hidden/moulin-packed.md) has this cost curve.

## Open questions

A bound exists for degree 3, and figures are given for the standard's uniform nonce. We do not know whether a smooth nonce of degree 3 can hide such a fixed share of its variance, or what degree 4 and beyond can hide. In the bounds for helpers, a helper may learn the nonce, and what it would cost to keep the nonce from the helpers in addition is an unanswered question.

[Opened squares](opened-squares.md) considers only preprocessing that opens squares, and counts the random signs and bytes such preprocessing needs.

## Proofs

Proofs can be found in [nonces and transfers](../../proofs/lower-bounds/joint.md), [seeds and packing](../../proofs/lower-bounds/joint-seeds.md), [calls, messages and gates of preprocessing](../../proofs/lower-bounds/joint-engines.md) and [votes and pools of nonces](../../proofs/lower-bounds/linear-votes.md), and the formal statements on nonces, transfers, seeds, votes and pools in [Lean](../../lean/LowerBounds/Joint/Statement). The bounds on packing and on the calls, messages and gates of preprocessing are proved on paper. These bounds have a constructive counterpart in [matching low moments and averaging](../test-hidden/nonce-from-signs.md), the method by which preprocessing approximates a Gaussian with few signs.
