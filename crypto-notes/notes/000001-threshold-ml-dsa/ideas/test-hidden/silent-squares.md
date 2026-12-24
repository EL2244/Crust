# Silent squares: preprocessing with all but one signer corrupt

Silent squares is a preprocessing mechanism that checks a batch of squares, expanded from short pairwise seeds, with hardly any traffic. A comparison follows with the other preprocessing mechanisms for the setting where all but one signer may be corrupt ($`f = T - 1`$) and no helper does any preparation. [The overview of preprocessing mechanisms](preprocessing-ladder.md) describes those mechanisms. Silent squares has the status of a sketch.

## Background

When every signer but one may be corrupt and there are no helpers, the signers are left to generate the shared random values themselves. Each shared random bit uses up one opened square: from a random shared $`a`$, the parties open $`a^2`$ and keep the sign of $`a`$, a technique from [Damgård et al., 2005](https://eprint.iacr.org/2005/140). From the short seeds that a party holds with each of its partners, a *correlation generator* computes that party's shares of $`a`$ and of $`a^2`$. Each party expands its seeds locally and exchanges no messages in doing so, and the openings are all that is sent.

Active security is the hard part. The customary approach attaches a MAC to each value, in this case $`\Delta a^2`$ under a hidden key $`\Delta`$. That MAC is cubic in the parties' secrets, and correlations of degree three among three or more parties are out of reach for pairwise seeds. An alternative is to [authenticate each product after the fact](preprocessing-ladder.md), the method of Le Mans ([Rachuri and Scholl, 2022](https://eprint.iacr.org/2021/1579)). This authentication sends messages for every product, and [its cost](preprocessing-ladder.md) can take back much or all of what local expansion saves.

In silent squares these MACs are absent. The squares in a batch are verified together by testing one polynomial identity at a random point. The drawback is an assumption that lies outside ML-DSA's lattice problems. It concerns a studied problem, ring-LPN in which a cheater may learn a small amount about the positions of the noise. This leakage is the subject of [the section on checking the seeds](#checking-the-seeds).

## Shares of the unreduced square

In this setting the signature is the work of one of two circuits, and the two arrive at the signature distribution differently. Gyre computes the wrapped response, and Moulin evaluates [the single-scalar test](one-scalar-test.md). Both can be run on this mechanism, Gyre modulo $`q`$ and Moulin modulo its 44-bit prime.

The generator of [Boyle et al., 2020](https://eprint.iacr.org/2022/1035) has each party sample a few sparse polynomials $`e_k`$, which form that party's *noise*. A term $`\upsilon Y^u`$ has *position* $`u`$, its exponent, and value $`\upsilon`$, and the *weight* of the noise is how many terms it has. One polynomial, $`\tilde{a}(Y) = \sum_k c_k(Y) e_k(Y)`$, combines the noise of all parties through public polynomials $`c_k`$.

Here $`\Phi = Y^n + 1`$, a polynomial with millions of roots. If ring-LPN is hard, $`\tilde{a}`$ takes pseudorandom values at these roots. They form the shared values $`a`$, one at each root, and they are what we mean below by the outputs of the generator.

The square $`\tilde{a}^2`$ expands into a sum over pairs of noise terms, with public factors. The product of two terms is $`\upsilon\upsilon' Y^{u+u'}`$, whose vector of coefficients has one nonzero entry and zeros elsewhere. Two parties can share this vector by means of the short keys of a distributed point function, and those keys are the seeds. A seed unfolds into a binary tree of hashed strings, each level computed from the level above it, and the shares are read off the leaves.

Each product is shared by the seeds with its exponent below $`2n`$, and the published generator does not reduce modulo $`\Phi`$ until it forms its outputs (Boyle et al., Figure 1). We leave that final reduction undone, and so the parties hold shares of the polynomial $`\tilde{a}^2`$ itself, not only of its values at the roots. $`R`$ denotes the polynomial of degree less than $`n`$ that takes the opened squares as its values at the roots. All the openings are correct if and only if $`\tilde{a}^2 - R`$ is zero at each root of $`\Phi`$, or equivalently if $`\tilde{a}^2 = Q\Phi + R`$ for some $`Q`$.

A tiny instance: modulo 5, the polynomial $`\Phi = Y^2 + 1`$ has the roots 2 and 3. If $`\tilde{a} = Y + 1`$, the outputs are 3 and 4, with squares 4 and 1. Then $`R = 2Y`$, and $`\tilde{a}^2 = Y^2 + 2Y + 1`$ equals $`\Phi + R`$ with $`Q = 1`$. A false second opening of 4 makes $`R = 4`$, and then $`\tilde{a}^2 - R`$ is not a multiple of $`\Phi`$.

### The quotient check

The *quotient check* tests this identity at one point while the values involved stay hidden. Pairwise *tags* carry it out: a tag is a linear MAC under the *tag key* of one checking party. A value $`x`$ of party $`j`$ is tagged for a checking party $`h`$ when $`h`$ has its tag key $`\Delta_h`$ and a random $`K`$, and $`j`$ has $`K + \Delta_h x`$. Because tags are additive, any public linear function of tagged values is tagged.

1. *Commitment.* Each party divides its share of $`\tilde{a}^2`$ by $`\Phi`$ and uses a hash tree to commit to the resulting part of the quotient $`Q`$.
2. *Coin toss.* The parties toss a point $`r`$ from an extension field much larger than the base field.
3. *Tagging.* Linearity in the noise lets tags on a few hundred noise terms cover $`\tilde{a}(r)`$. Each party sends its part of $`Q(r)`$ under a tagged mask, which hides $`Q(r)`$ and at the same time tags it. A proof from each party, with a second coin toss as its challenge, shows that its part of $`Q(r)`$ is consistent with the hash tree it committed to. $`\Phi(r)`$ is public, as is $`R(r)`$ except for tagged terms. Those terms appear because a square inside a circuit may be opened with a tagged value added to it, and that value enters $`R`$.
4. *Test.* The final step tests $`\tilde{a}(r)^2 = Q(r)\Phi(r) + R(r)`$ on hidden values. This needs a few hundred squares that are already known to be correct. They come from the squares checked in the previous batch. The first batch of a signer set has no such squares and obtains them through oblivious transfers. The parties open each tested value masked by the root of one of these squares and check those openings by their tags first; only then does a party send its share of the difference of the two sides, which under a false opening would show a value of the noise.

If an opening is false, then for every $`Q`$ fixed before the coin toss the two sides are distinct polynomials, and they disagree at almost every $`r`$. Whether the check is sound hinges on two conditions: the seeds have passed their check (next section), and the squares used in step 4 are correct.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/silent-squares-identity-dark.svg">
  <img src="../../figures/silent-squares-identity.svg" width="640" alt="Sparse noise expands to a polynomial whose values are the generator's outputs. Pairwise seeds give shares of its unreduced square. The opened squares are true when the square equals the quotient times the modulus plus their interpolant, so parties commit to the quotient, toss a point and test the identity there, where tags on the noise cover the value.">
</picture>

**Figure 1.** The parts of the quotient check are shares of the unreduced square, a committed quotient, and one test at a tossed point.

Testing many products as one identity at a point dates to [Ben-Sasson, Fehr and Ostrovsky, 2012](https://eprint.iacr.org/2011/629) (§2.7), and it is the fully linear proof of [Boneh et al., 2019](https://eprint.iacr.org/2019/188). [Li and Song, 2026](https://eprint.iacr.org/2026/283) derive such a proof from the cross products of a generator. [Boyle et al., 2026](https://eprint.iacr.org/2026/257) authenticate a linear test with tags on the noise. The unreduced square, which the generator computes in any case, is sufficient, with one committed quotient checking all outputs.

Squares are enough for an entire circuit. To multiply hidden bits $`x, y`$ with the help of a fresh output $`a`$, the parties open $`d = x + y - a`$. Because squaring leaves a bit unchanged, $`(x + y)^2 = x + y + 2xy`$. Solving for the product gives $`xy = ((d + a)^2 - d - a)/2`$, an expression linear in $`a`$ and $`a^2`$. Any product can be written as a difference of two squares, by the identity $`4xy = (x + y)^2 - (x - y)^2`$. Since bits, masks and responses of the Gyre circuit lie in one field, no values need to be [converted between fields](../test-opened/nunatak-ot.md#consistency-of-bits-and-residues).

## Checking the seeds

The seeds are made by an oblivious-transfer set-up, which hides the noise without checking it. A false seed puts an error into the shares of $`\tilde{a}^2`$, at a position that depends on an honest party's noise. If squares were opened straight away, a cheater could try the possible positions one after the other, each time subtracting from the opened values the error that its false seed would cause at that position. The correct position is the unique one for which all of them are squares. The cheater would spot it this way, undo the error and learn the positions of the honest noise. Two other forms of the quotient check fail too. In one, $`Q`$ is fixed after the point $`r`$, so the cheater can fit the identity at $`r`$. In the other, step 4 works with unchecked squares.

That is why the *seed check* tests the same identity on the seeds before any square is opened, requiring that at a random point the shares the seeds give sum to $`\tilde{a}^2`$. Boyle et al. do something comparable in §5.3 of their 2020 paper, where each key is checked with one random linear combination. A cheater passes only if it has committed to its error in advance.

Because that error depends on the honest noise, a passing batch answers one test on the noise. The assumption made by Boyle et al. is that ring-LPN stays hard under tests like these when they concern single positions only. If the seed check is the only safeguard, a cheater can also test bits of the noise values, and the problem becomes *ring-LPN with one affine test of the noise*. The resulting *light set-up* depends wholly on this assumption, which is of our own definition and has no known reduction to a studied problem.

The *check lane*, a second set-up, supersedes the seed check and limits the leakage to positions. It combines four mechanisms:

- a second, random value travels with each seed through the same transfers, and a cheater who moves a term to another position would have to guess that value;
- noise values enter the transfers under a redundant encoding, so the bits a cheater tests are almost uninformative about them;
- noise terms are checked separately, and a check that passes therefore probes only single positions;
- the leaves of a seed's tree are hashed with their indices, which stops equal strings on two leaves from cancelling.

Under the check lane [the seeds get somewhat longer](../../code/calc/variants/silent_squares_costs.py), and expansion carries the second value through every tree. No output is used before these checks have passed with all partners. Until the trees behind the tags on the noise are checked, a party sends such tags only after the checking party has committed to the tags it expects, since a false tree would let its builder read positions from them. Everything that follows on this page uses the check lane.

For noise at uniform positions, hardness under leakage on positions has been published in rings of one variable and, with two polynomials, in group algebras, themselves rings in several variables ([Li et al., 2025](https://eprint.iacr.org/2025/169), Definition 8.1). We invoke this hardness for *regular* noise, which has one term in each block of positions, and for four polynomials over a ring in two variables. On that reading, the aim is that a batch run with the check lane realizes shared arithmetic with abort against $`T - 1`$ static corruptions, for groups of up to 100 signers, where the arithmetic may leak everything up to the final check. The sketch treats the oblivious transfers and the correlations behind the tags (the pairs $`K`$ and $`K + \Delta_h x`$ above, which the literature calls vector oblivious linear evaluation, or VOLE) as ideal. Its adversary makes classical queries to random oracles and to an ideal cipher, the basis of the hash of the trees.

The sketch keeps a heuristic term for each call of the ideal cipher, one over the number of values of a leaf. A leaf holds [eight coefficients](../../code/calc/variants/silent_squares_costs.py) modulo $`q`$ or four modulo a 44-bit prime, so the term reaches 1 at $`2^{184}`$ or $`2^{176}`$ calls, under the level of ML-DSA-65. For 192 bits we double a noise weight published for 128 bits. In a table for other rings, over binary fields, the weight for 128 bits only is close to the doubled weight ([Li et al., 2025](https://eprint.iacr.org/2025/169), Table 4). The weight is therefore uncertain, and it may fall below the level of ML-DSA-65.

### Protocol rules

The signing key is stored with a MAC and is not used before the last check, following [unaided Moulin](moulin-unaided.md). In the single-scalar test this also applies to the autocorrelation that the test reads, a weighted sum of the products $`s_i s_i^\ast`$. This is accompanied by six simple rules:

- a signer joins only a set of $`T`$ distinct parties from the key's list;
- each commitment names its sender and its purpose, because a partner could copy a commitment that names no sender;
- each party computes every checked sum itself, as a coordinator could set a sum to zero.

Three further rules guard the key: each party forms $`\mathbf{A}`$ from the $`\rho`$ that it stores, since a matrix taken from a request reveals the key in the opened values; the key is loaded once under the same masks, since a second load, with a false MAC key, gives equations in the key; and an attempt is marked as spent before a share on a message leaves, since two challenges on one nonce give the key.

An attempt serves a message only after the quotient check and the signing-key test of its batch have passed. On a message, a party checks the tags of each round before it sends a share of the next, and in the Gyre circuit it releases its last share of an attempt only if that attempt passes the public test on sums that the party added itself; otherwise a cheater obtains responses of rejected attempts, which leak the key. Each output, mask and checked square serves once, also when batches overlap, and the square of an output that masks a value is never opened bare, since $`a^2`$ and $`d = x + y - a`$ reveal $`x + y`$.

Five more rules follow, and each blocks an attack. [A toy](../../code/calc/variants/silent_squares_inputs.py) at small sizes plays attacks of these kinds with a rule dropped. Of these, the first three stop attacks that recover the signing key, two of them by way of the seeds' trees. For every partner, a party holds an *offset*: its secret key for its transfers with that partner. The offset goes into every tree of that pair, and learning it is enough to open those trees, the noise and the key.

- *One tag key.* If a checking party held two tag keys, it could separate later sums into their components and recover the signing key over repeated failed runs. Hence each party's tag key is determined by its first transfers and held constant throughout its use. It is held in memory and never persisted. A restart or a failed check destroys it and everything that depends on it, because a tag key that survives failed checks can be recovered from them.
- *A hash key per tree and level.* A partner could steer many trees toward the same hash input and recover the offset they share. Every tree and level hashes under a separate key to prevent this. The key includes each party's own count of batches, so it does not repeat while the offset lasts, whatever the partner announces.
- *Complete levels.* When a tree whose size is not a power of two has branches removed, a path into those branches also reveals the offset. All trees are built with complete levels, and the extra leaves count in the sum of every level and in the last correction, though not in the outputs.

The remaining two rules concern the checks, guarding against a gradual leak of the key and a leak of the positions of the noise respectively.

- *Squares in the field of $`r`$.* If the first batch's checked squares came from transfers modulo $`q`$, a false input could pass by guessing one value. In the signing-key test, such leaks would accumulate over many failed batches into the key. Instead, the squares are taken in the extension field of $`r`$ and formed from every product of two polynomials, which means a false input is up against the whole of the partner's polynomial. The signing-key test reads no noise, so it draws its squares from the checked outputs of the batch into which the key is loaded. It adds up the differences between the loaded MAC and the loaded MAC key times the loaded signing key, with weights tossed after the load, multiplies the sum by a fresh hidden value, and opens only that product, which must be zero. Opened without the multiplier, a false load would show linear equations in the key. The test shares no square, nor any other hidden random value, with any other test of that kind. Without this separation, a cheater entering the true MAC key in one test and a false MAC key in the other would get linear equations in the signing key.
- *Short sums.* Should a check open a sum longer than its mask, a group of partners could solve for the positions of the noise. To prevent this, every coordinate carries a separate weight and the sum is no longer than its mask.

## Costs

Both circuits can be run on this mechanism. *Gyre on silent squares* seeks to keep the reduction to the unforgeability of an unmodified FIPS 204 signer. It leaves the signature's hash unprogrammed and builds its masks on MLWE, either at other sizes or as the lattice problems of ML-DSA-65 themselves with somewhat more outputs. *Moulin on silent squares*, by contrast, programs the hash. It opens fewer values per attempt, but longer ones, modulo its 44-bit prime, and it requires roughly a third as many attempts, because [its test](one-scalar-test.md) has roughly three times [Gyre's](../test-opened/gyre.md#cost) pass rate. One step of Moulin's proof deals with false values. Whether that step extends to pairwise tags is an open question, and the same holds for other steps of the proof under this mechanism.

For each batch, the seeds cost a fixed amount per partner, regardless of how long the batch is. A later signature, drawn from a batch that is already prepared, bears only its share of that cost. As a result, signatures become cheap when batches are long, and cheaper when groups are also small. Silent squares perform best in that setting. The seeds also account for the limitations:

- Because seeds are pairwise, the byte count grows with the group.
- A signer set's first signature has to wait for an entire batch.
- Expansion takes heavy computation, and the check lane adds to it.
- Since each tree level depends on the one above it, a long batch needs many short exchanges; expanding every tree simultaneously saves rounds but costs more computation.
- A batch can be used by only one signer set and is kept in memory, and cloning a live process reveals the key.
- An abort does not identify any party, and a new first batch is then required.
- A message is treated as signed as soon as one honest signer has sent a share on it, which is a weaker notion of signing, and key generation is assumed to be ideal.
- Solving a batch's ring-LPN instance at any later time reveals the batch's nonces and the key.

## A slimmed Gyre with ring-LWE multiplication

Large groups call for a different mechanism, one that uses neither seeds nor LPN. Unaided Moulin adds up ring-LWE ciphertexts, which keeps its byte count fixed as $`T`$ grows, and [Gyre with ring-LWE multiplication](moulin-steps.md) runs the Gyre circuit on this same mechanism. The slimmed variant simplifies that design in three places.

- *Direct pairs.* A hidden bit is derived from a random value whose square was opened. With that square public, the bit is a linear function of the value. Hence multiplying two such values with the mechanism's built-in product yields the product of two fresh bits, needing neither a mask nor an opening.
- *One coded MAC across the polynomials.* All eleven polynomials of a response are acted on identically by the challenge. For this reason, in each NTT slot their eleven values are encoded with a Reed–Solomon code that has five parity positions, and each of the sixteen positions is given one short MAC key. Since a false value alters at least six positions, it has to defeat six keys.
- *A tagged key share.* The key share is stored alongside a tag and is brought into a session under a mask. A single hidden test against the tag takes the place of the tests of the key's image and of the form of each of its trits. The share enters only after the mechanism's check, since values may leak until then. The test opens its sum only multiplied by a hidden value of an extension field, and on a message the mask of the response is opened only after the check under the coded MAC has passed.

The variant is a sketch, for static corruption and ideal key generation, with masks under MLWE at other sizes. [The mechanism](preprocessing-engine.md) works modulo a 44-bit prime, and whether its proof extends to $`q`$ is open.

A further saving comes from reusing nonces. Gyre opens a value $`\psi'`$ for its second test, the test at which most attempts fail. If $`\psi'`$ is opened first, the nonces of failed attempts remain unopened and can be used by a later session. A nonce is freed by a failure on $`\psi'`$ and by nothing else, and such a failure ends its attempt permanently. Each freed nonce is bound to a single new attempt at a time and is marked as spent before its response is sent, because two responses on the same nonce reveal the signing key. The difficulty is that the mechanism may leak its values until its check, while a reused nonce enters before that check as an *outside value*. For reuse, the mechanism needs a second property: honest shares stay hidden until the check while the run is still able to pass. We expect programs to have it if they open outside values only under their own masks and check those openings in a separate step after the pass. We also expect that a reused nonce can be opened that way. Both the property and the variant with a programmed hash and local masks remain open.

## Comparison of mechanisms

How the mechanisms compare depends on the number of signers and on whether the proof programs the signature's hash or leaves it unprogrammed.

- **Small groups, unprogrammed hash.** Among these mechanisms, grounding the preprocessing in ML-DSA's lattice problems (the approach of [Nunatak on oblivious transfer](../test-opened/nunatak-ot.md)) is affordable only for two or three signers. Because Gyre on silent squares amortizes the cost of its seeds across a batch, it is appropriate for a signer set that signs [dozens of messages](../../code/calc/variants/silent_squares_costs.py) back to back. Computationally it is heavy, needing [136 to 198 tree leaves](../../code/calc/variants/silent_squares_costs.py) per output and partner. Its assumption is ring-LPN with leakage on positions, and its treatment is only sketched.
- **Large groups.** Here the ring-LWE mechanism, with a cost that does not depend on $`T`$, outperforms pairwise seeds.
- **The lower limit they share.** Every one of these mechanisms sends at least the openings made by its circuit. Nothing goes below that except [Graupel](graupel.md), which swaps the mechanism for an encrypted seed. It depends on an assumption that has no known reduction to a studied problem, or, in [a form with no key cycle](graupel-seed.md#assumptions-closer-to-ml-dsa) that requires a large table, on a studied problem distinct from ML-DSA's lattice problems.

The binary adder of Nunatak opens many fewer bits than either circuit on this page. With its seeds and a check borrowed from [silent norms](../test-opened/silent-norms.md), the binary adder on generated products would consequently be a candidate with the standard signature distribution, though its parameters are open.

## Prior work

The method of generating bits from squares is due to Damgård et al., the generator and its key check to Boyle et al., and the test at a point to Ben-Sasson, Fehr and Ostrovsky and to Boneh et al. Ring-LPN with one affine test of the noise has related forms. [Boyle et al., 2019](https://eprint.iacr.org/2019/1159) define LPN with static leakage, one guess at the positions (appendix C.4, Definition 22). [Ferret](https://eprint.iacr.org/2020/924) defines static, functional leakage on the positions (appendix E.2, Definition 5). [Agarwal, Raghuraman and Rindal, 2025](https://eprint.iacr.org/2025/2294) take a wider leakage on the support as an assumption (§12, Assumption 12.3).

See also [the overview of preprocessing mechanisms](preprocessing-ladder.md), [unaided Moulin](moulin-unaided.md), [Nunatak on oblivious transfer](../test-opened/nunatak-ot.md), and [the single-scalar test with four optimisations combined on this mechanism](joined-scalar-test.md).
