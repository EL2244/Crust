# A staged nonce on a subset of rows, and a shorter prime

Here we describe a variant of [the swapped staged nonce](staged-swapped.md) in which the jointly secret nonce covers four or five of the six rows of $`\mathbf{y}'`$ and the remaining rows, those that need few hints, keep a local nonce. We also give a shorter prime for one preprocessing mechanism, obtained from a ring of order $`q`$, and describe what a jointly secret nonce would still have to send if correlated randomness were free. The variant draws on the swapped staged nonce and on [the combined analysis of the levers](joined-scalar-test.md).

## Background

An ML-DSA response adds the key, multiplied by the challenge, to a nonce. The nonce must hide the added term, which we refer to as the *shift*. The swapped staged nonce hides the shift in two stages, in the setting where every signer but one may be corrupt and no helper takes part:

- First, each signer tests a local piece of the nonce, following [Glaze](glaze.md).
- The group spends a jointly secret nonce once those pieces have passed, and not before. This nonce comes from a preprocessing mechanism, Moulin's for example, and no coalition of corrupt signers can bias it.

The joint nonce is expensive and accounts for most of the traffic. In the swapped form it covers all six rows of $`\mathbf{y}'`$, the nonce on the six rows of $`\mathbf{s}_2`$.

Not all rows cost the same. ML-DSA rounds the coefficients of each row to their high bits. When a coefficient lies near a rounding boundary, the shift can push it across, and the signature must spend a hint to correct this; the verifier accepts only a limited number of hints. A [centred row](glaze-centred.md) is moved away from the rounding boundaries by a public offset, stored in its public file, and as a result almost never needs a hint. Its nonce can be much wider, and on that row a wide local piece hides the key inexpensively. In the variant presented here, such rows stay local and only four or five rows are joint.

## Choice of joint rows

Each polynomial of the key can be hidden in either of the following ways.

- **By the local pieces.** Each of the $`T`$ signers contributes a separate piece, with the result that the shift enters about $`T`$ times. That raises the exponent in the count of attempts Glaze's test requires (an attempt is one nonce used with one challenge).
- **By the joint nonce.** The shift enters only once, but each joint nonce spent is longer by one row.

It follows that a polynomial should go on the joint nonce when its shift is large relative to the margin the verifier allows. Because that margin is small on the rows that spend hints, those rows are joint, whereas the centred row has margin to spare and stays local.

The key is split accordingly. Denote by $`J`$ the set of joint rows. On the rows in $`J`$, $`\mathbf{s}_2`$ is distributed as the standard specifies and is held in Shamir shares. Elsewhere, and for $`\mathbf{s}_1`$, the key is held in Glaze's pieces. With five joint rows only the centred row is local; with four, one further row is local. Fewer joint rows mean more attempts. A joint nonce, however, is spent only once the local pieces pass rather than on every attempt, and each one is smaller.

The construction is a sketch, and its analysis treats the mechanism for the joint nonce as ideal. It assumes the setting of the swapped form:

- $`T - 1`$ static corruptions and a corrupt coordinator;
- a key from a dealer;
- exactly $`T`$ signers, drawn from sets listed before the deal;
- classical queries, exact samplers and at most $`2^{60}`$ tested nonces.

The verifier runs ML-DSA-65 as specified in FIPS 204, without modification, under a single long-term key.

## Security argument

All the rules in [the limitations of the swapped form](staged-swapped.md#limitations) still bind, among them the refusal of a batch prepared for another key, which would sign regardless and leak the key. The argument for the swapped form applies here with four changes. The third is essential to the security of the key.

1. Glaze's test now reads six or seven polynomials, the five of $`\mathbf{s}_1`$ and the local rows, at two or three nonce widths.
2. A prepared joint nonce spans five or four rows of 256 coordinates, not six, and so has 1,280 or 1,024 coordinates. Nonces are combined in blocks by the mechanism, and a block now contains more of them. Moulin's rejection theorem is stated for a fixed number of nonces in each block, and for the new numbers it must be proved again.
3. A key has exactly one parameter set: that set fixes $`J`$ for every pool of coins and every batch of nonces. Drop this rule and the key is lost: a pool or batch prepared for another set of rows leaves one row wholly untested, but signatures are still produced from it. Each released response then includes the shift of that row under a nonce that no test has checked, and enough releases let the corrupt signers recover the key. A pool that treats a joint row as local leaks fastest: there a single honest nonce is all that hides the row. On a batch the joint nonce is wider, so the attack needs more releases.
4. The mechanism checks the stored key share as it loads it, and a corrupt signer can satisfy that check by guessing the loaded value. To prevent this, the share includes one extra uniform element, so that no guess of the key lets a false loading pass the check. The element is loaded under the same MAC key as the key share and enters the same check, under a one-time key of its own. In a separate check it would not serve, since the check on the key share would still show a right guess, and on the one-time key of another row a false loading would pass.

## Cost

Each joint nonce is one or two rows shorter than the six of the swapped form, and the added local attempts take back part of that saving. The saving peaks where a joint coordinate costs a lot, which is the case for mechanisms with short sessions.

## Limitations

- Because not all rows of the key have the same width, its MLWE instance differs from that of a stock key. The widths must be chosen by weighing them against [the cost models](../../security/margins.md#five-cost-models), using an estimate that handles the rows one by one, each at its actual width.
- One corrupt signer can waste nonces and escape identification.
- Only the listed signer sets can use the key.
- No parameter set is specified.
- How Glaze's coins interact with the sessions of the joint-nonce mechanism is open.
- [Long silent batches](joined-scalar-test.md), the mechanism that the next section shortens, are a sketch.

## A ring of order q

The second part deals with one mechanism for the joint nonce: *long silent batches*. Here the parties expand short seeds into correlated values, and all they exchange is openings of masked values modulo a 47-bit prime $`P`$. The bulk of the traffic is these openings, and a shorter $`P`$ would lessen it.

The test itself needs many fewer bits. It acts on one number, the logarithm of the acceptance ratio scaled to an integer. This number is represented modulo $`P`$, and the modulus must span a range of about six log-ratio units. With the two parts of the nonce at scales 4 and 16, one unit is the integer $`\sigma_x^2/8`$. At [the variance of signs on lines](../../specs/signs-on-lines.md#2-profiles) with 18 directions this is about $`2^{35.8}`$, so six units take 38.4 bits. The bits beyond those are needed only so that the field contains the roots of unity of a long ring. A batch uses these roots as the evaluation points at which it stores its hidden values.

There is already a suitable ring. The mechanism lifts the values of the batch to the ML-DSA modulus $`q`$, and for this lift $`q`$ must divide $`P - 1`$. All $`q`$-th roots of unity then lie in the field, and $`Y^q - 1`$ splits into $`q`$ linear factors. We refer to this as *a ring of order* $`q`$. A root of unity of order 512 is still needed for the product with the key. The prime $`43{,}008q + 1`$ has such a root, and with 38.4 bits it is large enough at both scales.

[Li et al., 2025](https://eprint.iacr.org/2025/169) (section 9.1) suggest a prime order dividing $`P - 1`$ to defend against *folding*, an attack that shortens an LPN instance without adding terms to its noise. They argue that such a ring has no factor $`Y^d - a`$ with $`1 \lt d \lt q`$. They add that a prime order rules out regular noise, which has one term in each block. Our ring keeps regular noise by means of a second variable of order 32. That gives the group subgroups, and their argument covers only the first variable. The effect of this on the number of noise terms required is not known.

The shorter prime brings these costs:

- The extension fields for tags and checks must have a degree one higher.
- In the tree that expands a seed, every leaf holds eight values, not four.
- Transforms whose length is prime are evaluated as convolutions ([Rader, 1968](https://doi.org/10.1109/PROC.1968.6477)).

The constants of the test are not computed at this prime, and key generation needs other gadgets. Glaze's test needs a longer prime for its coins, so we do not know whether a staged nonce can use this ring.

## Cost with free correlated randomness

Assume that every product of two parties' seed values costs nothing, in any ring, and that checks cost nothing either, so that only openings are sent. This assumption shows what a seed-based generator, however good, leaves to be sent for a jointly secret nonce. The model compares designs and is no lower bound; a lower bound is given in [the bound on opened squares](../walls/opened-squares.md).

The following designs illustrate what cost remains.

- **Signs on lines.** Random signs fill the columns of a grid, and each entry of the nonce takes its signs along one line through the grid. Each entry multiplies a sum of 5 signs by a sum of 94. After the square of a sign is opened, the sign depends linearly on its hidden value. An entry thereby expands into $`5 \times 94 = 470`$ products, each costing nothing under the assumption.
- **Frazil's tables.** The nonce of [Frazil](frazil.md) is drawn from small tables evaluated on shared bits. If the seeds supply the products of the masks on a gate's input wires, that gate opens a single bit.

The count that the bound permits is attained by no known nonce construction.

The seeds that known generators need for these correlations are expensive. For signs on lines the cause lies in the geometry. A line crosses the columns of the grid at shifted positions, and each shift puts a separate factor on every term of the generator's noise, whereas a seed reflects only the sum of the exponents of two terms. Hence a seed needs a separate payload per direction and per pair of columns.

## Related work

The test order and the security games come from [the staged nonce](staged-nonce.md) and its swapped variant. [A pooled pick](glaze-pooled-pick.md) handles the same setting in another way, using one nonce with many challenges in exchange for many rounds.

The ring of order $`q`$ follows Li et al., 2025, who proposed it to counter folding.

Sources for the model with free correlations:

- [Boyle et al., 2020](https://eprint.iacr.org/2022/1035) (sections 7.5 and 7.6) give masks that follow a circuit from seeds, with a separate set of seeds per product of two masks.
- Frazil's tables could use triples instead, following [FOLEAGE](https://eprint.iacr.org/2024/429); for those triples, [Bouillaguet et al., 2025](https://eprint.iacr.org/2025/892) report parameter sets that are broken.
- The count of one opening per gate comes from [Beaver, 1991](https://doi.org/10.1007/3-540-46766-1_34) (sections 2 and 2.1), where a random mask on every wire leaves a single opened correction per multiplication gate.
