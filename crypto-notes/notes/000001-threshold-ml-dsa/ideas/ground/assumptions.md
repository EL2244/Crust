# Assumptions beyond ML-DSA

This page sorts the assumptions that a threshold signer must make beyond ML-DSA into [rungs](../../terms.md#rung), ordered by distance from the standard, and gives the lemmas that shift a design toward it. The prerequisite is [two ways to simulate a signer](proof-recipe.md), which describes the two kinds of proof whose end points the rungs sort. [The list of terms](../../terms.md) defines the names that recur.

We treat ML-DSA as unforgeable: no adversary with a signing oracle forges under a key output by the standard's KeyGen. For a given design, the question is how much insecurity it adds, and the answer comes from a reduction. The proof of a design bottoms out in some problem, and the design is as secure as that problem minus the reduction's loss. These end points are grouped into rungs according to how distant they are from the standard, with rung 1 the closest. For many designs, a slight change to a distribution shifts the design by one rung toward the standard. The lemmas for such shifts are in the [section on adding noise](#adding-noise-to-an-mlwe-secret).

The word *stock* refers throughout to FIPS 204 exactly as specified, whether for a key, a signer or a secret.

## The rungs

A proof constructs a simulator that acts as the honest parties without access to the key. The protocol is free to reveal anything that the simulator can imitate under an assumption. Rungs further out grant the simulator more latitude, which in turn admits cheaper protocols (Table 1).

| Rung | We assume | The simulator may | The protocol may |
|-|-|-|-|
| 1 | ML-DSA, ML-KEM and SHA-3 are secure | ask a stock signer for signatures | reveal what a stock signer reveals |
| 1, hash programmed | the same, with SHAKE as a random oracle | pick $`c`$ first, and set the hash to return it | choose its own nonce and test, under a stock key |
| 2 | ML-DSA-65's own instances of MLWE, SelfTargetMSIS and MSIS | replace $`\mathbf{A}\mathbf{s}_1 + \mathbf{s}_2`$ by a uniform vector | sum a key from pieces, and mask by fresh MLWE samples |
| 3 | the same problems at other distributions or sizes | do the same for narrower secrets, or for secrets that have leaked in part | shrink the key, or skip the test |
| 4a | ring-LWE, LWR, forms of LPN and of restricted decoding; ring-SIS and SIS on bits | replace large ciphertexts by noise; take a commitment in another ring as binding | multiply under encryption; fold a proof on lattices |
| 4b | no known reduction | replace evaluation keys by noise; treat one hash as both oracle and circuit | compute deeply under one key; merge proofs |

**Table 1.** The rungs and what each allows. The problems of rungs 3 to 4b are described in [their own section](#rungs-3-and-4-other-parameters-and-other-problems).

Each design receives two rungs. The *core* rung records what the distribution of the signature itself, the *core*, demands. The *machinery* rung records what is needed by the *machinery*: the MPC, encryption, proofs or channels that compute the signature. The farther of the two sets the rung of the design. With its core on rung 1 and its machinery on rung 4b, a design is on rung 4b.

A third mark notes how the proof handles the hash $`H`$: left alone, programmed as a random oracle, or left alone while a second hash, that of a proof system, acts both as an oracle and inside a circuit. This mark can separate two designs that are both on rung 1.

Figure 1 arranges the problems by rung. The sections that follow explain the reductions between them. In a *key-only forgery*, or no-message forgery, the forger knows the public key and has seen no signature.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/methods-reductions-dark.svg">
  <img src="../../figures/methods-reductions.svg" width="640" alt="The assumptions by rung, with arrows for reductions.">
</picture>

**Figure 1.** Each arrow leads from a premise to what it implies. The arrow from key-only forgery to full unforgeability depends on a random oracle. Along the heavy arrows a design moves from rung 3 to rung 2. Hint-MLWE, defined below, rests on MLWE with a Gaussian secret, and the portion of that secret an attacker does not yet know is wide after few leaks and narrow after many.

## Rungs 1 and 2: the standards and their lattice problems

A user of post-quantum standards already trusts everything on rung 1, except that many proofs also model SHAKE256 as a random oracle. The members of rung 1 are ML-DSA-65 and three primitives used as black boxes. Pairwise keys come from the IND-CCA security of ML-KEM and allow private values to cross an untrusted coordinator. [Rime](../test-split/rime.md), [Gyre](../test-opened/gyre.md), [Pingo](../test-hidden/pingo.md) and other designs base their identity keys on the unforgeability of ML-DSA-87, which has a larger margin to absorb the loss over many keys. Pads, tags and digests are built from symmetric primitives of the SHA-3 family.

AES-256 also belongs to rung 1, as a pseudorandom permutation under a hidden key, because some designs are costed with the machinery that evaluates the circuit running on streams from AES-256. [The tables of assumptions by design](../../security/ladder.md#3-summary-by-design) mark AES in the rows that use it. Where a design also needs an ideal cipher or a [bound on short fixed tests of the cipher](../../proofs/frazil-streams.md#1-the-theorems), the tables list it as an added premise.

Those tables also list TurboSHAKE256, which some forms of designs regard as a random oracle next to SHA-3. Most of these forms run on a *lasting engine key*, a key that the machinery sets up once and then keeps. TurboSHAKE256 uses 12 rounds and is assumed separately. Moraine's [aggregates](../../terms.md#aggregates), proofs that substitute for a list of standard signatures, model SHA-512 as a random oracle, and we assign this premise to rung 1.

Rung 2 contains the lattice instances that the standard's proof uses: MLWE with a 6 by 5 matrix and secrets uniform on $`[-4, 4]`$, SelfTargetMSIS at norm 724,481, and MSIS at about twice the verifier's bounds. MSIS is the problem of finding a short nonzero vector in the kernel of $`[\mathbf{A} \mid \mathbf{I}]`$, and it underlies strong unforgeability.

In the random oracle model these instances imply that ML-DSA is unforgeable <sup>[Lean](../../lean/Common/Ladder/Statement/Stock.lean "StockFromLattices")</sup>. [Barbosa et al., 2023](https://eprint.iacr.org/2023/246), Theorem 4, prove this for the ordinary form and a simpler signer whose matrix and nonces are sampled. [Kiltz, Lyubashevsky and Schaffner, 2018](https://eprint.iacr.org/2017/916), section 4.5, prove the [strong form](../../terms.md#strong-form) by way of a step from key-only forgery. Barbosa et al. correct the proof of that step for the ordinary form, and [Devevey et al., 2023](https://eprint.iacr.org/2023/245) treat both forms (Theorems 10 and 11 of the revised version), given also a simulator of rejected attempts. An *attempt* pairs a nonce with a challenge. The signer rejects most attempts and releases one of them.

In principle this makes rung 2 a stronger assumption than rung 1. In practice the standard's parameters were fixed from estimates of the cost of these instances.

### From our games to the standard and the published problems

Setting aside [the low bits of the key](#the-low-bits-of-the-public-key), our games deviate slightly from the standard in two respects. First, the games sample keys and nonces uniformly, whereas the standard derives them from seeds. Second, the games call the hash in two steps, as Verify does, whereas the published form of SelfTargetMSIS has one oracle onto challenges. The gap is spanned by [two bridges](../../proofs/ladder-lemmas.md#bridges-to-the-published-problems-and-to-the-standard).

**To the standard.** The first bridge begins at games with a uniform matrix, with or without further random oracles next to them, or with ExpandA modelled as one. It links them to the internal functions of the standard with hedged signing, with loops that stop after a bounded number of tries. It also links them to Algorithms 2 and 3, for forgers that keep their form <sup>[Lean](../../lean/Fips204/UniformMatrix.lean "uniformMatrix, bothBridges"), [Lean](../../lean/Fips204/Beside.lean "beside, bridgesBeside, keyOnlyBeside")</sup>. On the standard's side, sampling the challenge uses at most 256 bytes of its hash stream, as the code does. This limit is a premise of the bridge, and a challenge that would need more bytes returns no output ([bounds in Lean](../../lean/BOUNDS.md#s4)). The version of the bridge that is joined to the theorems for the designs holds for classical forgers and a random $`G`$; versions with a fixed $`G`$ (SHAKE128 itself) or a fixed $`H`$ are not joined to them <sup>[Lean](../../lean/Fips204/Main.lean "derived, derivedBack, fixedForward, fixedBack")</sup>.

A forger against Algorithms 2 to 5 gives a forger against the internal functions with the same chance, if a pre-hashed message is read as its identifier and digest <sup>[Lean](../../lean/Fips204/External.lean "external")</sup>. On the messages themselves, Algorithms 4 and 5 add at most the chance that the forged message and a requested one collide under the pre-hash function, a fixed function apart from the random $`H`$ <sup>[Lean](../../lean/Fips204/OnMessages.lean "onMessages")</sup>. Lean does not bound this term. For a random function with $`n`$ bits of output, $`Q`$ classical calls find a collision with chance up to $`Q^2/2^{n+1}`$. At $`2^{128}`$ calls this is 1/2 for 256 bits and $`2^{-129}`$ for 384 bits, the least that gives the strength against collisions that [the standard asks for](../../specs/mldsa-interface.md) at ML-DSA-65.

The bridge does not cover deterministic signing (votes, links and some identity keys), a derived $`\mathit{rnd}`$, or the other parameter sets (many identity keys). [A lemma on paper](../../proofs/resets-lift-short-keys.md#1-model-counts-and-terms) reduces ordinary forgery under chosen $`\mathit{rnd}`$ to the hedged signer. [Note 000007](../../../000007-verified-ml-dsa/README.md#the-game) goes from the lattice problems to its own code at all three parameter sets under chosen $`\mathit{rnd}`$, with both hashes random.

**To the published problem.** For classical solvers, the second bridge leads to the published problem with one oracle <sup>[Lean](../../lean/Common/Ladder/Statement/OneOracle.lean "OneOracle")</sup>. A solver with $`n`$ calls is converted into one with $`n + 2`$ calls whose reduction draws nothing except uniform bytes, at a loss of $`(n+2)^2/2^{384}`$ and $`(2n+5)/2^{400}`$. From $`2^{192}`$ calls on, the bound is therefore trivial <sup>[Lean](../../lean/Common/Ladder/UniformDraws.lean "uniformDraws")</sup>. [A finer step on paper](../../proofs/ladder-lemmas.md#bridges-to-the-published-problems-and-to-the-standard), whose reduction also draws a biased coin, has $`(n+2)2^{-271.8}`$ in place of the first term.<sup>[computed](../../code/calc/terms/aggregate_rounds.py)</sup>

## Rungs 3 and 4: other parameters and other problems

Rung 3 leaves the problems unchanged and varies the parameters, and no instance can borrow another's estimate. Three forms of MLWE sit on this rung.

**MLWE at a different distribution.** The verifier accepts roughly [ten times as much noise](mldsa.md#noise-budgets) on $`c\mathbf{s}_1`$, which is limited by a norm, as on $`c\mathbf{s}_2`$, which 55 hints must absorb. Designs that use this widen $`\mathbf{s}_1`$ and narrow $`\mathbf{s}_2`$, and the key then follows a nonstandard distribution.

**Hint-MLWE.** A design without rejection outputs noisy products $`c\mathbf{s} + \bar{\mathbf{y}}`$, where $`\bar{\mathbf{y}}`$ is the nonce on both key parts, and the leakage from them piles up. Hint-MLWE asserts that MLWE is hard even with these products in hand. (The name calls these products hints. They have nothing to do with the hint in a signature.) If the nonces are Gaussian, a Gaussian secret is still Gaussian after these products are seen, but narrower, and centred at a point that the products define. From this, Hint-MLWE for Gaussians reduces to MLWE with a narrower secret ([Kim, Lee, Seo and Song, 2023](https://eprint.iacr.org/2023/623), Theorem 1).

We give the reduction for uniform challenges, with a rounded secret whose fractional parts are published, at almost the *residual deviation* (the one that the hints leave) in the worst direction, if the leakage lowers the variance by 4 or more. It costs a factor on the chance of a win, which is cheap for search games, whereas the additive form adds about $`N \cdot 2^{-99}`$ for $`N`$ hints ($`2^{-89}`$ at 1,024) <sup>[Lean](../../lean/Common/HintMlwe/Statement.lean "HintToRounded, HintMlweToRounded")</sup>.

Hint-MLWE also reduces to ML-DSA-65's MLWE, with the loss that the next section states for a Gaussian just below the residual deviation <sup>[Lean](../../lean/Common/Ladder/Statement/Hint.lean "HintDirect"), [Lean](../../lean/Common/Ladder/Statement/Classes.lean "HintClasses, HintMasses, SharpRenyi")</sup>. That loss is on the chance of a win. The reduction starts at a deviation of 3, where it loses 146 of 192 bits by the exact class sums,<sup>[computed](../../code/calc/methods/deconvolution.py)</sup> and the loss falls to about a bit or less once the deviation reaches 6. The bound adds the chance that the challenges leak more than the residual deviation allows for, which is under $`2^{-181}`$ in [an example with 1,024 hints](../../proofs/ladder-lemmas.md#changing-the-distribution-of-the-secret). The reduction's bound on the advantage in the decision problem is void up to 5.7 and under $`2^{-128}`$ only from 20 on <sup>[Lean](../../lean/Common/Ladder/Statement/Classes.lean "LowWidths"), [Lean](../../lean/Common/Ladder/Statement/Counts.lean "KeySizes")</sup>.

**MLWE at a different size.** It appears in commitments and digests inside a protocol, and in [machinery on modules](../test-hidden/preprocessing-ladder.md#modules-over-ml-dsas-ring), which computes over modules of the same ring as ML-DSA.

Many designs with Gaussian keys finish at a fourth form, [MLWE with continuous errors](../../security/ladder.md#2-notation-and-conventions), where the errors are real numbers. At our narrowest widths, no reduction from it to MLWE with integer errors is known to us. Up to rounding, its normal form is [MLWE on a grid](../../proofs/rime-variants.md#5-estimates-of-the-share), which is where [Glaze](../test-hidden/glaze.md) ends for $`T \lt N`$. In that form the integer secret is Gaussian around known fractional centres. We use these forms over modules and at two widths. At the widths that Glaze and Pingo use on ML-DSA-65, a bound that ends at these forms also ends at MLWE with integer errors of slightly smaller width. The cost is a factor of about 2 and an instance that is cheaper to attack by about four bits.<sup>[proof](../../proofs/rime-variants.md#5-estimates-of-the-share), [estimated](../../code/calc/rime/continuous_errors.py)</sup>

Rung 4a departs from ML-DSA's ring or from its problems. Homomorphic encryption is typically built on *ring-LWE* in degrees of many thousands. Some low-cost generators of correlated randomness work with *LWR*, in which rounding does the job of noise, and some need *restricted decoding*, in which the noise is confined to a small subgroup. Products expanded from short seeds need forms of *LPN*, a problem with sparse noise. A [lattice aggregate](../aggregate/lattice-aggregate.md) of signatures bases its commitments on SIS over other rings and moduli, several of rank 1 (ring-SIS), and the last tiers of its deeper hash trees on SIS on bits.

Rung 4b has no known reduction. *Circular security* is the assumption that evaluation keys, which encrypt the key under itself, are pseudorandom. A circuit that never bootstraps can sidestep it by encrypting each key under a later one. One variant of Graupel, [Graupel with no key cycle](../test-hidden/graupel-seed.md#assumptions-closer-to-ml-dsa), does this and needs a larger table to do so. *Heuristics on hashes inside proofs* come up when one proof checks another and thereby treats a hash as both oracle and circuit.

## Adding noise to an MLWE secret

Many designs begin on rung 3 because their secrets are not uniform on $`[-4, 4]`$. The lemma below often brings them to rung 2.

From an MLWE challenge $`(\mathbf{A}, \mathbf{b})`$ and a vector $`\mathbf{s}'`$ drawn from any distribution, form $`\mathbf{b} + \mathbf{A}\mathbf{s}'_1 + \mathbf{s}'_2`$. This map sends a real sample to a sample for $`\mathbf{s} + \mathbf{s}'`$ and a uniform sample to a uniform one. It follows that independent noise added to an MLWE secret never helps the attacker (a standard step, used in [Bai et al., 2018](https://eprint.iacr.org/2015/483), section 5): a stock secret plus anything independent is no easier than the stock instance, and the reduction loses nothing <sup>[Lean](../../lean/Common/Ladder/Statement/Convolve.lean "Convolution")</sup>.

Two cases follow directly.

- A key that is a sum of *pieces* (short parts, each known to the party that made it), with one honest piece that is a stock secret. The public image of the honest piece must stay hidden from the other parties until their pieces are fixed, or they could cancel it and leave a key they control <sup>[Lean](../../lean/Common/Ladder/Statement/Forgery.lean "Planting")</sup>. When they may choose their pieces after seeing it, [an attack](../../code/experiments/attacks-earned/variants/ramp-keys-open-at-once.toml) comes away with a certified key and a forgery <sup>[measured](../../code/calc/variants/shared_keys_toy.py)</sup>.
- A mask uniform on $`9m`$ consecutive values, for some positive integer $`m`$. A stock coefficient covers nine consecutive values, so the mask splits into a stock secret plus 9 times a value uniform on $`m`$ steps. A mask on 18 values has this form, for instance, and one on 16 does not.

The step is the lattice analogue of rerandomizing a key by $`g^r`$ ([Kiltz, Masny and Pan, 2016](https://eprint.iacr.org/2016/191); for lattices [Alkeilani Alkadri et al., 2020](https://eprint.iacr.org/2020/1149)). If many keys share a matrix, a single target suffices for all of them. The proof's SelfTargetMSIS target is a uniform $`\mathbf{t}`$. Each key is $`\mathbf{t}`$ plus the image of a fresh short vector, and the proof knows that vector. Under MLWE these keys look uniform and independent, at the expense of as many terms as there are keys, and a key-only forgery under any of them solves the shared SelfTargetMSIS instance <sup>[Lean](../../lean/Common/Ladder/Statement/Forgery.lean "Shifts")</sup>. For real keys to look uniform, each needs one more term. [A wider shift with freshly drawn low bits](../../proofs/many-keys.md#2-one-selftargetmsis-target-serves-all-keys) needs only this further term <sup>[Lean](../../lean/Common/Ladder/Statement/Plant.lean "PlantedKeys")</sup>.

### Decomposing a wide Gaussian

The third case is that a wide Gaussian contains a stock secret. Here $`D`$ is the distribution of one coefficient, and $`D(x)`$ is the probability it assigns to the value $`x`$.

The idea is to split the distribution into boxes nine values wide, matching the width of a stock coefficient's range (Figure 2). Such a box is the distribution of a stock coefficient translated by an offset $`\nu`$. When $`D`$ is a mixture of these boxes, a draw from $`D`$ can be made as a draw of $`\nu`$ followed by an independent stock coefficient, that is, as a stock secret plus noise.

The decomposition has one obstruction. A stock coefficient has exactly one value in every residue class modulo 9, so a stock secret plus anything independent is uniform modulo 9. A distribution $`D`$ can decompose like this only if it gives the nine classes equal weight. If $`D`$ is bell-shaped, there is no other obstruction.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/methods-deconvolution-dark.svg">
  <img src="../../figures/methods-deconvolution.svg" width="640" alt="A discrete Gaussian drawn as a stack of boxes nine values wide.">
</picture>

**Figure 2.** A Gaussian with $`\sigma = 6`$ equals, up to a ratio of $`1 \pm 0.0003`$, a mixture of boxes nine values wide, with a box at every offset. Three of them are marked. A draw from it first selects a box (the offset $`\nu`$) and then a stock secret in that box.

We find the distribution of the offset $`\nu`$ through $`F_\nu(y)`$, the probability that $`\nu`$ is at most $`y`$. The probability that a stock coefficient plus $`\nu`$ equals $`x`$ is a ninth of $`F_\nu(x + 4) - F_\nu(x - 5)`$, the probability that $`\nu`$ lies in $`[x - 4, x + 4]`$. We ask that this difference equal $`9D(x)`$. When the condition is also written at $`x - 9`$, $`x - 18`$ and so on and the copies are summed, the differences telescope to $`F_\nu(x + 4) = 9(D(x) + D(x - 9) + \dots)`$.

As $`x`$ goes to infinity through its class modulo 9, the left side tends to 1 and the right side to $`9p_x`$, with $`p_x`$ the mass that $`D`$ puts on this class. The right side divided by $`9p_x`$ is $`F(x)`$, the probability that a draw from $`D`$ is at most $`x`$ given that it lies in the class of $`x`$. If we set $`F_\nu(x + 4) = F(x)`$, the distribution of the sum is

```math
(U[-4,4] \ast \nu)(x) = \frac{F(x) - F(x - 9)}{9} = \frac{D(x)}{9p_x}
```

The last thing to check is that $`F_\nu`$ is a distribution function, which holds only if $`F`$ is nondecreasing in $`x`$. Restricted to one class, $`F`$ is nondecreasing by definition. When $`D`$ is log-concave, in the sense that $`D(x+1)/D(x)`$ decreases as $`x`$ grows, $`F`$ increases from every $`x`$ to $`x + 1`$ as well, across class boundaries. Discrete Gaussians are all log-concave.

The conclusion is that $`D`$ is a stock secret plus noise, up to the pointwise ratio $`9p_x`$ between the two <sup>[Lean](../../lean/Common/Ladder/Statement/Convolve.lean "Deconvolution")</sup>. When the nine classes weigh the same, the ratio is 1. No other distribution of the offset does better in any Rényi divergence <sup>[Lean](../../lean/Common/Ladder/Statement/Convolve.lean "Nearest") for finite orders above 1; [proof](../../proofs/sums.md#3-from-a-gaussian-piece-to-ml-dsa-65s-own-instance) for the other orders</sup>.

For a Gaussian of standard deviation $`\sigma`$, wherever it is centred, this ratio is close to $`1 \pm 2e^{-2\pi^2\sigma^2/81}`$ coefficient by coefficient <sup>[Lean](../../lean/Common/Ladder/Statement/Convolve.lean "Gaussians")</sup>. A forgery game can absorb it as a factor or through Rényi divergence. Taken directly as a factor, the largest ratio, raised to the power of the number of coefficients, multiplies the forger's success probability. At $`\sigma = 6`$ the ratio is approximately 1.00031, and across the 2,816 coefficients of an ML-DSA-65 secret key (eleven polynomials of 256) the loss is 1.3 bits. Rényi divergence instead bounds the ratios on average, and the error then enters only squared. Table 2 puts both costs in bits of security, counted over all coefficients of a key.

| $`\sigma`$ | bits lost, as a factor | bits lost, best Rényi order |
|-|-|-|
| 3 | 820 | 146 |
| 3.5 | 392 | 79 |
| 4 | 162 | 34 |
| 5 | 19 | 4.0 |
| 5.5 | 5.2 | 1.2 |
| 6 | 1.3 | 0.28 |
| 7 | 0.06 | 0.02 |

**Table 2.** The cost of treating one Gaussian key of 2,816 coefficients as a stock key plus noise, at an advantage of $`2^{-192}`$, rounded up <sup>[computed](../../code/calc/methods/deconvolution.py)</sup>. Losing 192 bits or more leaves nothing. Closed bounds in Lean give both columns from $`\sigma = 5`$ on, 162 and 36 bits at 4, and 90 bits by the best order at 3.5 <sup>[Lean](../../lean/Common/Ladder/Statement/Classes.lean "MassSizes, SharpSizes")</sup>. A stock key has $`\sigma = 2.6`$.

The lemma helps only a secret that is nearly uniform modulo 9. For a loss of at most about a bit, a Gaussian needs $`\sigma`$ from about 6 upward, and a key part narrower than the standard's remains on rung 3.

### Use in the designs

For rung 2, every secret must contain a stock secret. How that is arranged varies from one family of designs to another.

- [Gyre](../test-opened/wrapped-response.md) follows the second case above, sizing its short masks in multiples of nine values.
- [Rime](../test-split/rime.md) draws every piece as a standard key and makes more attempts.
- [Pingo](../test-hidden/pingo.md), in the forms that use standard keys (proved up to 9 of 13, or 9 of 17 when [helpers](../../terms.md#helper) work ahead of time, and implemented only with helpers), adds up [standard pieces](../../terms.md#piece), or standard values chosen one coefficient at a time. This leaves any coalition of up to $`f`$ corrupt parties short of one standard value in each position.
- [Moulin](../test-hidden/nonce-from-signs.md) forms the standard key out of pairs of secret values $`a, b \in \lbrace -1, 0, 1\rbrace`$, making use of the fact that $`3a + b`$ is uniform on $`[-4, 4]`$.
- In [Nilas](../test-skipped/nilas.md), the part of a share that an observer does not know gets narrower with every response. A key is retired before the deviation of that unknown part stops being wide enough for Table 2 <sup>[Lean](../../lean/ShortLived/Statement/Rows.lean "RowsFit, AtRows")</sup>.

### The narrower key under ML-DSA-87 (rung 2\*)

Adding noise goes further when the verifier is ML-DSA-87's. The goal here differs from that of the rest of the page. It is *the narrower key*: a key that passes as a category 5 key under ML-DSA-87's verifier and whose security level is estimated to be that of ML-DSA-65.

In ML-DSA-87 a standard coefficient has five possible values, and the MLWE instance of that parameter set is 63 bits harder than ML-DSA-65's in gates <sup>[estimated](../../security/margins.md#five-cost-models)</sup>. Against classical attackers, a proof can exchange these bits for a narrower key. Suppose the hidden part of a key has independent discrete Gaussian coefficients around known centres. The decomposition above, used as a [lift](../../terms.md#lift) with five classes instead of nine, then reads it as a standard key plus noise, at the cost of a factor in the forger's success probability <sup>[proof](../../proofs/sums.md#3-from-a-gaussian-piece-to-ml-dsa-65s-own-instance)</sup>. With a narrower key, the lift loses more bits, as Table 2 shows for nine classes. Such forms are *lifted* in our terminology. [Pingo](../test-hidden/pingo-87.md) and [Glaze and earned responses](../test-hidden/glaze-lasting-ladder.md#the-core-on-ml-dsa-87s-problems) have them, as ideas.

We mark this end point, the MLWE instance of ML-DSA-87, as 2\*: we are not aware of a reduction to it from ML-DSA-65's instance. The tables put the same mark on ML-KEM-1024's instance.

## The low bits of the public key

A threshold signer under one shared key usually publishes all of $`\mathbf{t} = 2^{13}\mathbf{t}_1 + \mathbf{t}_0`$, whereas a standard public key contains only $`\mathbf{t}_1`$. A reduction to standard ML-DSA then leads to a game in which the forger knows $`\mathbf{t}_0`$, unlike the standard's.

According to the standard, the low part of the key does not have to be kept secret. For rung 1 this has to be a theorem: unforgeability with $`\mathbf{t}_0`$ public must follow from the game without it. It does follow, since $`\mathbf{t}_0`$ can be recovered from signatures, and [Azevedo Oliveira et al., 2025](https://eprint.iacr.org/2024/1373) carry out this recovery in experiments.

Any observer of a signature can compute the verifier's value $`\mathbf{A}\mathbf{z} - c2^{13}\mathbf{t}_1`$ and the cell centres $`2\gamma_2\mathbf{w}_1`$, where a cell is $`2\gamma_2`$ wide. Subtracting the centres from that value leaves $`c\mathbf{t}_0 + \mathbf{r}_0`$. In this expression $`\mathbf{r}_0`$ consists of the low bits of $`\mathbf{w} - c\mathbf{s}_2`$, which the second test of the signer keeps below $`\gamma_2 - \beta`$. Each signature thereby traps $`c\mathbf{t}_0`$ in a known box around that difference.

Now and then a coefficient of $`c\mathbf{t}_0`$ falls on the edge of its box. Once such edges hem in $`\mathbf{t}_0`$ on all sides, no other point is consistent with every box, and a linear program finds it. In an experiment on 18 keys, between 540,672 and 638,976 signatures were needed to determine all six polynomials of $`\mathbf{t}_0`$ <sup>[measured](../../code/calc/security/ladder-t0-run.py)</sup>. A reduction exploits this by requesting additional signatures and recovering $`\mathbf{t}_0`$ before it runs the forger.

With random oracles, $`2^{38}`$ additional signatures are sufficient, for a loss in the region of $`2^{-200}`$. Replacing the oracles by fixed functions changes this only by two additional terms. The first of them is twice the rate at which the bounded loop of the signer aborts or signs with a zero challenge. The other is the probability of getting an [irregular matrix](../test-opened/gyre-reduction.md#acceptance-probability-and-oracle-calls), one for which $`\mathbf{A}\mathbf{y}`$ may be unevenly distributed over the cells <sup>[Lean](../../lean/Common/LowBits/Statement.lean "ForStockKeys, ForTypicalKeys, ForFixedHash, Count")</sup>.

On paper, a more careful count brings this to $`10^7`$ signatures with random oracles, but with a drawback: the reduction runs a solver besides the forger, and the solver's time, estimated at up to $`2^{100}`$ bit operations, is added to the forger's <sup>[proof](../../proofs/low-bits.md)</sup>.

With the low bits handled, two kinds of proof stop on rung 1 (Figure 3). A key-preserving reduction receives every released signature from the standard signer and leaves $`H`$ alone. The other kind simulates signing by programming $`H`$ and ends up at key-only forgery. When the group key has the standard distribution, that forger amounts to an attack on ML-DSA itself. For classical forgers under loop bounds that the standard allows and [the first bridge](#from-our-games-to-the-standard-and-the-published-problems) covers, consider key-only forgery by a forger who is shown all of $`\mathbf{t}`$ and makes $`q`$ calls on arbitrary strings. It is at most EUF-CMA of KeyGen and Algorithms 2 and 3 from the standard (hedged signer, random $`H`$ and $`G`$), under the standard's public key. The forger in that game makes $`q + 1 + 2^{38}`$ calls and $`2^{38}`$ requests, next to a solver of linear inequalities whose running time is excluded from the count. The loss is at most $`2.001q/2^{256} + 2^{-179}`$ <sup>[Lean](../../lean/Fips204/FromKeyOnly.lean "fromKeyOnly, keyOnlySize")</sup>. A string that Algorithms 2 and 3 never form costs one call and $`(q + 2)/2^{512}`$ of that loss: the reduction renames inputs of the random $`H`$ onto the empty context <sup>[Lean](../../lean/Fips204/FromKeyOnly.lean "emptyContext")</sup>. For a forger that also requests signatures, the result ends at the internal functions unless that forger respects the form of Algorithms 2 and 3 <sup>[Lean](../../lean/Fips204/Beside.lean "bridgesBeside")</sup>. On rung 1, the end point covers ordinary unforgeability. [The strong form](../../proofs/key-only.md#4-notions-that-count-releases) assumes in addition the MSIS instance of ML-DSA-65 (rung 2).

A key formed as a sum of local pieces is not a standard key, and our proofs for it end on rung 2. Whether such a key can be reduced to the unforgeability of standard ML-DSA with no further assumption is the subject of [a bound](../../proofs/sums.md#4-can-a-summed-key-reduce-to-stock-unforgeability-alone) on straight-line algebraic reductions.

On rung 2, proofs that use no signing oracle have a cheaper alternative: resampling the low bits of the key. When $`\mathbf{t}`$ is uniform, its low bits are uniform given the high ones, allowing the reduction to sample them unaided. The step adds two MLWE terms, one for making $`\mathbf{t}`$ uniform and one for making it real again <sup>[Lean](../../lean/Common/Ladder/Statement/Forgery.lean "LowPart")</sup>.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/security-ladder-top-dark.svg">
  <img src="../../figures/security-ladder-top.svg" width="640" alt="The games of rung 1 and the instances of rung 2, with the designs whose proofs end at each. Yedoma ends beside Gyre, at the stock signer with the low bits of the key given. Serac ends at key-only forgery beside Moulin and Graupel, and so do Frazil and Nunatak on cores, which also needs rung 2 for its masks. Ogive ends on rung 2, and so does Pingo in its form on stock pieces.">
</picture>

**Figure 3.** The end point of the proof for each design's distribution, with every design in the form closest to the standard. Arrows run from a premise to what follows from it, as in Figure 1.

- Ending at the standard signer, with the key's low bits given: Gyre, and beside it [Yedoma](../test-hidden/yedoma.md), which performs the tests of the standard in secret, on seeds.
- Stopping at key-only forgery: Moulin, Graupel, [Serac](../test-hidden/serac.md), and [Frazil](../test-hidden/frazil.md) grouped with Serac. For Serac, Frazil, Frazil for large groups and the majority, packed and helped forms of Moulin, Lean pushes the bound on to forgery against Algorithms 2 and 3 of the standard <sup>[Lean](../../lean/MoulinMajority/ToStandard/Main.lean "unforgeable, in_numbers"), [Lean](../../lean/MoulinHelped/ToStandard/Main.lean "unforgeable, in_numbers"), [Lean](../../lean/MoulinCores/ToStandard.lean "engineToStandard"), [Lean](../../lean/MoulinTables/ToStandard.lean "engineToStandard, engineToStandardTwo"), [Lean](../../lean/LargeTables/ToStandard.lean "joinedToStandard")</sup>. For Graupel, unaided Moulin and Nunatak [on cores](../../terms.md#cores), the Lean bound goes no further than key-only forgery. [Nunatak on cores](../test-opened/nunatak-cores.md) also needs the MLWE of ML-DSA-65 for its masks; [a costlier form](../test-opened/nunatak-plain-cores.md) of it does not touch the hash.
- Ending on rung 2: Ogive, and Pingo in its form with standard pieces. That form of Pingo has a [proof](../../proofs/pingo.md#6-the-theorem) and is implemented only in [Pingo for helpers and larger groups](../test-hidden/pingo-wider-check.md). For Glaze's form there is [a sketch](../../proofs/glaze.md#stock-pieces), covering a dealt key and fixing no parameter set.

The implemented forms of Glaze and the other implemented forms of Pingo, all with Gaussian keys, end on rung 3. [Glaze on ML-DSA-87's verifier](../test-hidden/glaze-87.md) ends there as well.

## Classification of the designs

Table 3 places the designs on the rungs. The core column has compound entries of two kinds:

- "1 or 2" marks one proof that can end on either rung. When signing has been simulated, the proof can either stop at key-only forgery under a stock key or proceed to the lattice problems ([the skeleton](proof-recipe.md#steps-2-and-3-replacing-the-key-and-extracting-a-solution)).
- "1, and 2 for the masks" marks a proof that needs two things: the stock signer, and ML-DSA-65's MLWE for its masks.

Some cells use terms from the design pages. A matrix is *typical* when it is not irregular in the sense above. The *correct-evaluation assumption*, which underlies Graupel's proof, states that Graupel's evaluator computes correctly. The *hedged signer* is the signer of the standard, with fresh randomness mixed in.

| Design | Core | Machinery | Hash | What places the core there | Evidence |
|-|-|-|-|-|-|
| [lists of votes](../chain/vote-lists.md) | 1 | 1 | left alone | each vote is a stock signature | Lean |
| [Yedoma](../test-hidden/yedoma.md) | 1 | 1 | left alone | the standard's own tests, run on seeds, and a typical matrix | proof, with key generation (also [as specified](../../proofs/yedoma-as-specified.md), and for [an import](../../proofs/yedoma-imports.md) from a trusted owner on ideal links), also [with spare parties](../../proofs/exact-on-slots.md), and for [outside servers](../../proofs/exact-outside.md); Lean for a model with one set-up and the circuits as a premise |
| [Gyre](../test-opened/gyre.md), [wide masks](../test-opened/band-opening.md) | 1 | 1 | left alone | masks that open only near a bound | Lean, with more premises under resharing |
| [Gyre](../test-opened/gyre.md), short masks | 1, and 2 for the masks | 1 | left alone | masks on multiples of nine values | Lean, with more premises under resharing |
| [Nunatak](../test-opened/nunatak.md), [helped Gyre](../test-opened/gyre-helped.md), [the stateless signer](../test-opened/stateless.md) | 1, and 2 for the masks | 1 | left alone | the Gyre circuit on other mechanisms | proof, with key generation, also for [the general stateless form](../../proofs/stateless-engine.md); Lean in parts |
| [Nunatak on cores](../test-opened/nunatak-cores.md) | 1 or 2, and 2 for the masks | 1 | programmed; left alone in [a more expensive form](../test-opened/nunatak-plain-cores.md) | a stock key, drawn in MPC; masks that hold a stock secret | proof, with key generation, also [as specified](../../proofs/nunatak-cores-as-specified.md) and, on ideal links, for [imported keys](../../proofs/nunatak-cores-imports.md); Lean over the ideal functionality |
| [Majority Moulin](../test-hidden/moulin-majority.md), [helped Moulin](../test-hidden/moulin-helped.md) | 1 or 2 | 1 | programmed | a stock key, drawn in MPC | Lean, for models; with the [layer against cloned or reset signers](../test-hidden/moulin-majority.md#limits), proof, and Lean in part |
| [Serac](../test-hidden/serac.md) | 1 or 2 | 1 | programmed | a stock key, drawn on seeds, and no MLWE term for an attempt | proof, with key generation, also [as specified](../../proofs/serac-as-specified.md); Lean for one dealt key on a model of the mechanism |
| [Frazil](../test-hidden/frazil.md) | 1 or 2 | 1 | programmed | the same, with the commitment open | proof, with key generation, [as specified](../../proofs/frazil-as-specified.md) on streams from Keccak and, with a premise on the cipher, [from AES](../../proofs/frazil-streams.md); Lean for one dealt key, in three rounds and in two, on a model of the mechanism |
| [Unaided Moulin](../test-hidden/moulin-unaided.md) | 1 or 2 | 4a; [3 or 2](../test-hidden/preprocessing-ladder.md) at more bytes, or 3 in [blocks of 238 attempts](../test-hidden/block-sessions.md) | programmed | a stock key, drawn in MPC | proof; Lean for a static model with one key, on 4a; for 3, proof with fresh keys, also in blocks; for 2, estimates with no bound |
| [Graupel](../test-hidden/graupel.md) | 1 or 2 | 4b | programmed | the same | proof under the correct-evaluation assumption; Lean in coarser forms, with a dealer or with key generation |
| [Rime](../test-split/rime.md) | 2; 3 with narrow pieces | 1 | programmed | pieces drawn as stock keys | proof; Lean |
| [Glaze](../test-hidden/glaze.md) | 3; 2 on stock pieces, in a sketch | 4a; 3 on modules, also on a lasting key with [a set-up with no ring-LWE](../test-hidden/glaze-lasting-ladder.md) | programmed | a Gaussian key on a grid | proof, with a dealer or key generation (at $`N = T`$ [on paper](../../proofs/glaze-keygen-all.md#4-the-theorem)), also against quantum queries, on all twelve sizes for [a dealt key](../../proofs/glaze-quantum.md#2-the-theorem) and on nine for a key from [five rounds](../../proofs/glaze-keygen-quantum.md#2-the-lemma-and-the-theorem) or at $`N = T`$; Lean for one game, closed, whose dealer differs from the specification's, also with key generation and, for a dealt key, against quantum queries; on rung 3, proofs, built on the lasting key, with Lean for single lemmas; on rung 2, [a sketch](../../proofs/glaze.md#stock-pieces) for the distribution on stock pieces, with a dealt key, and [an idea](../test-hidden/glaze.md#preprocessing-by-oblivious-transfer) for the mechanism on oblivious transfer |
| [Pingo](../test-hidden/pingo.md) | 3; 2 on stock keys | 1 | programmed | a Gaussian key on a [ramp](../test-split/rime-wider.md#a-ramp-key-under-an-honest-majority); a hidden stock value in each place, or stock pieces | proof, with key generation; Lean for a narrower game with a dealt key |
| [Ogive](../test-hidden/ogive.md) | 2; 3 on Gaussian pieces | 1 | programmed | pieces drawn as stock keys | proof on the lemmas of its parent designs (also [against quantum queries](../../proofs/ogive-quantum.md)), with [integer programs](../../proofs/glaze-committees-integers.md#3-what-it-serves); Lean on an ideal key, ideal pools of shared material and ideal keys of parties, pairs and sets; built |
| [Nilas](../test-skipped/nilas.md) | 2 | 1 | programmed | a budget that leaves shares wide | proof; Lean for the forgery bound |
| [Flat Moraine](../aggregate/aggregate.md) | 1 | 1; 3 or 4a with a [digest](../aggregate/extractable-digest.md) | left alone | a forgery passes through | Lean, for the hedged signer on the built forms; on the module digest (3) with the proof system as a premise |
| [Two-layer Moraine](../aggregate/moraine-two-layer.md) | 1 | 4b | left alone, beside a proof's own hash as oracle and in a circuit | the same | Lean, for the hedged signer, with the inner game, or a form of the tree game that differs from the proof's, assumed, and given tests on the circuits' lists |

**Table 3.** The rungs of each design. Against quantum attackers all aggregates but the flat ones with a digest take one more heuristic (4b), and the lattice aggregate has no bound there. At 1,024 keys and depths of $`2^{40}`$ and $`2^{64}`$, flat Moraine keeps category 1 without this heuristic, given a PRF, if classical calls come in at most $`2^{54}`$ steps. So do two layers on registered keys, at a set price for a call of the inner hash <sup>[proof](../../proofs/aggregate-quantum.md#8-with-no-free-record); levels [estimated](../../security/ladder-stock.md)</sup>.

A rung reflects only how familiar the end point is. A design on rung 3 that has a wide [margin](../across/margins.md) may be more secure than a design on rung 2 that loses 60 bits to a hybrid over attempts. Every instance is listed in [security/ladder.md](../../security/ladder.md), with its number of uses and its loss.

Credits. Section 3 of [Asharov et al., 2012](https://www.iacr.org/archive/eurocrypt2012/72370479/72370479.pdf) has a related form of adding noise to a secret: two LWE key pairs under the same $`\mathbf{A}`$ add up to a key pair for the sum of the secrets. In Theorem 2 of [Hoffmann, Méaux, Rossi and Standaert, 2025](https://eprint.iacr.org/2025/2225), the error distribution of LWE is changed by deconvolution with a kernel that is a probability distribution. Over residue classes, a kernel of this kind may fail to exist. [Note 000012](../../../000012-pq-zcash/notes/delivery/lwe-diversified-addresses.md#the-signed-kernel) runs into this obstruction modulo 5 and gets past it in decision games by using a signed kernel. Other credits sit in the proofs: [the lemmas](../../proofs/ladder-lemmas.md) for splitting a wide Gaussian, and [low bits](../../proofs/low-bits.md) for the linear program.

## Proofs

- [The problems, and the lemmas between them](../../proofs/ladder-lemmas.md), with the [definitions in Lean](../../lean/Common/Hardness.lean): the problems used in the classification, the bridges from them to the standard, and how a wide Gaussian decomposes into a stock secret plus noise.
- [Low bits](../../proofs/low-bits.md): how $`\mathbf{t}_0`$ leaks through signatures, and the linear program that recovers it.
- [Key-only forgery](../../proofs/key-only.md): the game where the forger is given the public key but no signature.
- [Sums of pieces](../../proofs/sums.md): keys formed by adding up the signers' pieces, and whether a summed key can reduce to nothing more than stock unforgeability.
