# Costs of proofs that do not program the hash

A security proof for a threshold protocol must present passing attempts to the corrupt parties without knowing the key. In what follows, an *attempt* means one nonce meeting one challenge. A proof has [two ways to simulate a signer](../ground/proof-recipe.md). It may program the hash, picking its values at the points where it needs them, or it may take each signature from a *standard signing oracle* (a FIPS 204 signer run as specified). The second route ends at the unforgeability of ML-DSA proper and goes through with SHAKE256 as it actually is.

The second route is the topic here. Everywhere below, a *reduction that does not program the hash* means a key-preserving black-box reduction: it runs the adversary on the very key the challenger issued, answers each hash query of the verifier with the actual value, and may rewind. The only signatures such a reduction can show are ones it received from a standard signer, a restriction that reaches into much of a design. The first section derives the rule at the root of this:

> no efficiently recognisable kind of valid signature may appear in the protocol much more often than a standard signer outputs it.

From this rule the later sections draw four consequences:

- Standard responses are uniform on the box cut out by the verifier's bound. With a standard key, no Gaussian nonce matches that distribution, and neither does a nonce that just adds up one piece from each party ([Filling the box](#filling-the-box)).
- Closeness in statistical distance to a standard signer is no help if a design ever shows a signature that no standard signer outputs. One consequence involves the hint, the part of the signature where a standard signer allows at most 55 marked coefficients. At a useful pass rate, some test run before the response is shown must look at several coefficients jointly, as a count of the marks does ([Statistical closeness](#statistical-closeness-to-the-standard-signer)).
- One-round signing has no proof of this kind when each signer itself queries the hash, as a random oracle, and the proof programs no other oracle ([One-round signing](#one-round-signing)).
- Gyre opens a wrapped response and a wrapped low part modulo $`q`$, tests both in public and opens a mask afterwards. Carrying out the tests and the opening in one round with an error-free linear lock needs at least 580 MB per signature, at one attempt per round ([Linear locks](#two-round-signing-with-a-linear-lock)).

The results on tests and on locks bound kinds of construction; the others bound proofs. None amounts to an attack on a scheme. [Ways around the bounds](#ways-around-the-bounds) collects the alternatives, each filed under the hypothesis it gives up, and [Scope](#scope) records the questions left open.

## Domination by the signing oracle

A particular case comes first. A signature is the triple $`(\tilde{c}, \mathbf{z}, \mathbf{h})`$ of a challenge hash, a response and a hint. If $`\mathbf{t}`$ is public in its entirety, one can also compute from the signature its *low part* $`\mathbf{r}_0 = \mathbf{A}\mathbf{z} - c\mathbf{t} - 2\gamma_2\mathbf{w}_1`$. It is the offset of $`\mathbf{A}\mathbf{z} - c\mathbf{t}`$ from the centres of the cells that $`\mathbf{w}_1`$ picks out.

Any coefficient of $`\mathbf{r}_0`$ that reaches $`\gamma_2 - \beta`$ makes the standard signer reject the attempt. The verifier runs no test of this kind, and a coefficient that crosses into the adjacent cell is corrected by a hint. This allows a signature with such a coefficient to be valid even though a standard signer never outputs it. The triples a standard signer can output form the *standard support*, and this signature is not in it.

Imagine a protocol that sometimes shows such a signature. A reduction then also has to show it, under the true key and the true hash, yet its oracle never outputs one.<sup>[Lean](../../lean/LowerBounds/Reductions/Main.lean "stockSet, outsideStockSet")</sup> The reduction has then produced a new valid signature by itself. This is a break of *strong unforgeability*, the property that no one can produce a new signature, even on a message that has already been signed.

A reduction might dodge this by never arriving at that case; the adversary we now construct forces it. A *kind* is any set of valid signatures that can be recognised efficiently. The adversary runs the protocol as prescribed and looks out for a valid signature of a kind $`\mathcal{K}`$. When the first one appears, it searches exhaustively for the key and forges. A black-box reduction must also cope with this adversary.

A *meta-reduction* runs the reduction and acts as this adversary, which takes little effort until that point. It stops there and outputs the signature it was shown. It wins unless the meta-reduction's oracle was the source of that very signature. In short, every signature shown by a reduction that does not program the hash is an output of its signing oracle.

The same step is Lemma 4.6 of [Kiltz, Masny and Pan, 2016](../../references.md#kmp16), where the authors use it to show that such a reduction cannot lift key-only security to chosen messages. Meta-reductions from the same family have been given for Schnorr signatures ([Fischlin and Fleischhacker, 2013](../../references.md#ff13)) and, under algebraic reductions, for two-round Schnorr multisignatures ([Drijvers et al., 2019](../../references.md#drijvers19)).

To make this quantitative, fix a reduction that proves $`\Pr[\text{forgery}] \le F \cdot \Pr[\text{it wins}] + \varepsilon_0`$ for every adversary, with $`F`$ its loss and $`\varepsilon_0`$ gathering its other error terms. It makes $`Q_s`$ calls to its oracle, and the probability that an oracle output is of kind $`\mathcal{K}`$ never exceeds $`\varepsilon_{\mathcal{K}}`$. The adversary described earlier forges precisely when it is shown such a signature. With $`\mathsf{Adv}^{\mathsf{suf}}`$ denoting the meta-reduction's probability of a strong forgery, the real protocol satisfies

```math
\Pr[\text{it shows a signature of kind } \mathcal{K}] \le F \cdot \big(\mathsf{Adv}^{\mathsf{suf}} + Q_s\,\varepsilon_{\mathcal{K}}\big) + \varepsilon_0
```

The inequality holds for every protocol with a short key and every fixed hash function, however the reduction rewinds.<sup>[Lean](../../lean/LowerBounds/Reductions/Main.lean "shownSignatures, rareKind, allSignable")</sup> In words: up to two *small terms*, $`F \cdot \mathsf{Adv}^{\mathsf{suf}}`$ and $`\varepsilon_0`$, a kind that the standard signer outputs with probability $`\varepsilon_{\mathcal{K}}`$ each time it is called can appear in the protocol at most $`F Q_s`$ times as often. In this sense the standard distribution *dominates* the protocol's on such kinds, with factor $`F Q_s`$.

Nothing stops the kind from depending on everything the corrupt parties know when they draw a fresh message. This adds one further factor to the bound, for the views that the reduction reaches.<sup>[Lean](../../lean/LowerBounds/Reductions/Main.lean "chosenKind") for fixed earlier coins, [proof](../../proofs/lower-bounds/reductions.md#shown-signatures)</sup> Every section below fixes one kind and bounds how often a design shows it.

## Filling the box

In ML-DSA-65 a standard response $`\mathbf{z}`$ is made of five polynomials of 256 coefficients each, 1,280 coefficients in total. The distribution of each coefficient is uniform over the range that the verifier's bound allows. This range, taken over all coefficients, is the *box*. Because of this uniformity, half the coefficients of a standard response lie in the outer half of their range.

The designs that test [one scalar](../test-hidden/one-scalar-test.md) produce a Gaussian response, whose mass is concentrated at the centre (Figure 1). A Gaussian of standard deviation 124,000 stays within the verifier's bound in 97 out of 100 cases.<sup>[computed](../../code/calc/bounds/leak.out)</sup> At this width, approximately 44 coefficients lie in the outer half.<sup>[computed](../../code/calc/bounds/reductions.out)</sup>

A response with at most 128 coefficients in the outer half is *narrow*. At this width a Gaussian response is narrow except with probability $`2^{-86}`$.<sup>[computed](../../code/calc/bounds/reductions.out)</sup> The standard signer produces a narrow response in any given attempt with probability below $`2^{-550}`$.<sup>[Lean](../../lean/LowerBounds/Reductions/Main.lean "wideResponses, narrowResponses")</sup> This makes narrowness a kind to which domination applies.

A wider Gaussian does not help either: it stays concentrated in the middle or leaves the box. The key is a standard one. The nonce follows an untruncated Gaussian with one width, or the uniform distribution on a ball, and is centred on a point known at the time the message is drawn. No restriction is placed on the width or on the accept rule. The reduction's *budget*, the product of $`F`$, $`Q_s`$, the coins that the copies of the adversary read and the $`L`$ attempts of one signing call, can reach $`2^{64}`$. With $`L = 814`$, about $`2^{54}`$ is left for the three other factors. Under these conditions an attempt passes with probability at most $`2^{-83}`$ plus the small terms, and those small terms usually dominate the total.<sup>[Lean](../../lean/LowerBounds/Nonce/Round/Main.lean "ballShown, roundNonce") for the parts, [proof](../../proofs/lower-bounds/plain-nonce.md#4-gaussian-and-ball-nonces)</sup>

With a standard key, then, the nonce forms of [Rime](../test-split/rime.md), [Moulin](../test-hidden/moulin-unaided.md), [Graupel](../test-hidden/graupel.md) and [*Mithril*](../../references.md#mithril) lie beyond any reduction that keeps the hash unprogrammed. The proofs of those designs do in fact program the hash. The nonces of Moulin and Graupel are built by adding bounded terms and a [dither](../test-hidden/open-commitment.md). They approximate a Gaussian without being exactly one. For these two the argument goes through the count of narrow responses, with the figure $`2^{-86}`$ evaluated for a normal distribution of standard deviation 124,000. These bounds have nothing to say about keys drawn as sums of pieces, the kind Rime and *Mithril* use.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/bounds-support-dark.svg">
  <img src="../../figures/bounds-support.svg" width="640" alt="Four designs against the box that a standard signer fills evenly. Secret tests fill the same box and a public filter fills a slightly smaller one. A flat circuit, a modification of Gyre, spills over the edge at times, and a Gaussian response crowds the inner half of its range.">
</picture>

**Figure 1.** What the upper two designs show can be supplied by a signing oracle, and what the lower two show cannot. Shown are one coefficient of $`\mathbf{z}`$ and one of $`\mathbf{r}_0`$; the margins are not to scale. The public filter is the one in [Gyre](../test-opened/gyre-reduction.md), which opens the response and the low part under short masks, while the flat circuit is a variant of Gyre, with the two treated under [Statistical closeness to the standard signer](#statistical-closeness-to-the-standard-signer). The corrupt parties see the circled triples, which are never output.

### Local pieces

The box must also appear full to the corrupt parties, after they subtract what they know. Consider a nonce that is a sum of local *pieces*, each drawn and known by a single party, which is how FROST forms it. In that case every honest piece must fill the box unaided.

Two such pieces added together leave the box. For a single coefficient, the sum of two values uniform on a range stays inside that range with probability 3/4, which makes the probability of staying inside in all 1,280 coefficients $`(3/4)^{1280} = 2^{-531}`$. The general bound on the pass rate has three conditions:

- The key is a standard key, and half of the signers may be corrupt.
- The pieces are independent, with explicit product distributions.
- The nonce is exactly their sum, with no carry or other term that depends on the pieces, and no offset after the message.

When these conditions hold, the pass rate stays below $`2^{-62}`$ plus the small terms, again with a budget of up to $`2^{64}`$.<sup>[Lean](../../lean/LowerBounds/Nonce/Pieces/Main.lean "testShown, rows") for the parts, [proof](../../proofs/lower-bounds/plain-nonce.md#5-two-independent-pieces-cannot-both-fill-the-box)</sup> With a standard key and half of the signers corrupt, a proof of this kind therefore needs more than a sum of independent local pieces, and the chief way out is a [jointly secret](joint-nonces.md) nonce. An offset drawn after the message may help; see [Open commitments](#open-commitments). Additive pieces with fewer corrupt signers are open.

Generating only the top bits of each coefficient jointly, and filling in the rest with short local pieces, brings only a small saving. This bound holds in a different model from the one above, in which the test on $`\mathbf{z}`$ can be simulated exactly without reading the key or $`\mathbf{t}`$. In that model, with all but one of 17 signers corrupt, the number of joint bits per passing attempt drops by less than 5%.<sup>[Lean](../../lean/LowerBounds/Nonce/Grid/Main.lean "rateBound") for the rate, [computed](../../proofs/lower-bounds/plain-nonce.md#6-a-joint-grid-with-local-fine-pieces)</sup>

### Signer bytes

Domination also bounds [signer bytes](signer-bytes.md), provided the reduction programs no other oracle after the message. Assume fresh messages, with every signer but one corrupt. After the message, a session's output has to range over roughly $`2^{25280}`$ signatures. This forces the honest side to deliver at least 3,159 bytes after the message, compared with 3,309 for a complete signature. If no helper delivers anything, all of these bytes come from the honest signer.<sup>[Lean](../../lean/LowerBounds/Reductions/Main.lean "fewOutputs, shortMessages"), [proof](../../proofs/lower-bounds/signer-bytes.md)</sup> A proof that programs a further oracle can move these bytes to before the message.<sup>[sketch](../../proofs/lower-bounds/signer-bytes.md#ways-out)</sup>

### The low part

Each attempt rounds one commitment $`\mathbf{A}\mathbf{y}`$ to its high bits $`\mathbf{w}_1`$. The low part $`\mathbf{r}_0`$ has a separate box, with edge $`\gamma_2 - \beta`$. This box matters when the corrupt parties see $`\mathbf{t}_0`$, the part of $`\mathbf{t}`$ that the public key omits, because they then know $`\mathbf{t}`$ in full and can compute $`\mathbf{r}_0`$.

If $`\mathbf{A}\mathbf{y}`$ is spread evenly modulo $`q`$ at the scale of a rounding cell, as is the case for a uniform nonce and almost every matrix, a commitment falls in the low part's box in at most 32 cases out of 100. It follows that a design which shows $`\mathbf{t}_0`$ to the corrupt parties, and whose proof does not program the hash, rounds at least three commitments per signature, while the standard signer rounds five.<sup>[Lean](../../lean/LowerBounds/Reductions/Main.lean "threeNonces, stockSpread, outsideStockSet") and [Lean](../../lean/Common/Regularity/Main.lean "meanFine") for the parts, [proof](../../proofs/lower-bounds/plain-nonce.md#3-at-least-three-nonces-for-a-signature)</sup>

Roundings are counted as follows. A nonce that takes new masks, or that a filter drops before the message, counts each time. [Nunatak](../test-opened/nunatak.md), for example, reuses unopened nonces under new masks, so that its [6.6 roundings come from 1.7 nonces](../../proofs/nunatak-rate.md#2-the-figures). A hidden nonce that is tried again on another message, by contrast, lies outside the bound.

### Open commitments

Many designs [open the whole commitment](../test-hidden/open-commitment.md) under a second mask, making the rounding public. Under such an opening, $`\mathbf{r}_0`$ is a public offset minus the masked $`c\mathbf{s}_2`$, and how wide to make the mask is a trade-off. A wide mask pushes $`\mathbf{r}_0`$ past the edge of its box, and a narrow one leaves the key poorly hidden. Caught between the two, a signer must discard most attempts.

A public shift drawn after the message can spread a narrow $`\mathbf{z}`$ as the mask does, and runs into the same trade-off. The table sets out the cost for two designs and one model. The general question, for proofs that do not program the hash, has not been resolved.

| Mask on the opened $`\mathbf{w}`$ | Attempts per signature | Evidence |
|-|-|-|
| uniform, tested on each coefficient | $`2^{62}`$ | [estimated](../../code/calc/bounds/reductions.out) |
| Gaussian, under one secret test | $`2^{13}`$ | [estimated](../../code/calc/bounds/reductions.out) |
| Gaussian, under any accept rule | at least 2,100 | [estimated](../../proofs/lower-bounds/plain-nonce.md#7-offsets-fixed-after-the-message) |
| the same, with a choice among $`2^{16}`$ shifted commitments | at least 34 | [estimated](../../proofs/lower-bounds/plain-nonce.md#7-offsets-fixed-after-the-message) |

In the last three rows an error of $`2^{-64}`$ is allowed. All four rows are estimates, made under a heuristic that treats the low part of each opened $`\mathbf{w}`$ as uniform and independent of its mask. The last two bring in a second heuristic, a Gaussian model of the key and a statistical simulation of the masked term, and neither follows from a reduction that does not program the hash. They also count only the test on $`\mathbf{r}_0`$.

## Statistical closeness to the standard signer

The two demands of domination differ greatly in weight. Being more likely than the standard signer by a small factor adds only a few oracle calls to a reduction. Showing one triple outside the standard support deprives it of the proof. Gyre illustrates the first case, and the flat circuit the second.

[Gyre](../test-opened/gyre-reduction.md) opens the response and the low part under short masks, which displace the true values slightly, and its test on the masked values is public. The filter is so cautious that it accepts only what a standard signer would sign under every mask. Gyre's signatures are distinguishable from a standard signer's, at statistical distance 0.58.<sup>[computed](../../code/calc/gyre/circuit.py)</sup> Even so, Gyre has a reduction that does not program the hash.

The flat circuit is a modification of Gyre. For an observer who sees only signatures, and with keys averaged out, its signatures are within $`2^{-88}`$ of the standard distribution.<sup>[computed](../../code/calc/gyre/flat.py)</sup> But on occasion it must show a triple outside the standard support, and the two small terms of such a reduction are then at least that probability.

Such a trade-off is forced in some form. Close to the edge of the box, a public test cannot tell which side of the edge a masked value is on. Its only options are to thin out the edge or to let some values cross. The bound on this trade-off holds under three conditions:

- Each mask is uniform on nine or more neighbouring integers, and the test does not see it.
- The opened values take no value with probability above $`8/q`$, as those of a [wrapped response](../test-opened/wrapped-response.md) do.
- The pass rate is not below 0.13.

When these hold, some attempts show a triple that no oracle supplies, or else the distance to the standard distribution is at least $`2^{-11.5}`$.<sup>[Lean](../../lean/LowerBounds/Reductions/Statement/Edge.lean "EdgeMass") for the mass near the edge under ideal masks, [proof](../../proofs/lower-bounds/reductions.md#near-the-stock-distribution) for the step to the distance</sup>

Within this range that bound implies that a design whose reduction leaves the hash unprogrammed comes close to the standard distribution only by using secret tests, provided that strong unforgeability still holds against a verifier with a wider bound on $`\mathbf{z}`$, since a triple beyond the edge fails the standard one. The same goes for real masks when the view depends on them only through $`\mathbf{A}\mathbf{m} - \mathbf{m}'`$ for an independent second mask $`\mathbf{m}'`$, as Gyre's view does. MLWE on four columns then hides them. For masks on $`W`$ integers, where $`W`$ is at most 200,390, the game in which $`\mathbf{z}`$ has a wider bound reduces in the random oracle model to MLWE-65, SelfTargetMSIS-65 and MSIS at a bound $`W`$ above that of ML-DSA-65. The first two are the very instances of the standard. MLWE on four columns and the wider MSIS belong to *rung 3*, the rung for lattice problems at other distributions or sizes.<sup>proof: [real masks](../../proofs/lower-bounds/plain-edges.md#2-masks-that-only-mlwe-hides), [the wider bound](../../proofs/lower-bounds/plain-edges.md#1-three-tools)</sup> The [three-party design on cells](../test-opened/exact-on-cells.md) falls outside this range, since wherever a test is still undecided it opens a mask in full.

A second edge of the same kind comes from hints. The hint marks the coefficients at which the verifier's high bits need a correction. A standard signer restarts if more than $`\omega = 55`$ are marked. When only norms are tested, about 0.38% of passing attempts go beyond this cap, which is one attempt in 1,350 overall.<sup>[computed](../../code/calc/bounds/reductions.out)</sup>

Such a triple does not verify, yet seeing $`\mathbf{z}`$ is enough to construct it. Against a *lenient verifier*, the stock verifier with no limit on hints, the triple is a strong forgery, and the two small terms, read for that verifier, are at least its probability.<sup>[Lean](../../lean/LowerBounds/Reductions/Main.lean "hintGate")</sup> In the random oracle model, the lenient game is secure under the same lattice problems as the standard one: the proof from these problems makes no use of the limit.<sup>[Lean](../../lean/LowerBounds/Reductions/Statement/Lenient.lean "LenientFromLattices")</sup>

Some tests read one coefficient at a time. With a uniform matrix, a standard key, the standard's nonce, a random oracle and a fresh message, such a test must cut the pass rate by at least $`2^{18}`$ to bring the fraction of attempts with too many hints below $`2^{-24.8}`$.<sup>[proof](../../proofs/lower-bounds/plain-edges.md#3-tests-on-single-places), [computed](../../code/calc/bounds/plain-edges.out) by sampling</sup> A test that enforces the limit on hints at a useful rate must read several coefficients together before $`\mathbf{z}`$ is shown, as a count does. An exact count is one option: [the exact signer](../test-hidden/exact-tests.md) counts the marks that its secret tests open. The other is a count that is conservative on masked values, which Gyre uses.

## One-round signing

A signer that never hashes the final point $`(\mu, \mathbf{w}_1)`$ itself is exposed to the omitted-query forgery, in which the other parties replace the hash of that point with the hash of another message. Hence, in [one round](rounds.md), some signer has to hash the point before receiving anything from the others; when all the others may be corrupt, every signer has to. This lets the corrupt parties run one signer's code offline before the session and compile a list of the hash points at which the session may end.

The kind considered here is the set of signatures whose final point lies on that list. The oracle draws its fresh nonce after the list has been fixed. For all but a fraction $`2^{-395}`$ of matrices, any single attempt of the oracle hits a given $`\mathbf{w}_1`$ with probability no more than $`2^{-6142}`$.<sup>[Lean](../../lean/LowerBounds/Reductions/Main.lean "freshPoint, mostlyRegular")</sup> Because real sessions end on the list while the oracle's outputs miss it, the meta-reduction forges.<sup>[Lean](../../lean/LowerBounds/Reductions/Main.lean "oneRound"), given the list</sup>

The result concerns the class of protocols with four features, in which:

- signers call $`H`$ as a random oracle;
- the coordinator and one of two or more signers may be corrupt;
- messages are fresh;
- the proof programs no other oracle.

Unless strong unforgeability fails, no protocol in this class has a one-round proof that leaves the hash unprogrammed.<sup>[proof](../../proofs/lower-bounds/reductions.md#one-round)</sup> Any proof of this sort requires at least two rounds.

The bound does not rule out a proof that programs $`H`$ and reduces to the standards themselves. [Frazil with late approval](../test-hidden/one-round-on-seeds.md) has one under an honest majority, averaging [between 1.15 and 1.2 rounds](../../code/calc/variants/one_round_costs.py) after the approval, provided the message is announced in advance.

FROST's binding factor hints at how the bound might be circumvented. The factor, a hash of the request, determines how the commitments are combined. Consider a reduction that leaves $`H`$ unprogrammed and instead programs this second hash, steering the session onto its oracle's output. Domination continues to hold, with the list now ranging over all values of the factor. The proof survives only if this list is long enough to contain a fresh $`\mathbf{w}_1`$. For that, the factor needs roughly 6,142 bits, minus the logarithm of the reduction's loss and calls, the signer's passes and the points listed for each value, whereas a FROST binding factor has about 256.<sup>[Lean](../../lean/LowerBounds/Reductions/Main.lean "oneRound"), [proof](../../proofs/lower-bounds/reductions.md#a-binding-factor-that-the-proof-sets)</sup>

A signer, possibly a corrupt one, also has to compute $`\mathbf{w}_1`$ without help. Rounding a masked $`\mathbf{w}`$ in public requires the numbers of attempts given in the table under [Open commitments](#open-commitments). With a nonce affine in the binding factor, the rounding cannot be kept secret, since $`2^{17}`$ to $`2^{20}`$ runs of the signer's code together with one signature suffice to expose the key.<sup>[computed](../../code/calc/security/attacks-bounds-affine-factor.py)</sup> Because an obfuscated program could hide the rounding, the approach is not ruled out in principle.<sup>[sketch](../../proofs/lower-bounds/reductions.md#a-binding-factor-that-the-proof-sets)</sup>

## Two-round signing with a linear lock

In Gyre, an accepted attempt has three rounds:

1. open $`\mathbf{w}_1`$;
2. open the [wrapped response](../test-opened/wrapped-response.md) and test it publicly;
3. open the mask.

A rejected response must stay hidden. The last two rounds can therefore merge only if each party sends, before it sees the opened values, a message that [releases the mask](../across/conditional-release.md) exactly when the test passes. We name such a message a *lock*. The bound below holds for *linear* locks, which show linear forms in fresh secrets.

Here is the simplest case. The mask is encrypted under a key formed by a few values modulo $`q`$. Focus on one value $`\kappa`$ of that key and on one opened value $`x`$ modulo $`q`$, for example a coefficient of the wrapped response. The test fails at some value $`x_0`$, and there the lock must stay closed. The parties generate in advance shares of $`\kappa`$ and of its products with the nonce and with the signing key. Using these, they can send shares of $`(x - x_0)\kappa`$ along with their shares of $`x`$.

Once $`x`$ is opened, everybody can divide by $`x - x_0`$ and obtain $`\kappa`$, unless $`x = x_0`$, in which case the shown value is zero. In this way one shown value closes the lock at one point. By showing $`(x - x_0)\kappa + \kappa'`$ and $`(x - x_1)\kappa'`$ for a fresh secret $`\kappa'`$, a chain closes the lock at two points, $`x_0`$ and a second failing value $`x_1`$. But a range test fails at thousands of residues in each coefficient, and to resist exhaustive search a key needs nine values modulo $`q`$ (23 bits each, 207 bits in total).

Richer arrangements fare hardly better. Allow the lock to show linear forms in fresh uniform secrets, which are independent of everything the corrupt parties see. Each form has coefficients of degree one in the opened values. The points at which the lock must change its behaviour can be counted by moving the opened values along a line. Along that line the forms become the rows of a matrix with entries of degree one in the position on the line.

For most positions, the lock hides some typical part of the key. If it is to hide more at a failing point, or less at a passing one, the matrix must drop rank there, and the determinant of a fixed square submatrix then vanishes at that point. As a polynomial in the position, that determinant has degree at most the number of rows. Each such point therefore consumes one row per value of the key.

A linear lock must be long, because the range test on the wrapped response fails at 38% of all points.<sup>[computed](../../code/calc/bounds/reductions.out)</sup> For a key of nine values, a lock that errs on at most one point in 10,000 shows at least $`3.42q`$ values modulo $`q`$ per attempt, which comes to 82 MB.<sup>[Lean](../../lean/LowerBounds/Reductions/Main.lean "rangeLock, lockOnLine")</sup> For error-free locks the bound is $`4.31q`$, which chains reach.<sup>[Lean](../../lean/LowerBounds/Reductions/Main.lean "perfectRangeLock"), [witness](../../lean/LowerBounds/Reductions/Witness/Lock.lean "chain_meets")</sup>

Gyre runs two tests, one on the response and one on the low part. Counting both tests, with no errors and one attempt per round, a signature needs at least 580 MB altogether.<sup>[Lean](../../lean/LowerBounds/Reductions/Main.lean "lockPerSignature")</sup> In a 17-of-25 group with eight corrupt parties, that cost is split among the nine honest signers if an attempt signs with probability $`2^{-15}`$ or more and MLWE hides the opened values up to an advantage of $`2^{-64}`$. Under these conditions the busiest signer sends at least 64 MB, or 34 MB if all 25 parties take part.<sup>[proof](../../proofs/lower-bounds/plain-edges.md#5-locks-on-real-values)</sup> A complete Gyre signature, for comparison, costs each of the 25 parties 3.4 MB.<sup>[measured](../../benchmarks/designs/gyre.md)</sup>

These figures are computed for uniform opened values and one attempt per round, and the second condition remains a limitation. For Gyre's real values, the 82 MB bound holds if the lock's error plus one MLWE-65 term is at most $`10^{-4}`$, and the 580 MB bound if that term is at most $`2^{-64}`$. Between them, the honest signers send these bytes, and for the 580 MB this holds provided an attempt signs with probability $`2^{-15}`$ or more. The count of $`4.31q`$ holds only for a lock that never errs.<sup>[proof](../../proofs/lower-bounds/reductions.md#a-linear-lock-is-long), Theorem 9 and Corollary 10; [proof](../../proofs/lower-bounds/plain-edges.md#5-locks-on-real-values) for real values</sup>

The bound says nothing about locks on secrets tied to the nonce, about garbled tables, or about homomorphic tests. [A two-round form of Yedoma](../test-hidden/exact-two-rounds.md) uses the second of these, with small garbled tables prepared in advance.

## Ways around the bounds

Either a design satisfies the domination rule, or it lies outside the class that the bounds apply to. The first two rows list designs that satisfy the rule. In the remaining rows, each design drops one hypothesis, set in bold.

| Approach | Effect | Designs | Cost |
|-|-|-|-|
| Public filter | accepts only signatures in the standard support | [Gyre](../test-opened/gyre-reduction.md), [Nunatak](../test-opened/nunatak.md) | a jointly secret nonce that fills the box;<br>for short masks, three rounds per accepted attempt (two between Nunatak's signers) and an MLWE term per attempt (three in Nunatak);<br>for [wide ones](../test-opened/band-opening.md), four rounds and more bytes |
| Secret test | gives the standard distribution itself | [the exact signer](../test-hidden/exact-tests.md) and [Yedoma](../test-hidden/yedoma.md) ([within 2<sup>−70</sup>](../../proofs/yedoma.md#6-the-theorem), for a typical matrix and the usual pass rate), in runs with no deviation and no abort; [*Quorus 2.0*](../../references.md#quorus-2), as its authors report, under an honest majority | comparisons and a count after the challenge |
| Hash under encryption or in a garbled circuit | **signers do not call** $`H`$, so nobody can list points | [the whole signer under FHE](generic.md), after [Boneh et al., 2018](../../references.md#bgg18);<br>[a whole attempt garbled](../test-hidden/garbled-hash.md#other-one-round-designs) at 2 of 3, on a dealt key, with its oracles outside SHA-3 (a sketch) | minutes to days of computation per signature for the hash alone under FHE, on faster schemes than the proved one ([estimated](generic.md#cost)) |
| Programmed hash | $`H`$ **is programmed**, so any distribution can be shown | Rime, Moulin, Graupel, [Nilas](../test-skipped/nilas.md) | the random oracle model, and ML-DSA-65's lattice problems for summed keys |
| Stronger assumption | **the proof does not end at the standard signer** | FROST, by one-more discrete logarithms | an interactive assumption |

Programming the hash does not in itself mean assuming anything beyond the standards. When the key is standard, a proof that programs the hash can end at [no-message forgery](../../proofs/key-only.md) against ML-DSA, a game in which the forger sees the key, with none of $`\mathbf{t}`$ withheld, but no signature. Such a proof, however, gives up the claim for SHAKE256 as a fixed function.

## Scope

- The reductions are black-box and classical. For kinds determined by a public test, [a contrived hash](../../proofs/key-only.md#5-what-is-assumed-of-the-hash) rules out any proof from the standard signer's strong unforgeability that is valid for every hash function. For one fixed hash it is undecided whether there can be a reduction that changes the key or works in superposition.
- The Lean model draws the key before the adversary's first move. A written proof covers key generation that reads the coalition's messages, if every copy of the adversary ends on the challenger's key.<sup>[proof](../../proofs/lower-bounds/reductions.md#the-model)</sup>
- The standard signer here samples its nonces uniformly. ExpandMask adds one step for SHAKE256 as a generator.
- The reduction's other error terms $`\varepsilon_0`$ may contain further advantages, MLWE for masks being one. These terms are small if their reductions generate and keep the key themselves, given that such reductions can play the adversary to its end without search.<sup>[proof](../../proofs/lower-bounds/reductions.md#shown-signatures)</sup>
- In the standard game $`\mathbf{t}_0`$ is given out, and [a separate lemma](../ground/assumptions.md) removes it from that game. The bounds on the low part $`\mathbf{r}_0`$ assume that $`\mathbf{t}_0`$ is part of the corrupt parties' view. Whether a protocol that withholds $`\mathbf{t}_0`$ from them evades these bounds is open.

## Files

[Proofs](../../proofs/lower-bounds/reductions.md), followed by [a sequel on nonces](../../proofs/lower-bounds/plain-nonce.md) · [the meta-reduction](../../lean/LowerBounds/Reductions/Statement/Shown.lean), [its cases](../../lean/LowerBounds/Reductions/Statement/Stock.lean) and [locks](../../lean/LowerBounds/Reductions/Statement/Lock.lean) as stated in Lean · [the calculations](../../code/calc/bounds/reductions.py) · [every lower bound](walls.md)
