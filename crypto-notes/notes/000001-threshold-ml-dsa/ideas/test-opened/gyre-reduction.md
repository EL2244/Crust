# Gyre: reduction to a standard ML-DSA-65 signer

The proof below converts a forger against the Gyre circuit into a forger against an ordinary ML-DSA-65 signer, and it does so without programming the hash. For the definitions of the circuit and its wrapped response, see [the wrapped response](wrapped-response.md).

Most proofs for threshold ML-DSA program the hash. They simulate each transcript without the key and finish with a forger that has seen no signature. [A second approach](../ground/proof-recipe.md) does not program the hash. It shows that breaking the threshold scheme means breaking a *standard* signer, which runs FIPS 204 without modification. Its reduction has a public key and a signing oracle for the standard signer, and must present the corrupt parties with everything they would see in a real run.

Gyre computes each signing attempt as an arithmetic circuit over shared values, and the parties evaluate that circuit among themselves with Gyre's MPC protocol. An *attempt* pairs a nonce with a challenge. It closes with the parties running the rejection test in public. An attempt that passes is *accepted*, and the signature comes from it. The MPC protocol is assumed ideal up to [the section on FIPS 204](#from-the-game-to-fips-204).

The public test accepts an attempt only if a standard signer would have signed it. That way each accepted attempt can be built around a signature taken from the oracle, and a rejected one need only be indistinguishable from noise.

## Opened values

We use the notation of FIPS 204: $`\mathbf{y}`$ is the nonce, $`\mathbf{w} = \mathbf{A}\mathbf{y}`$, and $`\mathbf{z} = \mathbf{y} + c\mathbf{s}_1`$ is the response. Gyre stores the nonce in the shared value

```math
\xi = 8(\mathbf{y} + \mathbf{m} + y_0) + \mathbf{l} ,
```

obtained by shifting the nonce by a short mask $`\mathbf{m}`$ and by a constant $`y_0 = \lfloor q/16 \rfloor`$ that centres it, multiplying by eight, and adding three random low bits $`\mathbf{l}`$.

With the message known, the parties open three values:

- the high bits $`\mathbf{w}_1`$ of $`\mathbf{w}`$, with the mask $`\mathbf{m}'`$ below added before rounding;
- the wrapped response $`\psi = \xi + 8c\mathbf{s}_1 = 8(\mathbf{z} + \mathbf{m} + y_0) + \mathbf{l}`$, so that $`\psi/8`$ shows $`\mathbf{z} + \mathbf{m}`$ up to the constant;
- a second wrapped value $`\psi'`$, the counterpart for the low bits, with $`\psi'/16`$ revealing $`\mathbf{v} = \mathbf{r} + \mathbf{m}'`$ up to constants.

Here $`\mathbf{r}`$ denotes the low bits of $`\mathbf{w} - c\mathbf{s}_2`$, the quantity under test in FIPS 204, and $`\mathbf{m}'`$ is another short mask.

These three values make up the *view*. A public test is applied to the view, and the mask $`\mathbf{m}`$ is opened only if the view passes. All that is opened before the message is independent of these values, so all a reduction must produce is the view and, for a passing view, the mask $`\mathbf{m}`$. The part of a run from the message onward is the *online game*.

## The acceptance condition

A public test sees $`\mathbf{v}`$ but not $`\mathbf{r}`$. It can still demand that $`\mathbf{v}`$ lie deep enough inside the window for $`\mathbf{r}`$ to pass with every value of the mask. The standard bounds each coefficient by $`\lvert r \rvert \lt \gamma_2 - \beta`$, a magnitude of at most 261691. With the mask $`m'`$ in $`[-9, 8]`$ (these 18 values are justified below), the test accepts only $`v \in [-261683, 261682]`$.

Hints get the same treatment. Each coefficient that would receive a hint under at least one value of the mask is counted, and the count may not exceed 55.

Taken together, the two conditions are the *filter*. An *iteration* is one pass through the standard's signing loop, on a fresh nonce. If the filter is applied, and the test's window on $`\psi`$ replaces the standard's bound on $`\mathbf{z}`$, an attempt is accepted with probability 0.185, while an iteration signs with probability 0.195.<sup>[computed](../../code/calc/gyre/circuit.py)</sup>

A few attempts are lost this way, but each accepted attempt is an iteration that signs, on the nonce $`\mathbf{y} = \lfloor \xi/8 \rfloor - y_0 - \mathbf{m}`$ stored in $`\xi`$. Attempt and iteration share $`\mathbf{w}_1`$, the hash input and the signature.

The filter must be given exactly the high bits as $`\mathbf{w}_1`$, which forces [the carry](wrapped-response.md#preprocessing) that supplies them to compare the bits of its uniform residue $`\mathbf{R}`$ above the eight lowest. This takes 24 multiplications for each coefficient before the message; an unfiltered circuit handles the top five bits with 12.<sup>[computed](../../code/calc/gyre/circuit.py)</sup>

## Simulating an accepted attempt from a signature

The reduction uses this correspondence in the opposite direction. Inside the game it receives all of $`\mathbf{t}`$, low part $`\mathbf{t}_0`$ included, even though the public key of the standard does not contain $`\mathbf{t}_0`$. The reason for this, and how the gap gets closed, appear in [a later section](#from-the-game-to-fips-204).

1. Obtain a signature $`(\tilde{c}, \mathbf{z}, \mathbf{h})`$ from the oracle.
2. Evaluate $`\mathbf{A}\mathbf{z} - c\mathbf{t}`$ and obtain $`\mathbf{w}_1`$ and $`\mathbf{r}`$ from it.
3. Sample fresh masks $`\mathbf{m}`$ and $`\mathbf{m}'`$, the three low bits $`\mathbf{l}`$ of $`\xi`$, and the four-bit digits $`\mathbf{u}`$ padding $`\psi'`$.
4. Over the integers, record the view that would have arisen from these values.

The view obtained this way is

```math
\psi = 8(\mathbf{z} + \mathbf{m} + y_0) + \mathbf{l}, \qquad \psi' = 16(\mathbf{r} + \mathbf{m}' + v_0) + \mathbf{u} - \mathbf{w}_1 ,
```

where $`v_0`$ is a constant worth about half a cell and centres the low part much as $`y_0`$ centres the nonce. The trailing term stems from the cells of the high-bits decomposition. A value of $`\mathbf{w}_1`$ picks out a cell centred at $`2\gamma_2\mathbf{w}_1`$. Multiplied by 16, that centre equals $`(q - 1)\mathbf{w}_1`$, which is congruent to $`-\mathbf{w}_1`$ modulo $`q`$.

By definition, the signature *fits* when this view passes the public test. A bijection links accepted attempts to pairs made of an iteration that signs and masks that fit, and both sides are uniformly distributed. A fitting signature thus has precisely the distribution of an accepted attempt, for any key, message and hash.<sup>[Lean](../../lean/Gyre/Online/Statement.lean#L204 "Gyre.Online.OneLaw")</sup>

The sizes of the two sample spaces are unequal. The nonce consists of 1,280 coefficients. A standard nonce lets each coefficient range over $`2^{20}`$ values. In Gyre's nonce, which is read from $`\xi`$ divided by eight, each coefficient ranges over $`q/8`$ values, somewhat fewer. Across the 1,280 coefficients, this makes the standard space larger by the factor

```math
\kappa = (2^{23}/q)^{1280} \approx 3.49 .
```

The factor shows up again in the probability of acceptance. An attempt's draws are accepted 18.5% of the time. Iterations with masks form a space 3.49 times as large, and among them 19.5% sign, of which 27% fit. The two regions are equal in size.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/gyre-nested-sets-dark.svg">
  <img src="../../figures/gyre-nested-sets.svg" width="640" alt="Two sample spaces drawn to scale. On the left are the draws of one attempt, of which 18.5% are accepted. On the right, 3.49 times larger, are standard passes with masks; 19.5% sign, and 27% of those fit. The accepted region and the region that signs and fits have the same area and are joined one to one.">
</picture>

**Figure 1.** Accepted attempts, and fitting signatures with their masks, drawn as one set inside each of the two sample spaces. The areas are to scale.

## Simulating a rejected attempt

When an attempt is rejected, the masks are never opened, and their only influence on the view is through $`\mathbf{A}\mathbf{m} - \mathbf{m}'`$. Were that vector uniform, the view in its entirety would be uniform too, under every key. Each attempt thus accounts for one application of decision MLWE on its masks, just as each ML-KEM ciphertext accounts for one.

$`\mathcal{D}_i`$, the distinguisher for attempt $`i`$, receives a vector that is either a real sample or uniform. It generates its own signing key and carries out attempt $`i`$, plugging the vector in at the position of $`\mathbf{A}\mathbf{m} - \mathbf{m}'`$. Rejected views are the only ones this step alters. Because of this, wherever the view passes, the distinguisher may present a uniform failing view instead, and the mask is never required.

The masks are picked so that this MLWE instance is the one whose hardness ML-DSA-65 already assumes. A value uniform on $`9k`$ consecutive integers can be written $`s + 9a`$, with $`s`$ uniform on $`[-4, 4]`$ like a key coefficient and $`a`$ uniform on $`k`$ values. Handed a sample $`\mathbf{A}\mathbf{s} + \mathbf{e}`$ of the key's instance, a distinguisher supplies the multiples of nine, the parts $`9a`$, itself. Here the argument is the [convolution lemma](../ground/assumptions.md), and [Bai et al., 2018](https://eprint.iacr.org/2015/483) make the same move (Theorem 5.1).

The extra work is slight. A coefficient of $`\mathbf{m}`$ ranges over $`9 \cdot 64 = 576`$ values and one of $`\mathbf{m}'`$ over $`9 \cdot 2 = 18`$, not over the powers of two 512 and 16. The value $`s`$ is formed from two trits, and the circuit of an attempt gains 2,822 multiplications of shared values. A bit costs one and a trit two, so each of the 2,816 coefficients costs one more (10 for 9 in $`\mathbf{m}`$, 5 for 4 in $`\mathbf{m}'`$), and three spare trits cost six.<sup>[computed](../../code/calc/gyre/circuit.py)</sup>

## Acceptance probability and oracle calls

Another task of the reduction is to let an attempt pass with the correct probability $`p`$, which depends on the key. Through the bijection of Figure 1 it factors as

```math
p = \kappa \cdot p_s \cdot (\text{the share of signatures that fit}),
```

where $`\kappa \approx 3.49`$ is the ratio of the two sample spaces and $`p_s`$ is the probability of an iteration signing. The last factor is the oracle's contribution: the reduction can see whether the masks it draws fit an answer. But the oracle repeats its loop until it signs, and that hides $`p_s`$. It is up to the reduction to supply $`\kappa p_s`$ itself, as the probability with which it calls the oracle.

The rate $`p_s`$ depends on the key too, yet a public approximation to it exists: draw $`\mathbf{z}`$ as a nonce, put a uniform vector where $`\mathbf{w} - c\mathbf{s}_2`$ would stand, and apply the standard's tests to the pair. No secret is used.

This public rate differs from $`p_s`$ by at most $`\varepsilon(\mathbf{A})/2`$, with $`\varepsilon(\mathbf{A})`$ a Fourier sum that is a function of the matrix only. A matrix is termed *typical*, or *regular*, when this sum is small. Averaged over uniform matrices, the sum is less than $`2^{-395}`$, which the page on [exact tests](../test-hidden/exact-tests.md) shows.

With probability about $`\kappa`$ times the public rate, $`3.49 \cdot 0.195 = 0.68`$, the reduction makes one call to the oracle. When the answer fits, the reduction presents the view it has computed and the mask. Otherwise it presents a uniform failing view. After $`L`$ iterations of its loop the oracle may abort, which [a small correction](../../proofs/gyre.md#4-proof-of-theorem-1), valid from $`L = 6`$ upward, takes into account.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/gyre-games-dark.svg">
  <img src="../../figures/gyre-games.svg" width="640" alt="The chain of games. The circuit on the black box equals the online game exactly. For each attempt, an accepted view is replaced by one standard signature with masks that fit, at a cost of 1.75 times epsilon of A, and a rejected view by a uniform failing view, at a cost of one MLWE term. The last game reads no key and is a forger against the standard signer.">
</picture>

**Figure 2.** The games in sequence. Attempts are replaced one at a time, and each branch contributes one term to the bound.

## The theorem

**Theorem.** Consider the circuit running on ideal shared arithmetic. For any hash $`H`$, any $`\mathsf{ExpandA}`$, any $`L \ge 6`$ and any adversary that submits messages to at most $`Q_s`$ attempts, the reduction to a standard signer establishes

```math
\Pr[\text{forgery}] \le \mathsf{Adv}^{\mathsf{euf}}(Q_s) + \sum_{i=1}^{Q_s} \mathsf{Adv}^{\mathsf{mlwe}}(\mathcal{D}_i) + Q_s \cdot \mathbb{E}\min\left(1, \tfrac{7}{4}\varepsilon(\mathbf{A})\right) + Q_s 2^{-299}.
```

Left to right, the terms are:

- forgery against ML-DSA-65 given $`Q_s`$ signing queries, uniform draws and a fully public $`\mathbf{t}`$ ($`Q_s`$ counts attempts, so $`2^{64}`$ signatures take up to $`2^{66.4}`$ queries, above the usual cap of $`2^{64}`$);
- the MLWE instance of the key, one term per attempt, via the distinguishers $`\mathcal{D}_i`$;
- the public rate, since $`\kappa/2 \lt 7/4`$;
- the caps on the reduction's repeated draws.

The strong form, which concludes with strong forgery, adds $`Q_sL/2^{25600}`$ when each passing attempt is treated as signed.<sup>[Lean](../../lean/Gyre/Circuit/Statement.lean#L307 "Gyre.Circuit.Unforgeable")</sup> If instead only released signatures are counted, it picks up $`Q_s`$ more MLWE terms and $`Q_s 2^{-13000}`$.<sup>[Lean](../../lean/Gyre/Circuit/Released/Main.lean)</sup>

Because the reduction runs the adversary once, sets no value of $`H`$ and reads none of its queries, the bound holds for SHAKE256 as specified and has no factor for queries to $`H`$. The same argument makes it hold against quantum access to $`H`$.<sup>[proof](../../proofs/gyre.md#5-quantum-adversaries-and-unreleased-signatures)</sup>

## Concrete cost of the MLWE terms

We state the bound in bits under the assumption that an attack's advantage grows linearly in its work. If the problem is treated as a black box, the sum of MLWE terms costs $`\log_2 Q_s`$ bits with respect to the key's instance, the MLWE problem posed by an ML-DSA-65 key: 66 bits for $`2^{64}`$ signatures made from $`2^{66}`$ attempts.

The figure errs on the pessimistic side. Reducing to the key's instance gives the distinguisher the multiples of nine, values that a rejected attempt keeps secret. In fact the distinguishers confront the masks at their true width, uniform on 576 and 18 values: each has a twin with the same advantage against the MLWE instance at that width.<sup>[Lean](../../lean/Gyre/Own/Main.lean "Gyre.Own.Main.terms")</sup> Estimates put that instance 88 bits above the key's in the [core-SVP model](../../security/margins.md#five-cost-models), 84 in gates and 75 in quantum gates. Taken at that estimate, which concerns a different distribution, the sum costs nothing visible over $`2^{64}`$ signatures.<sup>[estimated](../../security/margins.md)</sup>

The result is sensitive to the linearity assumption. If the advantage grows instead as the square root of the work, masks at their true width end up 49 bits weaker than a standard key, the comparison being of the work, in gates, at which each bound reaches 1.<sup>[estimated](../../security/margins.md#the-linear-rule)</sup> Wider masks get rid of the sum altogether and add a round, the approach of [band opening](band-opening.md).<sup>[Lean](../../lean/Gyre/Band/Statement.lean#L155 "Gyre.Band.Unforgeable")</sup>

## From the game to FIPS 204

The theorem is stated for an idealized signer and ideal arithmetic. Four main gaps lie between it and the standard, and between it and real parties; [the proof](../../proofs/gyre.md#6-reduction-to-fips-204) lists smaller ones.

- **The low part of the key.** From a view that passes, one learns $`\mathbf{r}`$, the low bits that FIPS 204 tests, up to the small mask, and from its signature $`\mathbf{r} + c\mathbf{t}_0`$. From both, $`c\mathbf{t}_0`$ follows up to that mask, so the standard game must publish all of $`\mathbf{t}`$; section 6.1 of FIPS 204 says that $`\mathbf{t}_0`$ need not be secret. An auxiliary lemma closes the gap: a reduction can learn $`\mathbf{t}_0`$ from signatures on messages of its choice. The coarse count in Lean uses $`2^{38}`$ of them, and [the proof on paper](../../proofs/low-bits.md) gets by with fewer. Apart from about $`2^{-256}`$, the only keys on which the lemma fails are atypical ones: keys on which, for most messages, the signer aborts or signs with a zero challenge, and keys whose matrix is not typical.<sup>[Lean](../../lean/Gyre/Circuit/Corollary.lean#L29 "Gyre.Circuit.FromHighBits")</sup> They make up less than $`2^{-203}`$ of all keys when the functions are random, for any cap $`L`$ on the signer's loop from the standard's 814 up to $`2^{64}`$.<sup>[Lean](../../lean/Common/LowBits/Mean/Statement.lean#L24 "Common.LowBits.Mean.Small")</sup> For SHAKE itself, the smallness of this share is a premise.
- **Seeds.** Keys and nonces are uniform draws in the game and are expanded from seeds in the standard. The step is written for the hedged signer, which is the default and mixes fresh randomness into each nonce. The reduction needs fresh answers, which the deterministic signer does not give: it repeats its answers. The step adds four terms for SHAKE256 under secret prefixes (Lean counts one of them per query) and, for a repeat of the fresh randomness, about $`2^{-128}`$ at $`2^{64}`$ signing queries and $`2^{-124}`$ at $`2^{64}`$ signatures of the group. Lean bounds the loops, so its count also includes the probability that $`\mathsf{ExpandA}`$ exceeds its bound and a search for an input on which $`\mathsf{SampleInBall}`$ does not terminate.<sup>[proof](../../proofs/low-bits.md#from-drawn-values-to-the-standards-seeds), [Lean](../../lean/Fips204/Statement/DerivedFixed.lean)</sup>
- **The matrix.** For SHAKE128 the term in $`\varepsilon(\mathbf{A})`$ is a premise on $`\mathsf{ExpandA}`$. Its place is that of the min-entropy of $`\mathbf{w}_1`$ in the published proofs of ML-DSA, which bound that quantity for a uniform matrix ([Barbosa et al., 2023](../../references.md#barbosa23), Appendix A). The premise needs a seed that no party chooses.
- **The MPC protocol.** [Gyre's MPC protocol](gyre.md) must hide values, open them correctly, and fix the message before $`\mathbf{w}_1`$ is revealed. Its proof assumes ideal links between parties. The proof brings in a factor for the key generations that opened a seed, and a term for queries to a hash that the protocol uses, modelled as a random oracle.<sup>[Lean](../../lean/Gyre/Engine/Statement/Game.lean#L289 "Gyre.Engine.Unforgeable")</sup>

One theorem joins these steps. It starts from a forgery, given as bytes, against the parties on ideal links. It arrives at a forger against the key generation and hedged internal signer of FIPS 204 as written, and at the MLWE terms, with the SHAKE terms above as premises. It takes the corrupt set as fixed, the adversaries as classical and the loops in signer and verifier as bounded, and leaves running time out of the count.<sup>[Lean](../../lean/Gyre/Standard/Statement.lean#L92 "Gyre.Standard.Short")</sup>

## Running time of the reductions

Not counting the simulated preprocessing of the circuit, the MPC protocol and the step that learns $`\mathbf{t}_0`$, the reductions complete in fewer than $`2^{120}`$ steps at $`2^{64}`$ attempts and $`L = 814`$, for messages of up to $`2^{20}`$ bits and up to $`2^{20}`$ steps for a permutation of the hash, beside their requests to the signer.<sup>[Lean](../../lean/Cost/Statement/Gyre.lean#L53 "Cost.Gyre.Unforgeable"), [Lean](../../lean/Cost/Statement/Gyre.lean#L65 "Cost.Gyre.Steps")</sup> Once advantages are measured against work, this fixed work contributes a constant term, and below that term the bound is vacuous. At $`2^{64}`$ signatures that term is $`2^{-76}`$ against the standard signer and $`2^{-93}`$ for the masks at their own width, but it reaches $`2^{-9}`$ on the key's instance, and passes 1 there when the instance is priced with a quantum sieve. [One budget for all attempts](../../proofs/counted-reductions.md#whole-designs-on-the-same-library) brings these two to $`2^{-24}`$ and $`2^{-12}`$ on paper.<sup>[computed](../../code/calc/terms/gyre_reduction.py), [estimated](../../security/margins.md#the-work-of-the-reductions)</sup>

## Distribution of the signatures

Gyre's signatures are distinguishable from those of a standard signer. In Gyre, $`\mathbf{z}`$ has a slightly narrower range. Of standard signatures, 42% have a coefficient outside it. The statistical distance of one signature from the standard distribution is 0.58, with virtually all of it in $`\mathbf{z}`$.<sup>[computed](../../code/calc/gyre/circuit.py)</sup>

The proof makes no use of closeness. Its only requirement is a bounded ratio. No signature may have more than 3.7 times the probability it has under the standard signer, so that rejection sampling can supply it. The ratio is the reciprocal of the fraction of signatures that fit, the 27% given above.

The [flat circuit](../walls/rung-one-costs.md#statistical-closeness-to-the-standard-signer), a variant of Gyre whose public test accepts each value that passes under some mask, reverses the trade-off. Its signatures are $`2^{-88}`$-close to the standard distribution, averaged over keys and for an observer restricted to signatures. Getting this close means that in about one attempt out of 27 the parties see a valid triple $`(\tilde{c}, \mathbf{z}, \mathbf{h})`$ that no standard signer produces.<sup>[computed](../../code/calc/gyre/flat.py)</sup> A classical black-box reduction that keeps the key and does not program the hash cannot simulate these attempts: with the standard verifier, it loses the probability of such a triple, up to a strong forgery ([Theorem 5](../../proofs/lower-bounds/reductions.md#too-many-hints)).<sup>[Lean](../../lean/LowerBounds/Reductions/Statement/Stock.lean)</sup>

## Related circuits

Band opening and secret tests are two variants of the filtered circuit described here. Moving a step toward ML-DSA in [the hierarchy](../ground/assumptions.md) of assumptions adds secret multiplications to each attempt, and adds rounds, counted as openings. Gyre's MPC protocol has an implementation for the filtered circuit and for band opening alone, and proofs for these two and [for secret tests](../../proofs/gyre-programs.md#4-secret-tests-on-the-engine). In both rows of the table, all of $`\mathbf{t}`$ is public.<sup>computed: [row 1](../../code/calc/gyre/circuit.py), [row 2](../../code/calc/gyre/band.py)</sup>

| Circuit | The proof ends in | Hash | Secret multiplications | Rounds after the message |
|-|-|-|-|-|
| filtered, public tests | stock unforgeability, and the key's own MLWE once per attempt | left alone | 137,077 | 2 or 3 openings |
| [band opening](band-opening.md) | stock unforgeability alone | left alone | 155,759 | 3 or 4 openings |

The second variant hides the test. For a typical matrix, the proof for [secret tests](../test-hidden/exact-tests.md) also ends at standard unforgeability with no other assumption, and the distribution is the standard one when the coordinator is honest.<sup>[proof](../../proofs/gyre-programs.md#4-secret-tests-on-the-engine); [Lean](../../lean/LowerBounds/Exact/Main.lean#L21 "LowerBounds.Exact.unforgeable") for the ideal attempt</sup> On [the textbook circuit](../../specs/exact-circuit.md#3-the-circuit-over-an-arithmetic-black-box) secret tests run to 412,896 secret multiplications over a tape of 670,947 values,<sup>computed: [script](../../code/calc/bounds/exact.py), [its tape](../../proofs/gyre-programs.md#3-the-textbook-circuit-is-good)</sup> and 7 or 8 openings. The multiplications after the message draw on preprocessed triples. [Yedoma](../test-hidden/yedoma.md) runs secret tests on a circuit designed for it. It comes with [code](../../code/yedoma), [a paper proof](../../proofs/yedoma.md#6-the-theorem) from real messages, and [Lean](../../lean/ExactSeeds/Main.lean) over an ideal MPC protocol and for a model with one setup and the circuits as premises.

Two other designs work differently. With a programmed hash, [a secret choice among cuts](best-cut.md) raises the pass rate of a circuit that has the filtered circuit's masks, of 576 and 18 values, and no filter. Designs that [open the whole commitment](../test-hidden/open-commitment.md) are out of this reduction's scope: their signatures lie outside the standard signer's support. They send far fewer bytes.

## Related work

Threshold schemes have classically aimed at a reduction to the single-party signer, from [Canetti et al., 1999](https://doi.org/10.1007/3-540-48405-1_7) for threshold DSS to [Lindell's three-round Schnorr](../../references.md#lindell22), and [the universal thresholdizer](../../references.md#bgg18) achieves it through FHE. [Quorus](../../references.md#quorus) and [Mithril](../../references.md#mithril), threshold ML-DSA schemes, hide rejected attempts under MLWE too, and program the hash. [Quorus 2.0](../../references.md#quorus-2) states that rejected attempts can be simulated statistically, with no added noise, and uses this to build a signer with the standard distribution. Fitting masks around a signature has a classical counterpart in section 5.3 of [Abe and Fehr, 2004](https://eprint.iacr.org/2004/119), for Schnorr without rejection. There the forger queries the single signer's oracle and makes the simulated run end in that signature.

## Files

[Specification](../../specs/gyre.md) · [proofs](../../proofs/gyre.md) · Lean statements for [the circuit](../../lean/Gyre/Circuit/Statement.lean) and [the online game](../../lean/Gyre/Online/Statement.lean) · [code](../../code/gyre/README.md)
