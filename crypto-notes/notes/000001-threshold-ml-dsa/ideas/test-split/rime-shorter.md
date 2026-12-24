# Cheaper local rejection in Rime

We describe five modifications that make the local rejection test of [Rime](rime.md) cheaper. Four of them shorten what the test must hide in the response. The remaining one, Rime with accept bits first, is a design with its own parameters, and it sends less for attempts that fail. Readers are expected to know Rime.

## Cost of the local test

A Rime signer responds with its nonce plus the *shift* $`c\mathbf{s}^{(i)}`$, the product of the challenge $`c`$ and the signer's share $`\mathbf{s}^{(i)}`$ of the key. Each signer tests that response and releases it only if the test passes, so that the shift stays hidden. The pass rate of the test is one in $`M`$, and $`M`$ is determined by $`\nu`$, the length of the shift counted in standard deviations of the nonce: $`\ln M`$ is roughly 7.5 times the largest $`\nu`$ accepted by Rime's [key check](rime.md), which is applied to each share at key generation, and close to 10 times the typical one.<sup>[computed](../../code/calc/rime/release_cost.py) at 3 of 5</sup> Rime's key check caps the length of a share, and with it the length of a shift. An attempt succeeds only if all $`T`$ tests pass in it, so at the typical $`\nu`$ a signature takes about $`e^{10 T \nu}`$ attempts. A shorter shift would make Rime cheaper, as would less traffic from attempts that fail.

Sharing divides the key into pieces $`\mathbf{s}_U`$, indexed by the sets $`U`$ of $`T-1`$ parties, and the parties outside $`U`$ hold $`\mathbf{s}_U`$. A 3-of-5 group has ten pieces, matching the ten pairs of parties, and each party holds the six pieces whose pair leaves it out. For any $`T-1`$ corrupt parties, the piece indexed by their set is held by honest parties only, and the proof hides that piece. A signer combines the pieces it holds into its share. Each piece has two parts, $`\mathbf{s}_{U,1}`$ and $`\mathbf{s}_{U,2}`$, as the key does. The squared length of a typical shift is the size of a share, counted in pieces, times the size of a piece relative to the width of the nonce:

```math
\nu^2 \approx m \cdot \tau \left( \frac{\lVert \mathbf{s}_{U,1} \rVert^2}{\sigma_1^2} + \frac{\lVert \mathbf{s}_{U,2} \rVert^2}{\sigma_2^2} \right).
```

In the formula, $`m`$ is the squared length of a share with one piece as the unit, the challenge has $`\tau = 49`$ nonzero coefficients, and $`\sigma_1, \sigma_2`$ are the standard deviations of the two parts of a signer's nonce. The verifier places its bound on the sum of $`T`$ nonces, so $`\sigma^2`$ scales as $`1/T`$, and the number of attempts grows as $`\exp(T^{1.5})`$ even when $`m = 1`$.

This growth is left intact by all five modifications below, each of which lowers a constant.

1. The even split of each piece makes $`m`$ smaller. Rime already contains it, and all figures on this page include it.
2. With accept bits first, each signer begins by announcing one bit, whether it accepts an attempt, and responses follow only for attempts that all signers accepted. It does not touch $`\nu`$, spares failed attempts their responses and costs an extra round.
3. A rebalanced key moves the key's width into the part where the verifier's bound leaves more room, so that a piece is shorter relative to the widths of the nonce.
4. With share estimates, a signer runs the test on its share minus a value that the proof may reveal, and $`m`$ decreases further.
5. The ML-DSA-87 parameter set changes the goal to a signature for ML-DSA-87's verifier.

Items 3 and 4 save traffic, but their assumption is further from ML-DSA: MLWE at parameters outside the standard.

## Even split of each piece

Not knowing which piece the proof hides, a signer must hide all of its share. At 3 of 5 the ten pieces could each go undivided to one of the three signers. [*Mithril*](https://eprint.iacr.org/2026/013) (Celi, del Pino, Espitau, Niot and Prest, 2026), whose local test has the form of Rime's, hands them out by a balanced partition so that no signer carries more than four whole pieces; the result is a share of squared length 4. In the *even split*, a piece is divided into equal parts among its holders. Within a signer set $`S`$, $`\lvert S \setminus U \rvert`$ signers hold the piece $`\mathbf{s}_U`$, and accordingly $`\mathbf{s}^{(i)} = \sum_{U \not\ni i} \mathbf{s}_U / \lvert S \setminus U \rvert`$.

The squared length of half a piece is a quarter of the piece's, and that of a third is a ninth. With 3 of 5, a signer holds six pieces. It has one of them to itself, shares four with one co-signer and one with both co-signers, so that $`m = 1 + 4/4 + 1/9 = 2.11`$ (Figure 1).

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/rime-split-dark.svg">
  <img src="../../figures/rime-split.svg" width="640" alt="How three signers of 3 of 5 divide ten pieces. Handed out whole and balanced, the pieces give shares of squared length 4, 3 and 3. Split evenly among holders, each signer carries one whole piece, four halves and one third, of squared length 2.11.">
</picture>

Figure 1. Undivided pieces versus the even split, at 3 of 5. A square's side gives the fraction of a piece that a signer carries, which makes its area the squared length.

The test is evaluated over the reals, with shares scaled by $`L`$, the common denominator. Responses are sent modulo $`q`$, where $`1/L`$ exists, and they are short again only once summed over all signers. Multiplied by $`L`$, any one response would reveal the hidden piece modulo 2 or 3, as the number of honest holders dictates.<sup>[measured](../../code/calc/security/attacks-rime-bare-responses.py)</sup> Rime's masks block this. They are derived from keys that pairs of parties share and hide each response, so that the responses are visible only in sum.

When there are exactly $`T`$ signers and $`T-1`$ corrupt parties, no sharing along these lines reaches $`m \lt 1`$, as for some corrupt set the hidden piece is carried by one signer only.

## Accept bits before responses

In each attempt a signer spends 1,920 bytes on a commitment and, if it accepts, 3,680 bytes on a response. Most responses are wasted: unless all signers accept, an attempt ends without a signature. In *Rime with accept bits first*, the first message from a signer carries only its accept bit for each attempt. The coordinator follows with a request for responses to at most four of the attempts that all signers accepted. The reason for the limit is that most such attempts combine into a signature within the verifier's bounds: on ML-DSA-65, five in six at 3 of 5, and between 0.76 and 0.94 of them for up to five parties.<sup>[estimated](../../code/calc/rime/rows.py), on a measured curve for hints</sup>

| Rime with accept bits first | |
|-|-|
| Setting | a handful of signers, all but one of them possibly corrupt |
| Verifier and key | stock ML-DSA-65 or ML-DSA-87; one long-term key |
| Assumptions | as for Rime: ML-DSA's lattice problems (the instances of ML-DSA-87 and ML-KEM-1024 for ML-DSA-87), with a weaker notion on approved messages, defined below |
| Rounds | 3.4 on average at 3 of 5 |
| Bytes | 70 kB per signer at 3 of 5, where Rime sends a computed 79 in about as many rounds |
| Misbehaviour | the session fails; the cheater is not identified |

At 3 of 5, a Rime signer sends 267 kB in two rounds, and a signer in Rime with accept bits first sends 70 kB in 3.4 rounds on average.<sup>[measured](../../benchmarks/designs/rime-flags.md)</sup>

Small sessions account for most of the saving. A session runs roughly twice as many attempts as a signature needs on average, and a session that fails is repeated, with new commitments each time. Rime's two-round form also gains from small sessions: with sessions of 28 attempts rather than 75, it sends 113 kB in 2.4 rounds on average.<sup>[measured](../../benchmarks/designs/rime.md#t3-n5-f2-set65-k28-option-small-session)</sup> At 15 attempts it sends 79 kB in 3.5 rounds, by a count that puts accept bits first at 71. It follows that, in the rounds of their own rows, the bits save a tenth at 3 of 5, nearly a quarter at 5 of 5 and nothing for two signers. The saving is larger after the message (17 kB, or 16 in runs, for 50 at 3 of 5) and, with spare commitments and smaller sessions, in five rounds (43 for 62) or at 2 of 3 with one more round (14 for 18).<sup>[computed](../../code/calc/rime/cells.py)</sup>

Accept bits first also adds a round. On messages the honest signers did not approve, its bound is Rime's. On a message they did approve, it reaches a weaker notion. The notion proved for Rime on such messages is [released unforgeability](rime.md#security), a bound phrased in terms of the attempts whose responses were released. In accept bits first, an attempt is considered released after all honest signers have set their bits, whether or not its responses are ever requested, and Rime's bound holds under this notion.<sup>[Lean](../../lean/Rime/Statement/Further.lean#L85 "Rime.AcceptBitsFirst")</sup> The difference between the two notions is large. In a session of $`K`$ attempts a lone honest signer sets approximately $`K/M`$ bits, one whenever an attempt passes its test. The ratio $`K/M`$ ranges from 3.1 to 4.8 at $`T = 2`$ and from 6.9 to 166 for larger $`T`$, and runs record 4.0, 11.0 and 43.8 bits at 2 of 3, 3 of 5 and 5 of 5, with 3.5, 12.4 and 44.0 from the formula.<sup>[measured](../../code/calc/security/attacks-rime-accept-bits.py)</sup> The signer never releases more than four responses, and it turns down both a request for a fifth and a second request. This notion excuses all attempts on which the lone honest signer set its bit, and all of them are on the approved message. A proof that counts only attempts whose responses went out loses 66 to 67 bits on SelfTargetMSIS at $`2^{64}`$ sessions.<sup>[proof](../../proofs/rime-answered.md#1-wins-and-theorems)</sup> At 3 of 5, 144 bits in gates outlast this loss, and the work of the solver itself makes the bound level off at $`2^{-41}`$ to $`2^{-19}`$, by two counts.<sup>[computed](../../code/calc/security/rime-answered.py) on estimated prices</sup> The loss is due to a guess and implies no attack. Most of it cannot be avoided by classical solvers of this kind.<sup>[proof](../../proofs/rime-answered.md#5-what-it-costs-and-how-much-is-forced), figures estimated</sup> The decoy flags we propose here bring it under 4 bits, assuming static corruption, one description and no cloning, at 1.1 to 2.1 times the responses.<sup>[proof](../../proofs/rime-answered.md#6-decoy-flags)</sup>

Lean checks the bound for this notion; the bytes and rounds are measured on [the Rime code](../../code/rime/).

Here we have the simplest case of [conditional release](../across/conditional-release.md), in which the response $`\mathbf{z}`$ is opened after the attempt is known to pass, and not before. [*Quorus*](https://eprint.iacr.org/2025/1163) (2026), which evaluates its test in MPC, does the same and opens the verdict before $`\mathbf{z}`$.

There is another saving that adds no round. If the coordinator and one signer run on the same machine, that signer, the host, can answer first, and if there are at least three signers, the others answer only the attempts the host accepted. In Rime's two-round form their traffic then drops by a quarter, to 199 kB at 3 of 5.<sup>[measured](../../benchmarks/designs/rime.md)</sup> Sessions of 15 attempts bring it to 59 kB in 3.5 rounds, less than accept bits first sends.<sup>[computed](../../code/calc/rime/cells.py)</sup> With accept bits first, the host can also [try several of its own pieces](kept-pieces.md#first-protocol-a-host-that-tests-first) before the others run their tests, so as to waste fewer of their commitments on its refusals. Trying two pieces, the host can leave its verdicts unproved if $`M \gt 2`$, though the bound for released attempts then loses more,<sup>[proof](../../proofs/kept-pieces.md#2-the-host-goes-first)</sup> and with proved verdicts it can try more.<sup>[sketch](../../proofs/kept-pieces.md#2-the-host-goes-first)</sup>

## Rebalanced key

The verifier has [two noise bounds](../ground/mldsa.md). The bound on the response $`\mathbf{z}`$ is far looser than the bound on the noise absorbed by the hints, and Rime's nonces have $`\sigma_1^2 = 32 \sigma_2^2`$. A stock key is equally wide in both parts. In the formula for $`\nu^2`$, a coefficient of $`\mathbf{s}_1`$ then carries $`1/32`$ the weight of a coefficient of $`\mathbf{s}_2`$. The 1,536 coefficients of $`\mathbf{s}_2`$ enter at full weight and the 1,280 of $`\mathbf{s}_1`$ amount to 40, which leaves $`\mathbf{s}_2`$ with 97% of $`\nu^2`$.

A *rebalanced key* moves width from $`\mathbf{s}_2`$ to $`\mathbf{s}_1`$. [Its pieces](../../specs/rime-variants.md#3-gaussian-pieces) are Gaussian, with variances of 54 to 64 in $`\mathbf{s}_1`$ and 2.2 to 2.3 in $`\mathbf{s}_2`$. A stock key has 6.67 in both. At equal nonce width the change shrinks $`\nu`$ by just over a quarter, and $`\ln M`$ with it.<sup>[computed](../../code/calc/rime/shares.py)</sup>

The proof must now assume MLWE at the rebalanced widths. This instance is not the stock one. It is asymmetric MLWE in the sense of [Zhang et al., 2020](https://eprint.iacr.org/2019/510), who build a variant of Dilithium on it. A reduction that adds noise goes from the stock instance to wider errors and never to narrower ones, and the rebalanced $`\mathbf{s}_2`$ is narrower. The result is that stock pieces depend on ML-DSA's lattice problems and the rebalanced key depends on MLWE at other parameters. The widths are tuned to the group size. At the widths for 2 of 2 and 2 of 5, published estimators put the new instance 0.3 to 3.1 bits above the stock one, depending on the cost model.<sup>[estimated](../../security/margins.md#instances)</sup> At the smallest widths across all rows it lies between 0.2 bit below the stock one and 2.7 bits above.<sup>[estimated](../../code/calc/margins/quoted.py)</sup>

## Share estimates

The share length $`m`$ strays a long way from 1 as the group grows, and under the even split it reaches about 10 at 5 of 9. The masks give some freedom here. Only the sum of the responses is visible. A signer may therefore run the test on one share and respond with another, if the difference is a value that the proof may reveal. Such a value is a *share estimate*. Parties $`i`$ and $`j`$ each compute the same noisy sum over the pieces held by both. The noise is derived from their pair key, which is also the key their masks are derived from:

```math
\mathbf{g}_{ij} = \sum_{U \not\ni i, j} \mathbf{s}_U + \text{Gaussian noise}.
```

Signer $`i`$ subtracts a weighted sum of its estimates from its share. The key check and the test see only the remainder, while the response is still formed from the share before the subtraction. The weights are public, and the estimates are never sent. Accepted responses, though, are centred on $`c`$ times the estimated part, and over many signatures the estimates show through. The proof reveals all of them at the start. The pieces are drawn wider to make up for this, so that the hidden piece keeps its width when conditioned on all estimates and all other pieces.

Figure 2 works through two pieces, $`x`$ and $`y`$. MLWE counts on the width of $`x`$ given $`y`$, and rejection must hide the width of $`x + y`$. Absent an estimate, pieces of width 1 give a sum of width 1.41. Suppose both are drawn at twice the width and their sum is revealed with noise of variance $`4/3`$. The estimate still leaves $`x`$ given $`y`$ at width 1, but the unknown part of the sum is only 1.07 wide.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/rime-estimates-dark.svg">
  <img src="../../figures/rime-estimates.svg" width="640" alt="What the adversary does not know about two pieces. Without an estimate the uncertainty is a disc, and the sum of the pieces is 1.41 times as wide as one piece. With pieces twice as wide and a noisy estimate of their sum it is a tilted ellipse: one piece given the other keeps its width, and the sum is only 1.07 times as wide.">
</picture>

Figure 2. How uncertain the adversary is about two pieces, first without a noisy estimate of their sum and then with one.

Table 1 compares four sharings at three group sizes by their value of $`m`$:

- pieces assigned whole by Mithril's balanced partition, for the signer placed worst;
- the even split;
- the share with estimates subtracted;
- the shortest linear sharing, which is a lower bound.

The unit for $`m`$ is the width the hidden piece still has given everything revealed. With this unit, $`m`$ already accounts for the widening that the estimates need.

| $`T`$ of $`N`$ | pieces | whole and balanced, worst signer | even split | with estimates | shortest linear sharing |
|-|-|-|-|-|-|
| 3 of 5 | 10 | 4 | 2.11 | 1.50 | 1.36 |
| 5 of 9 | 126 | 26 | 10.04 | 1.96 | 1.66 |
| 7 of 10 | 210 | 30 | 11.75 | 1.94 | 1.67 |

Table 1. Values of $`m`$, in units of the width left to the hidden piece.<sup>[computed](../../code/calc/rime/shares.py)</sup>

Estimates take $`m`$ below two, and it cannot go much lower. With Gaussian keys and real weights, the mean $`m`$ of the shortest linear sharing has a closed form. It does not decrease as $`N`$ grows and stays below 4 for all $`T`$.<sup>[Lean](../../lean/LowerBounds/Looks/Least/Main.lean); [proof](../../proofs/rime-variants.md#91-the-shortest-linear-sharing)</sup> The rows with estimates sit 10 to 18% above it. The number of pieces therefore does not prevent a short shift. The exponent $`T^{1.5}`$ is another matter, and it stays.

The assumption bears the cost. Conditioned on the estimates, the hidden piece is Gaussian about a known real centre, which is the setting of Hint-MLWE ([Kim et al., 2023](https://eprint.iacr.org/2023/623), Lemma 7). For the proof this means assuming MLWE on a grid, an instance of MLWE at other parameters. Here the secret is drawn in steps of $`1/64`$, its fractional parts are revealed, and the image of its integer part must still be indistinguishable from uniform. The hardness of MLWE on a grid follows, with almost no loss, from MLWE with continuous errors, in the variant where samples must be distinguished from uniform integers plus the same errors.<sup>[proof](../../proofs/rime-variants.md#5-estimates-of-the-share), Lemma E4</sup> The reductions we know from MLWE over the integers all work at narrower widths. A reduction from ML-DSA's own instance by added noise would need a hidden piece that retains four to six times the stock variance,<sup>[computed](../../code/calc/rime/uniform_smoothing.py)</sup> and at these sizes that undoes most or all of the gain.

No estimate may be drawn a second time, because a second noisy value leaks more than the pieces were widened to absorb. The noise of an estimate comes from the pair key, so the estimate is never redrawn and its leakage happens once. Parties could instead send their noisy sums to all the others, as [published estimates of the share](obstacles.md#published-estimates-of-the-share). In a first-order model this saves attempts,<sup>[computed](../../code/calc/rime/variants.py)</sup> but with false estimates $`T - 1`$ cheaters can aim the key check at the piece they lack.<sup>[proof](../../proofs/aimed-check-riding-openings.md#1-published-estimates-aim-the-key-check), in ML-DSA-65's format; [measured](../../code/calc/security/attacks-rime-published-estimates.py)</sup>

*Rime with share estimates* brings together share estimates, a rebalanced key and accept bits first. At 3 of 5 it sends less than any other variant on this page. At 7 of 10 it still signs. On ML-DSA-65 more than a third of its sessions fail there,<sup>[measured](../../code/calc/rime/variant_rates.py)</sup> and in ML-DSA-87's format its proof loses 11 bits at an advantage of $`2^{-192}`$.<sup>[computed](../../code/calc/rime/variant_constants.py)</sup>

[Nilas](../test-skipped/nilas.md) pays a leak of this kind with every signature and must retire its key because of it. An option in between is *rejecting part of the shift*. The test hides only part of $`c\mathbf{s}^{(i)}`$ and each response reveals the rest, so this option also limits the number of signatures under one key. The gain falls fast as the limit grows. In a first-order model at $`N = T`$, a limit sixteen times the one up to which no test is needed at all leaves the shift [only 3% shorter](../../code/calc/rime/partial.py), too little to help a long-term key. [Rime under two counts](rime-capped.md#testing-part-of-the-shift) revisits the option for limits just past those at which no test is needed.

## The ML-DSA-87 verifier

This variant targets ML-DSA-87's verifier. ML-DSA-87 keeps the bounds $`\gamma_1`$ and $`\gamma_2`$ of ML-DSA-65, but its module is larger and it sets $`\eta = 2`$ (ML-DSA-65 has 4). This leaves its stock pieces with less than a third of the variance. The larger module and $`\tau = 60`$ make up for part of this, and the shift comes out around 0.75 times as long.<sup>[computed](../../code/calc/rime/constants.py)</sup> The traffic of an attempt grows by a factor of around 1.4: a commitment takes 2,560 bytes and a response 5,152.

For 2 of 2 and 2 of 3, the traffic under ML-DSA-87 is a bit higher. At 2 of 3 it is 61 kB, up from 58 kB.<sup>[measured](../../benchmarks/designs/rime.md)</sup> At three signers or more ML-DSA-87 sends fewer bytes, and the pieces are still stock ones (with the instances of ML-DSA-87 and ML-KEM-1024 as assumptions). At 3 of 5 it sends 190 kB, down from 267 kB.<sup>[measured](../../benchmarks/designs/rime.md)</sup> In Mithril's figures the two parameter sets change order at the same place. At 2 of 2 Mithril lists 62 kB for ML-DSA-87 and 46 kB for ML-DSA-65, and at 3 of 3 it lists 124 kB and 137 kB in that order (Mithril, Table 9).

The switch to ML-DSA-87 affects the security margin. Rime's core trails a stock ML-DSA-87 key by 0.58 to 0.60 bit.<sup>[computed](../../code/calc/rime/variant_constants.py)</sup> Another term in its bound is for ML-KEM-1024, which the $`N`$ parties use, and this term now dictates the bound. This term is unchanged from Rime's row. At 3 of 5 the margin is 55.0 bits in gates, approximately 8 bits lower than the 63.2 of a stock ML-DSA-87 key.<sup>[estimated](../../security/margins.md#reserves)</sup> ([Margins of the signers](../../security/margins.md#signers).)

Alternatively, the group can hold a category 3 key in ML-DSA-87's format, built from Gaussian pieces whose variances are 1.0 to 2.0 in $`\mathbf{s}_1`$ and 0.44 in $`\mathbf{s}_2`$. A stock key of that parameter set has 2 in both. The narrower key pursues a different goal. Its MLWE instance is one of our choosing (MLWE at other parameters). At the narrowest widths and at 3 of 5, estimators put it 36 to 49 bits above ML-DSA-65's instance and 20 to 25 bits below ML-DSA-87's.<sup>[estimated](../../security/margins.md#instances)</sup> The key takes category 5's format, but its security level is not that of category 5.

## Comparison of the variants

Figure 3 traces, over group size, the bytes one signer sends for a signature. Its curves are Rime, Rime with accept bits first, Rime with share estimates and the ML-DSA-87 verifier.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/rime-frontier-dark.svg">
  <img src="../../figures/rime-frontier.svg" width="640" alt="Bytes that one signer sends for a signature, against the size of the group, on a logarithmic scale, for the ML-DSA-65 and ML-DSA-87 verifiers. Every form grows exponentially. From three signers on, accept bits first, share estimates and the larger verifier each lower the curve.">
</picture>

Figure 3. Traffic of one signer for each signature. For groups of three or more signers, any of the modifications lowers the curve, but the curve grows exponentially with or without them. Each Mithril point is twice the session cost from Mithril's table of ML-DSA-65 parameters (ePrint version, Appendix A, Figure 10, set for a success probability of 1/2 and $`2^{50}`$ signing queries). The points for our forms are at $`2^{64}`$ sessions. The legend gives each line's [rung](../ground/assumptions.md), where 2\* marks the instances of ML-DSA-87 and ML-KEM-1024.

If the pieces are stock (ML-DSA's lattice problems, and for ML-DSA-87 the instances of ML-DSA-87 and ML-KEM-1024) and the bytes are held under 2 MB, Rime with accept bits first gets to 4 of 7 and 6 of 6 at ML-DSA-65, and to 5 of 7 and 8 of 8 at ML-DSA-87.<sup>[computed](../../code/calc/rime/rows.py)</sup> Rime's proof applies to these rows, with its factor on MLWE at most 1.56 there, up from 1.51,<sup>[proof](../../proofs/rime-variants.md#2-the-ml-dsa-87-parameter-set)</sup> and its conditions are checked row by row.<sup>[computed](../../code/calc/rime/larger_groups.py)</sup> The Lean theorems do not reach these rows. Their combining rates (the fraction of all-accepted attempts that end in a valid signature) come from a fit.

## Further optimisations

When the signers outnumber the threshold, more parties hold each piece, and in a first-order model of the form with share estimates, adding one signer roughly halves the number of attempts at 7 of 10.<sup>[computed](../../code/calc/rime/variants.py)</sup> None of Rime's parameter sets makes use of this. [Earned responses on a menu](rime-earned-nearer.md#one-more-signer) and [Glaze on a menu](../test-hidden/glaze-menu.md) build on it.

The shifts $`c\mathbf{s}^{(i)}`$ all lie in the span of the share's multiples, which accounts for 256 of the 2,816 dimensions. A *nonce shaped by the share* ([specification](../../specs/rime-shaped.md)) adds $`a\mathbf{s}^{(i)}`$, with $`a`$ a small Gaussian polynomial. Its tail grows heavier exactly along those multiples, the directions in which the test clips, and the test compensates for the added width. The test targets Rime's distribution of accepted responses. We conjecture that Rime's proof goes through for the shaped nonce under the same assumptions (ML-DSA's lattice problems). Earned responses on a menu come with [a proof for such a nonce](../../proofs/rime-earned-nearer.md#a-shaped-nonce), under premises about draws and programs, and this proof does not apply to stock pieces. At ML-DSA-65, shaping makes $`\ln M`$ smaller when three or more signers take part. For two signers the improvement is slight. Shaping has downsides: commitments must identify the signer set, leaked nonces reveal the share, fully when their corrections leak too (those of 18 states at 5 of 5) and in direction, over millions of nonces, when they do not,<sup>[measured](../../code/calc/security/attacks-rime-shaped-leaks.py)</sup> and shaping is incompatible with variants that open nonces. The idea stems from [the gap to the lower bound](../../proofs/lower-bounds/reject-gap.md); [a joint test splits its gain](../test-hidden/glaze-shaped.md) among the signers.

*Steering by a reduced basis* adds to the nonce an offset that centres a whole row of the commitment $`\mathbf{w}`$. The offset comes from [Babai's nearest plane](https://doi.org/10.1007/BF02579403) on a basis computed once, much like the scalar decomposition of [Gallant, Lambert and Vanstone](https://www.iacr.org/archive/crypto2001/21390189.pdf). Steering falls outside the proofs for Rime's parameter sets, and [Rime under two counts](rime-capped-levers.md#centring-one-row-before-the-top-bits-open) works it out in detail. Fixing the basis in advance is essential: a variant that declares it only after $`\mathbf{w}`$ is opened [can be forged in about 2<sup>114</sup> hash calls](../test-hidden/fewer-attempts.md#centring-one-row-of-the-commitment).<sup>sketch</sup>

A *noisy tree sharing* starts from [the Vandermonde tree](../../proofs/lower-bounds/short-shares.md#7-published-sharings-against-the-bounds), in which the signers' rows, one row apiece, sum to the key and a party holds $`O\big(\binom{T-1+\lceil\log_2N\rceil}{T-1}\big)`$ rows. $`T`$ dealers deal it uniformly modulo $`q`$. Each party publishes its rows with Gaussian noise added, and all parties subtract this estimate to make the rows short. All images are committed before any is opened, and each holder checks its rows. However the $`T - 1`$ corrupt parties are chosen, some direction of the tree moves the key but none of their rows. An honest dealer contributes uniformly along that direction, so conditioned on everything else the noise leaves the key a discrete Gaussian with a known centre.<sup>sketch</sup> This sharing has neither a parameter set nor a bound. We conjecture that it inherits the proof for [open Rime](rime-cheaters.md), under MLWE with different parameters. False values can direct the key check, as they can with [published estimates](../../proofs/aimed-check-riding-openings.md#1-published-estimates-aim-the-key-check).

## Related pages

- [Estimates held by groups and a ramp key](rime-wider.md) reach 25 or more parties for up to five signers on the four specified parameter sets,<sup>[proof](../../proofs/rime-wider-groups.md#2-the-theorem)</sup> and 25 parties when fewer than half of the signers are corrupt.
- [Earned responses](rime-earned.md) reach any 17 of 25 with 16 corrupt. They rely on MLWE at other parameters and sign for ML-DSA-87's verifier with the narrower key, with security estimated at ML-DSA-65's level. Their key lifetime is bounded, with a proof covering $`2^{44}`$ attempts per party.
- [Other approaches beyond a handful of signers](stretching-local-rejection.md) improved constants or failed.
- Assuming an honest majority, [packed responses, a grid and second listings](packed-responses.md) shorten a signer's two long messages.

## Limitations

A spoiler (a party that falsely clears its accept bits or sends a false response) causes the session to fail, as shown by runs on parameter sets 1 and 2.<sup>[measured](../../code/calc/security/attacks-rime-spoilers.py)</sup> With accept bits first at 3 of 5, none of 24 sessions signs under bits falsely cleared at honest rates or under false responses, versus 22 of 24 without a spoiler. No test identifies a party. A falsely set bit does no harm if a true response follows, in which case 24 of 24 sessions sign.<sup>[measured](../../code/calc/security/attacks-rime-accept-bits.py)</sup> [The cheater is not identified](rime-cheaters.md). The coordinator can pick a random signer set in each session, yet the number of sessions per signature grows with the number of spoilers and with the group size.

The public data grows with the number of pieces, from 82 kB at 3 of 5 to 1.0 MB at 7 of 10,<sup>[computed](../../code/calc/rime/sizes.py)</sup> and each party's [acknowledgement of the key](rime-keys.md#key-generation) contributes further.

## Credits

Rime's local test is of the same form as Mithril's, whose balanced partition is the baseline improved on by the even split. Like [*Pebble*](https://silencelaboratories.com/papers/pebble-normal-threshold-ml-dsa.pdf), Rime with share estimates uses Gaussian nonces under the unmodified verifier. The noisy tree sharing is related to the short sharings with public partial keys of [del Pino et al., 2025](https://eprint.iacr.org/2025/871). For the shortest linear sharing, further credits appear in [the proofs of the variants](../../proofs/rime-variants.md); for the shaped nonce, in [the gap to the lower bound](../../proofs/lower-bounds/reject-gap.md).

## Files

[Specification](../../specs/rime-variants.md), [proofs](../../proofs/rime-variants.md), [parameter search](../../code/calc/rime/), [code](../../code/rime/).
