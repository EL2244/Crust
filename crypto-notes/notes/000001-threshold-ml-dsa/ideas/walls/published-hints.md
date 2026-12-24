# Published hint problems and the bound for local nonces

The question taken up on this page is whether published variants of MLWE with hints on the secret allow a cheaper security proof for threshold ML-DSA with local nonces. In such designs each signer draws a nonce piece locally and tests the response it computed before releasing it. Rime is one such design. This is an extension of [the bound for local nonces](local-nonces.md). At $`T = 17`$, the usual proofs for such designs need at least 60,940 attempts per signature, but [the known attacks](local-nonces.md#gap-between-proof-and-attack) force only two or so. No published hint problem classified here closes this gap. The most effective, Hint-MLWE, brings the bound down no further than 32,880 attempts. Limiting the number of signatures lowers both figures but leaves the gap in place.

## Setting

An *attempt* is the pairing of a nonce with a challenge. A signature runs through attempts until every test passes.

In the usual proof, *key-independent simulation* supplies the accepted responses and draws them from a fixed distribution in which the signer's key part plays no role. At $`T = 17`$, [such proofs](local-nonces.md) cannot get by with fewer than 60,940 attempts. The known attacks succeed only against designs taking fewer than 1.6 to 2.5 attempts. The gap is the stretch between these two figures.

A proof that avoids key-independent simulation could close it. There the accepted responses are key-dependent, and the hardness of MLWE must survive the adversary having seen them. The natural place to look for this last step is a published problem in which MLWE is hard even to an adversary who sees some *hints* about the secret. In this sense a hint is side information on the key, a noisy linear equation say. It is not the hint inside a signature.

The most useful problems in this classification are *splits*, Hint-MLWE among them. A split writes the key as a hard Gaussian part, which the responses never depend on, plus a remainder, which they may depend on. Splits more or less halve the bound.

The bound is a statement about proofs for schemes with:

- exactly $`T`$ signers, of whom $`T - 1`$ are corrupt;
- an opened commitment;
- local Gaussian nonce pieces, independent of the key, at the [reference widths](../../terms.md#reference-widths), deviations of 124,000 and 24,500 for the nonce's two parts, fixed in [local nonces](local-nonces.md);
- mutually independent hard key parts;
- one challenge for each nonce;
- no checks on inputs.

The proof is allowed an error of $`1/Q`$ for each accepted response. It considers a fixed number $`Q/p`$ of attempts under one key. At pass rate $`p`$, about $`Q`$ of them are accepted, so $`Q`$ is in effect the number of signatures the key makes.

With $`T = 17`$ and $`Q = 2^{64}`$, a proof that splits the key the way Hint-MLWE does cannot go below 32,880 attempts per signature. For key-independent proofs on Gaussian key parts the figure is 60,940. At $`Q = 2^{40}`$ the two figures are 834 and 2,359.

The result is a lower bound on classes of proofs, and no scheme is broken by it. The lemmas come with proofs. The bound has a proof for exact splits, whose hard part is exactly independent of the remainder and the whole view taken together. That proof works in the continuous Gaussian model, where values are real numbers instead of integers. A companion theorem in [the proof of the reject gap](../../proofs/lower-bounds/reject-gap.md#2-proofs-that-price-the-leak) underpins it. The other families are backed by published statements, and the counts are [computed](../../code/calc/bounds/published-hints.py).

## Reduction to one decision problem

A simulator is allowed to read $`\mathbf{t}`$, the public vector of the ML-DSA key. MLWE justifies replacing $`\mathbf{t}`$ with a uniform vector, after which the simulator's output does not depend on the key. Hence, as long as this MLWE instance is hard, a proof by indistinguishable simulation holds if and only if one decision problem is hard: the key's MLWE sample paired with the honest accepted responses must be indistinguishable from a uniform vector paired with simulated responses.<sup>proof</sup> The hints in this problem are the responses. The analysis depends on how close the simulator is to the real signer.

- *Statistical closeness.* When the simulator is statistically close to the real signer, MLWE resolves the problem with no further assumption. For local tests on equal pieces and real Gaussian key parts, the bound in [the proof of the reject gap](../../proofs/lower-bounds/reject-gap.md) says that a simulator stateless across attempts needs 900 to 30,000 attempts at $`T = 17`$, under a further premise whose cost the bound leaves out. We know of no simulator of this type that gains anything.
- *Computational closeness only.* When the simulator is only computationally close, the proof must assume something about the hints, and a published problem helps only if it captures them. The rest of the page treats this case.

## Published hint problems

The published hint problems classified here belong to four families. [Scope](#scope) names problems that the classification does not cover.

- **Splits that isolate a Gaussian part.** Hint-MLWE ([Kim, Lee, Seo and Song, 2023](https://eprint.iacr.org/2023/623)) and Leaky LWE divide the key into a hard Gaussian part and a remainder that the responses are allowed to depend on, the hard part being independent of the remainder and all hints taken together. [The companion theorem](../../proofs/lower-bounds/reject-gap.md#2-proofs-that-price-the-leak) bounds the attempts for any split of this type whose hard part has independent coefficients, with all coefficients of a given polynomial sharing one width. If the hard part is to be independent, the total information that the responses carry about the key is confined to a fixed budget. That budget is spread over the responses and, in each one, has the effect of a larger error.<sup>proof</sup> Even so, the bound at $`T = 17`$ is at least 32,880 attempts, and 55,700 if the key parts are Gaussian, as the secret of Hint-MLWE is.
- **Sufficiently entropic secrets.** Reductions in this family start from a source problem and arrive at MLWE with entropic, leaky or short secrets. For a source problem similar to ML-DSA-65's, the ones in [the table of Proposition 4](../../proofs/lower-bounds/published-hints.md#3-the-argument-in-steps) require more entropy, by a wide margin, than a key part has. Most of them need in the region of $`\log_2 q = 23`$ bits per dimension of the source problem, and two need 13 or thereabouts (12.7 to 13.5, after setting to 1 a constant that one paper leaves open); a key part has 3.2 to 4.0 bits of min-entropy in each coefficient. By a rough count, the condition of one further reduction is satisfied only if the source's error has a deviation below 0.1. Hence, at ML-DSA-65's sizes, these reductions start from a problem of far lower rank or far smaller error, or do not apply, even before any leakage is taken into account. The reduction to the normal form, where the secret has the same distribution as the error, preserves the rank of the problem and makes no allowance for leakage.<sup>[computed](../../code/calc/bounds/published-hints.py)</sup>
- **Small sets of exact hints.** Extended MLWE provides the adversary with one sign per secret, and the exact-hint variants with a handful of linear values. They accommodate one response, or a few, under each key, if every response is matched to a different hint.
- **Leakage of a few bits.** Simulating a leak of $`l`$ bits from $`\mathbf{t}`$ is possible, but for distinguishing advantage $`\epsilon`$ the simulator has size about $`2^l/\epsilon^2`$, far beyond any efficient proof at this security level.

The first family is the only one that applies to a long-lived key.

## Comparison with key-independent proofs and attacks

The table shows the bounds for splits lying between the key-independent bound and the attacks. All rows count the attempts made for one signature, and the attack row lists the counts under which a design falls to the known attacks.

| Attempts for one signature, at least | $`T = 9`$ | 13 | 17 |
|-|-|-|-|
| key-independent proof | 66.9 | 1,536 | 60,940 |
| a split, any distribution of the rest of the key | 52.5 | 1,015 | 32,880 |
| a split, Gaussian key parts | 64.5 | 1,447 | 55,700 |
| known attacks | 1.2 to 1.4 | 1.4 to 1.8 | 1.6 to 2.5 |

The values come from [reject-gap-priced](../../code/calc/bounds/reject-gap-priced.py), [reject-gap-charged](../../code/calc/bounds/reject-gap-charged.py) and [reject-gap-moments](../../code/calc/bounds/reject-gap-moments.py) at $`Q = 2^{64}`$. They are rounded to the nearest digit shown, apart from 55,700, which is rounded down. All rows take a key part to be hard on heuristic grounds, the first row assumes Gaussian key parts, and the last row is [an attack estimate](../../proofs/lower-bounds/reject.md#6-the-attack-side), wholly heuristic.

At $`Q = 2^{64}`$ the bound for exact splits is lower than the key-independent bound by a factor of 1.85. For approximate splits, which hold only up to a statistical error, a sketch brings the count down to about 31,070 attempts at a divergence of 1 on the whole view, a factor of 2 or so.<sup>[sketch](../../proofs/lower-bounds/published-hints.md#3-the-argument-in-steps); count [computed](../../code/calc/bounds/published-hints.py)</sup> Both figures are lower bounds, and no known test reaches either of them.

The factor is also sensitive to how the proof treats its error. For an error counted as a Rényi budget, the largest budget worth having is 133 nats, or 192 bits: a proof at 192 bits that spends more proves nothing. That budget brings the key-independent and split counts at $`T = 17`$ down to 25,850 and 22,600.<sup>[computed](../../code/calc/bounds/published-hints.py)</sup>

An attempt is at least 750 bytes long for a signer whose fresh pieces have deviations of 330 or more on the first block and do not read $`\mathbf{A}`$, and whose messages fix the high bits of the exact image. Outside this bound are signers that open last and openings rounded to a grid.<sup>[proof](../../proofs/lower-bounds/reject-counts.md#2-the-bytes-of-an-attempt)</sup> At that rate the 32,880 attempts of a split at $`T = 17`$ make 24.7 MB per signer at the reference widths. Taking the best first width, the count comes out at [about 4.7 MB](../../proofs/lower-bounds/reject-counts.md#2-the-bytes-of-an-attempt), or 2.5 MB with both widths free and no steering, if a premise about the verifier's hints holds.

Designs that break one of the hypotheses above approach these sizes or go below them. [Unaided Moulin](../test-hidden/moulin-unaided.md) puts a joint nonce term in place of local nonce pieces and sends 3.43 MB at 17 of 25 ([measured](../../benchmarks/README.md#signing-17-of-25), scaled to the design's pass rate). [Glaze](../test-hidden/glaze.md) swaps unchecked inputs for checked ones and sends 165 kB at 7 of 10 (166 kB [measured](../../benchmarks/designs/glaze.md#bytes-later-t7-n10-f6-bits192-coins-engine-key-groups-stock4-pool16380), run on a dealt key) and 687 kB at 16 of 16 by its cost model.<sup>[computed](../../code/calc/variants/glaze_costs.py)</sup>

## Defects along the shift

One approach lies outside the four families. A response is the nonce piece plus a *shift*, the product of the challenge and the key part. The direction of the shift is unknown to the adversary.

The standard local test makes accepted responses exactly Gaussian. A cheaper test leaves a *defect*: the responses it accepts are not exactly Gaussian. A test that looks only at the projection of its response on the shift accepts responses that are Gaussian in all other directions, with the defect confined to the direction of the shift. A published problem might cover a defect hidden along an unknown direction. Two shapes of defect matter here.

**Periodic patterns.** The problems of this kind that we know with reductions from lattice problems, [continuous LWE](https://arxiv.org/abs/2005.09595) among them, involve many responses under a common secret and multiply a Gaussian by periodic patterns. Adding a small amount of noise smooths such a pattern out and hardly shortens the shift. This keeps a test aimed at a periodic pattern almost as costly as the standard test: at least 81,100 attempts at $`T = 17`$ as opposed to 83,700, for periods up to a tenth of a deviation along one direction (79,200 along up to 2,816 orthogonal directions), one length of the shift, the error taken at each key and challenge, and a Gaussian factor as wide as the piece.<sup>[proof](../../proofs/lower-bounds/hidden-directions.md#2-periodic-patterns); [Lean](../../lean/LowerBounds/Reject/Hidden/Main.lean "mixtures, attempts17") for the bound, with 60,000 as its count; the figures [computed](../../code/calc/bounds/hidden-directions.py)</sup>

**Matched moments.** Alternatively, a test can match only the first moments of the Gaussian along the shift. As its acceptance probability depends on the length of the shift, the test looks that probability up in a table of lengths up to the longest shift of any admitted challenge. At $`T = 17`$ the count is 670 attempts with 12 moments and 1,300 with 14. The test falls under no published problem and needs an assumption for which no reduction is known (rung 4b in [the ranking of assumptions](../ground/assumptions.md)).<sup>[sketch](../../proofs/lower-bounds/hidden-directions.md#3-matched-moments)</sup>

At these counts that assumption does not hold. Spectral methods in the literature read off the moments of many such responses, and with $`2^{64}`$ of them they recover the key part, using work below $`2^{128}`$ at 12 moments and below $`2^{192}`$ at 14.<sup>[estimated](../../proofs/lower-bounds/hidden-directions.md#3-matched-moments)</sup>

A signer's commitment opens before the others have announced whether they accept, so the assumption must also cover every response that the signer accepts in the attempts behind $`2^{64}`$ signatures, also where another signer rejects: about $`2^{75}`$ at $`T = 17`$ for 16 and 18 moments. That many responses let the same methods read 16 and 18 moments at $`T = 17`$ too. Even at 16 to 20 moments the test takes 2,400 to 7,700 attempts, and according to [a model of a session](../../code/calc/bounds/hidden-directions-test.py) it sends more than Glaze from about ten signers on. At 20 moments, a sum taking one term from each of these accepted responses distinguishes them from Gaussian ones with advantage about $`2^{-15}`$.<sup>[estimated](../../code/calc/bounds/hidden-directions-read.py)</sup>

## A cap on signatures

The number of signatures $`Q`$ is a parameter of both the key-independent bound and the split bound, because a proof that loses only a constant factor may spend an error of $`1/Q`$ on each signature. The bounds are correspondingly smaller for a key that signs less. Capping a key at $`2^{40}`$ signatures, a signature every second for 35,000 years, divides the key-independent bound by 26 but leaves the gap open.

The table's local test is the standard test, which each signer runs on the response it computed.

| At $`T = 17`$ and $`Q = 2^{40}`$ | Attempts for one signature |
|-|-|
| a key-independent proof needs | 2,359 |
| a split needs | 834 |
| a local test takes, in an ideal form with one shift length | about 3,100 |
| a local test takes, in the form that holds for every challenge | 15,700 |

The values are [computed by a script](../../code/calc/bounds/published-hints.py), and the first two rows are lower bounds.

Here $`Q`$ is the count of responses released by an honest signer. The figures are for a protocol in which signers first declare whether they accept and open a response only after that. Dropping that round raises the key-independent bound at $`2^{40}`$ signatures to [about 15,800](../../proofs/lower-bounds/published-hints.md#8-what-a-cap-on-signatures-buys), at equal pass rates among the signers.

For a fixed set of 17 signers, local tests become affordable under lower caps, for example $`2^{20}`$ or $`2^{24}`$ signatures. Designs that work this way are [Rime under two counts](../test-split/rime-capped.md), its variant [with three optimisations](../test-split/rime-capped-levers.md) and [tests in turn on kept pieces](../test-split/kept-pieces.md#lanes).

Each restored copy of a signer spends a full allowance, so a cap needs a counter or a log as well. Refreshing the shares leaves the budget where it was, because once $`T - 1`$ signers are corrupt the honest part is the key less the known parts. For short-lived keys it is better to skip rejection entirely, as [Nilas](../test-skipped/nilas.md) does.

## Scope

- Split counts are for a fixed number of attempts. If instead a counter stops at $`Q`$ releases and each attempt uses fresh data, they are about a tenth lower.<sup>[proof](../../proofs/lower-bounds/reject-counts.md#4-a-cap-that-stops-at-q-passes)</sup>
- The split bound is a result for the continuous Gaussian model. Over the integers the splits are valid only up to a statistical error, and [Proposition 3, part 3](../../proofs/lower-bounds/published-hints.md#3-the-argument-in-steps) estimates that error in a sketch.
- The results say nothing about simulators that read $`\mathbf{t}`$ and are statistically close, nor about simulators that use the hints together with $`\mathbf{t}`$.
- Nor do they speak to these problems: one hint common to all responses, matrix hints, adaptive or error-only leakage, one-more problems, and search problems with hints, which allow proofs that keep the key.
- Designs outside the class above are beyond their reach as well. One example is [a piece shaped along the key](../../proofs/lower-bounds/reject-gap.md#1-a-piece-shaped-along-the-key-part), which passes slightly under the key-independent bound. For a wider class there is a partial result. Suppose the pieces are independent and real, have any density and read no key part, and the key parts are independent hard Gaussians with one deviation on each block. Then a key-independent proof on fresh pieces at $`T = 17`$ needs no fewer than [44,000 attempts](../../proofs/lower-bounds/any-law.md).<sup>[Lean](../../lean/LowerBounds/Reject/AnyLaw/Covariance/Main.lean), for one attempt</sup> The statement is true on messages alone if their covariances sum to at most the reference for all public data, and on unchecked inputs if fixed fractions bound each signer's share of it, seen through each challenge.

## Related work

In [Threshold Raccoon](https://eprint.iacr.org/2024/184), responses are treated as Hint-MLWE hints. The closest lower bound in print, for one signer, is that of [Devevey, Fawzi, Passelègue and Stehlé](https://eprint.iacr.org/2022/1249). Local tests on a capped key appear in a published design, [Mithril](https://eprint.iacr.org/2026/013).

## Proofs

The lemmas, the classification of published problems with the source of each, the theorem, the counts under other conventions and the tables for capped keys are in [the proof](../../proofs/lower-bounds/published-hints.md). [The proof on hidden directions](../../proofs/lower-bounds/hidden-directions.md) gives the two theorems on periodic patterns, and the test with matched moments with its assumption and a sketched claim.
