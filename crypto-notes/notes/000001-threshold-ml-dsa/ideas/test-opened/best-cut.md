# Gyre with a secret choice of rounding boundaries

Building on [the wrapped response](wrapped-response.md), what follows sketches a modification of Gyre in which the rounding of the commitment makes a secret choice among public patterns of rounding boundaries. The modification lets Gyre's public test pass roughly a quarter more often.

## Where Gyre loses attempts

Gyre rounds the commitment in secret before the message is known, and after the challenge it tests the rounding in public. Each of the 1,536 coefficients of $`\mathbf{w}`$ falls into one of 16 cells. Later the parties open the value shifted by $`c\mathbf{s}_2`$ and accept only if every likely key places it in the same cell. Consequently an attempt fails whenever some coefficient lies near a *cut*, that is, a boundary between two cells. This strip is the design's largest loss, with roughly two of every three attempts failing there: at a margin $`\beta = 196`$ the test passes with probability $`(1 - 32\beta/q)^{1536} \approx 0.32`$.

## Rounder cells and a smaller margin

Taken over all coefficients, a cell is a cube in 1,536 dimensions, with the test removing a strip from each of its faces. Tilings whose cells are rounder than the cube exist, and they have less surface to lose. The known tilings of this kind require thousands of secret trials or a secret sort ([the count](../../proofs/lower-bounds/plain-nonce.md#8-other-tiles-than-the-cube)), which makes them expensive. A margin below $`\beta`$ is a cheaper step. Narrowing the strip from $`\beta = 196`$ to 173 accepts a wrong cell in one attempt out of $`2^{100}`$, and at this width the test on $`\mathbf{w}`$ passes with probability 0.36 ([computed](../../code/calc/gyre/best-cut.py)). This margin is where the construction below begins.

## Two cuts per coefficient

The rounding has room for a choice, for two reasons. First, any rule may select the cell, provided it reads only the value modulo $`q`$ and public data. The circuit that rounds $`\mathbf{w}`$ in secret has secret digits, four random bits per coefficient, which make $`\mathbf{w}_1`$ uniform under any such rule once MLWE has replaced the masks' sample by a uniform vector. Second, the hints tolerate a cut lying several thousand away from the verifier's. Since they already absorb $`c\mathbf{t}_0`$, of standard deviation 16,500, an offset of 4,000 changes little: the mean stays below 40 hints, of 55 allowed ([the model](../../code/calc/gyre/best-cut-model.py)).

Accordingly, each coefficient is given two cuts, 8,192 apart, one on either side of the verifier's. A fixed public set holds $`M`$ *patterns*, each selecting one of the two cuts for every coefficient. Any value near a selected cut incurs a penalty that falls off linearly with distance; a pattern's *score* is the sum of its penalties. The circuit picks the pattern with the lowest score, a choice that tends to keep every value away from that pattern's cuts (Figure 1).

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/gyre-best-cut-dark.svg">
  <img src="../../figures/gyre-best-cut.svg" width="640" alt="Four coefficients near the edge of a cell, one per row, each with two possible cuts. Pattern A picks a cut that lies on a value and fails. Pattern B picks cuts far from all values, has the lower score, and passes.">
</picture>

**Figure 1.** Around the verifier's boundary (dashed), every coefficient has two possible cuts; a value lying in the strip around a selected cut makes the test fail. The drawing, not to scale, shows four of the few dozen coefficients that lie near a boundary.

Computing the scores is inexpensive. Every coefficient carries two penalties, one per cut, of which a pattern counts one. Hence a score equals a term shared by all patterns plus the differences of the two penalties, summed over the public set of coefficients where the pattern selects the second cut. After these differences are computed once, every score is a linear combination of them, which costs nothing. The lowest-scoring pattern is found by a tournament of $`M - 1`$ secret comparisons and is never opened.

## Recovering the selected pattern in public

The public test cannot run without knowing which cuts were selected. To that end, after the challenge everyone recomputes the scores from the opened values, which differ by $`c\mathbf{s}_2`$. This brings a new failure mode: in a near tie, the public scores could single out a different pattern from the secret ones.

A score is the sum of a few dozen terms, each with a width in the thousands. The shift nudges each term slightly up or down, and the score as a whole is displaced by an amount that grows only with the square root of how many terms there are. That amount is a linear form in $`\mathbf{s}_2`$ whose weights are public, and a tail bound caps the probability that it exceeds the gap between two scores. The test accepts if the selected pattern has clear cuts and the total of these bounds over all other patterns is at most $`2^{-101}`$. From 32 to 256 patterns, this step rejects 17 to 23% of the attempts whose cuts are clear ([the model](../../code/calc/gyre/best-cut-model.py)).

## Security argument

The argument here is a sketch. It runs parallel to the one for an unfiltered variant of Gyre's circuit, which lets through low bits that a standard signer would refuse. With masks on 32 and 128 values, Lean bounds forgery on that variant by key-only forgery and two MLWE terms for each attempt at these widths.<sup>[Lean](../../lean/Gyre/Unfiltered/NoMessage/All.lean "Gyre.Unfiltered.NoMessage.unforgeable")</sup> With displaced cuts, accepted low bits can end up outside the range that a standard signer (FIPS 204 exactly as specified) accepts. This prevents a proof from calling the standard signer, and the proof has to program $`H`$ instead. The proof of ordinary unforgeability under one key would end up at a forger that has obtained no signature of standard ML-DSA-65. It would accumulate three MLWE terms for each attempt for the two masks that hide the rejected attempts. That forger is given all of $`\mathbf{t}`$, and a random oracle outputs the matrix. The gates of a comparison are trusted, as is the program of the public test. The bound would hold under static corruption, with the MPC mechanism modelled as ideal, and with an added error near $`2^{-100}`$ per attempt in the mean over keys.

More requirements fall on the mechanism that evaluates the circuit. First, it must check the openings of the comparisons, and every product behind the penalties, the scores and the tournament, before the message. Without that check, a false value can select the second-best pattern or a wrong cut and so leak information on the key, and nothing visibly fails. Second, it must never reveal any score: each would give a linear equation in the key. The outcomes of the comparisons and the secret winner stay hidden as well, also when blame is assigned and on rejected attempts. Every comparison and every new product takes a fresh mask that never opens, since one mask shared by several of them gives such equations too. After the challenge each party finds the pattern and the verdict itself, from checked openings, and no message names a pattern or a cut. This test does not count hints, so whoever forms the signature counts them and gives it out only if the standard verifier accepts it. The patterns and the margin are fixed before key generation and stored with the share. Each party expands them itself, takes none from a request, and confirms at the start of a batch that the others hold the same ones, since a party led to other patterns exposes a sum of penalties or reaches a verdict of its own.

## Cost

Going to more patterns means fewer attempts but more rounds before the message (Table 1).

| | test on $`\mathbf{w}`$ passes | attempts that sign | shared values per signature | rounds before the message |
|-|-|-|-|-|
| Gyre's stock form | | 0.185 | 740,000 | 10 |
| one cut, margin 173 | 0.36 | 0.235 | 510,400 | 9 |
| 8 patterns | 0.43 | 0.277 | 469,200 | 21 |
| 64 patterns | 0.45 | 0.296 | 448,600 | 33 |

**Table 1.** Pass rates are simulated at full size, and costs are computed from them by [a model](../../code/calc/gyre/best-cut-model.py); [a simulation of the rule at full size](../../code/calc/gyre/best-cut.py) reproduces these rates within 0.007. The change from the first row to the second is due to the margin, a coarser cut and the programmed hash, not to the tournament.

Going from one cut to 64 patterns reduces the number of attempts by [a factor 1.26](../../code/calc/gyre/best-cut-model.py). It reduces the rounds and bytes after the message by only about 1.2, because part of that traffic does not change with the number of attempts. In the same model, the shared values for a signature, meaning the work before the message, go down by 12%. In the variant that reuses unopened nonces they go down by 8% (a case the sketch above leaves aside: no party can confirm by itself that a response stayed closed, and for that reason a nonce is reused only after [each signer has declared](gyre-helped.md#costs) that it withheld its share, and reuse without such declarations betrays the key). Batching amortises the added rounds. The test on $`\mathbf{z}`$ does not benefit, its window being already as wide as the verifier's bound. In sum, relative to one cut the tournament saves about a fifth of the attempts. In exchange it lengthens the stretch before the message by two dozen or so rounds and subjects the mechanism to the requirements above.

## Related work

In radio communication, the same idea is known as [selected mapping](../../references.md#slm) with blind detection. [Hoza and Klivans, 2018](https://arxiv.org/abs/1611.00783) shift a rounding so as to hold all coordinates at a distance from any cut. [The file on the nonce](../../proofs/lower-bounds/plain-nonce.md) credits the rounder tilings, and [their count](../../proofs/lower-bounds/plain-nonce.md#8-other-tiles-than-the-cube) there gives the other way to narrow the strip.
