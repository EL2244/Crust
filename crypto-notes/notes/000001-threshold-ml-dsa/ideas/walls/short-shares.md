# Sharing an ML-DSA key: uniform shares and short shares

A secret share of an ML-DSA key falls into one of two cases. It hides the key and holds nothing a rejection test can use, or it is short and leaks part of the key. Both halves of that statement are proved here, the costs are stated for 17 of 25, and the questions left unresolved between the two extremes are laid out. The starting point is [local nonces](local-nonces.md), in which the nonce is made of pieces, one drawn by each signer.

In FROST, any $`T`$ of the $`N`$ parties can sign, each holding one small share. Uniform modulo the group order, a Shamir share hides the key perfectly. The rejection test of ML-DSA pulls the other way. A response may be released only after it has been tested, and the tester must hold a short quantity that depends on the key. When public data depend on the key but not on the random coefficients of the sharing, a uniform share offers the test nothing it can read. A short share has no room to wrap modulo $`q`$, and part of the key shows through it. Sharings that use short shares accept the leak and compensate with more shares, with wider shares, or with a gap between the number $`f`$ of parties that may be corrupt and the number $`T`$ that sign.

## A one-bit example

The key $`s`$ here is 0 or 1, and it is split into $`r`$ and $`s - r`$. When $`r`$ is uniform modulo 5, the second share is spread evenly over all five values for both keys, because a value pushed past one end wraps round to the other. If the modulus is large and $`r`$ is drawn from $`0, 1, 2, 3`$ instead, the second share ranges over $`-3, \dots, 0`$ or over $`-2, \dots, 1`$, depending on the key. [Short values that add up modulo <i>q</i> add up over the integers](walls.md), which rules out any wrapping, and in one case out of four the share reveals the key.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/bounds-short-shares-dark.svg">
  <img src="../../figures/bounds-short-shares.svg" width="640" alt="A key bit is split into r and the key less r. A uniform second share wraps modulo 5 and takes the same values under both keys. A short second share slides by one step with the key, and its end values show the key.">
</picture>

Figure 1. Adding the key moves the second share by one step. That step is absorbed only by a share that ranges over all residues.

## FROST's partial responses under ML-DSA

In FROST, a signer $`h`$ draws its piece $`\mathbf{y}^{(h)}`$ of the nonce, a local nonce, and publishes the commitment $`\mathbf{A}\mathbf{y}^{(h)}`$. Once the challenge $`c`$ is known, it replies with $`\mathbf{z}^{(h)} = \mathbf{y}^{(h)} + cL_h\mathbf{s}^{(h)}`$, in which $`\mathbf{s}^{(h)}`$ is its share and $`L_h`$ its Lagrange weight. Applied to ML-DSA, the same protocol goes wrong in three respects.

First, the commitment is not one-way. The matrix $`\mathbf{A}`$ has six rows and five columns, and nearly all matrices of that shape have a left inverse. Whenever $`\mathbf{A}`$ has one, linear algebra takes $`\mathbf{A}\mathbf{y}^{(h)}`$ back to $`\mathbf{y}^{(h)}`$. From there, one response to an invertible challenge is all an observer needs to find the share.<sup>[Lean](../../lean/LowerBounds/Joint/Statement/Shares.lean), [computed](../../code/calc/security/attacks-bounds-copies.py)</sup> A second nonce fixes this; see [the open commitment](../test-hidden/open-commitment.md).

Second, the share is independent of the key. Any $`T - 1`$ Shamir shares are uniform regardless of the key.<sup>[Lean](../../lean/LowerBounds/Joint/Statement/Shares.lean)</sup> If the public data depend on the key but not on the random coefficients of the sharing, a signer's share is uniform given these data, whatever the key. The signer could swap its share for a random value, and its decision whether to respond would keep exactly the same distribution. Its test is no better informed about the key than an outsider's would be. A joint test fares no better. Under a sharing of degree $`d`$, any $`d`$ shares are jointly uniform. A joint test by $`T - f`$ honest signers on shares of degree $`T - 1`$ therefore learns nothing about the key either.<sup>[Lean](../../lean/LowerBounds/Joint/Statement/Shares.lean)</sup> The key becomes visible only to a group of more than $`d`$ testers, as happens with an honest majority and shares of degree $`f`$.

Even then, local tests fail in the setting below:

- The shares have degree $`f`$.
- Each nonce goes with one challenge.
- The tests read neither the commitment value $`\mathbf{w}`$ nor the public key's vector $`\mathbf{t}`$, and a response is released only if all of them accept.
- Each tester decides from the shares it holds.
- The nonce, too, lies wholly in shares and is Gaussian.
- There is no random secret other than the nonce.

In this setting, a key-independent proof (one whose simulator never uses the key) lets hardly anything pass at error $`2^{-64}`$. That conclusion holds under three conditions. The key is a standard key, meaning one produced by the key generation of FIPS 204, run as written. The two parts of the nonce have deviations equal to the [reference widths](../../terms.md#reference-widths), 124,000 and 24,500. There are at most 85 honest testers.<sup>[proof](../../proofs/lower-bounds/share-tests.md#2-with-no-further-random-secret-degree-f-fails)</sup> If noise is shared among the parties in addition, a sketch shows that [such tests work](../test-split/windows-on-shares.md) with one corrupt party.

Third, a response on the key itself becomes visible to the other signers. A weighted share is a share multiplied by its Lagrange weight, and within a signer set the weighted shares add up to the key $`\mathbf{s}`$. By adding $`c`$ times their weighted shares to the response of signer $`h`$, the other $`T - 1`$ signers arrive at $`\mathbf{y}^{(h)} + c\mathbf{s}`$.<sup>[Lean](../../lean/LowerBounds/Joint/Statement/Shares.lean)</sup> That value is a response on all of $`\mathbf{s}`$, masked by one narrow piece of the nonce, and it has never been tested.<sup>[computed](../../code/calc/security/attacks-bounds-copies.py); [measured](../../code/experiments/leak-demo/README.md) on real messages</sup>

## Zero-sum masks

Threshold Raccoon ([del Pino et al., 2024](https://eprint.iacr.org/2024/184)) leaves the Shamir shares in place and adds masks, which in [a later form](../../references.md#krt24-static) are zero-sum: the two signers of each pair derive a common value that one adds and the other subtracts. Without the masks, an attacker can vary the signer set, gather the same share under many weights and solve for it (sections 2.2 and 2.3 of the paper). With the masks, the sum of the honest responses is all that a signing reveals.<sup>[Lean](../../lean/LowerBounds/Joint/Statement/Shares.lean) for uniform masks, [proof](../../proofs/lower-bounds/short-shares.md#why-masks-alone-give-a-key-of-short-life) for pairwise masks from fresh uniform values</sup>

That sum is still released, whether or not it would pass a test. A group of $`T - 1`$ signers knows all the masks of the one signer outside it and can strip them off that signer's response. Raccoon can do without a test: it hides the key under wide noise, with a 49-bit modulus and its own verifier. The stock verifier, the one in FIPS 204 left unaltered, accepts only narrow noise. Under narrow noise, [unrejected responses add up to the key](leaks-and-counts.md). A design must then either retire the key early and skip the test, as [Flurry](../test-skipped/flurry.md) does, or test the sum before it is released. Running that test is out of reach for any one holder of a share.

## Joint tests with local nonces

Suppose the signers keep Shamir shares and local nonce pieces and run the test jointly in MPC. As the corrupt shares carry no information about the key, the usual proof is [key-independent](../ground/proof-recipe.md): its simulator generates the coalition's view of a passing attempt without access to the key. We show that a natural class contains no such proof. The result bounds proofs and gives no attack.

Focus on two signers: the first draws the nonce piece $`x`$, the second $`y`$. In ML-DSA's response $`\mathbf{z} = \mathbf{y} + c\mathbf{s}_1`$, the challenge multiplies the key's secret vector $`\mathbf{s}_1`$, and the joint response has the same form, $`x + y + c\mathbf{s}_1`$ plus the pieces of the other signers. The coalition without the first signer contains the second and through it sees $`y`$ on every pass. The coalition without the second signer knows $`x`$ and the other pieces; it subtracts them from the response and is left with $`y + c\mathbf{s}_1`$. Both views must be independent of the key.

Compare the key $`\mathbf{s}_1`$ with a second key $`\mathbf{s}_1'`$, define $`\mathbf{v} = c(\mathbf{s}_1 - \mathbf{s}_1')`$, and record an outcome as a triple $`(x, y, \text{key})`$. The coalition holding $`x`$ sees $`x`$ and the response, and cannot distinguish $`(x, y, \mathbf{s}_1)`$ from $`(x, y + \mathbf{v}, \mathbf{s}_1')`$, whose response is identical. The coalition holding $`y`$ cannot tell $`(x, y + \mathbf{v}, \mathbf{s}_1')`$ from $`(x - \mathbf{v}, y + \mathbf{v}, \mathbf{s}_1)`$, which again have equal responses. Since the first and third triples have a common key, moving $`\mathbf{v}`$ from $`x`$ to $`y`$ does not alter how passing attempts are distributed, and the same holds for any sum of such moves.

The shifts $`\mathbf{v}`$ from all pairs of keys generate a group of moves, and for an invertible challenge this group includes all vectors modulo $`q`$. The splittings of a given sum between $`x`$ and $`y`$ then all pass equally often. A splitting passes at most as often as two independent draws produce it, and the rarest splitting is no likelier than under uniform draws. By these two facts, each sum passes at most as often as it would arise at random. The verifier's box, meaning the set of responses that the verifier accepts, contains few sums.

This rules out a key-independent proof for local nonces on a hidden key, within the class of proofs where two pieces are independent given the rest, simulators see the key only through the response, and the commitment value $`\mathbf{w}`$ is open. Under exact simulation the pass rate is at most the size of the verifier's box divided by the size of the group of moves.<sup>[Lean](../../lean/LowerBounds/Joint/Statement/KeyFree.lean)</sup> When the challenge is invertible, this ratio is below $`2^{-3838}`$. Allowing a small error leaves the conclusion standing: with the standard's key, any challenge, and an error of $`2^{-47}`$ times the pass rate in squared Hellinger distance, the pass rate stays at most $`2^{-272}`$.<sup>[computed](../../code/calc/bounds/joint.py)</sup>

The bound is [silent](../../proofs/lower-bounds/short-shares.md#8-local-pieces-under-any-test) on relative errors above about $`2^{-38}`$, and the count that serves every challenge reaches only about $`2^{-43}`$. The simulators are not allowed to read $`\mathbf{t}`$, the public key's vector, which determines the key. This page leaves open whether an efficient simulator gains by reading $`\mathbf{t}`$; for [local nonces](local-nonces.md) the question is [open in part](../../proofs/lower-bounds/reject-gap.md). The error is statistical, so a simulator that is close only under a hardness assumption lies outside the bound too. Three more ways escape it: a [jointly secret nonce](joint-nonces.md), a cap on signatures, or shares short enough that the proof may give them to the coalition. The rest of this page takes up the third.

## Further losses with short nonce pieces

The argument above does not depend on the size of the pieces. Short pieces, in addition, force a large proof error, force it against one curious party, and themselves define a sharing.

Fix a second key $`\mathbf{s}'`$. A shift by $`c(\mathbf{s} - \mathbf{s}')`$ must change the distribution of a short piece. This keeps the error of such a proof [above about 2<sup>−19</sup> per response](../../proofs/lower-bounds/local-nonce-sharing.md#2-short-pieces-the-error-is-large-at-every-pass-rate) in squared Hellinger distance. The value is for two signers passing half the time, with a standard key, $`\mathbf{w}`$ open and deviations of 124,000 and 24,500.<sup>[Lean](../../lean/LowerBounds/Joint/Statement/ShortPieces.lean), figures [computed](../../code/calc/bounds/local-nonce-sharing.py)</sup>

For pieces centred at points that do not depend on the key, the views of [single parties](../../proofs/lower-bounds/local-nonce-sharing.md#3-one-curious-party-is-enough) already force a large error, so an honest majority does not help. In the same setting, at $`T = 25`$, this error is $`2^{-26}`$ or more.<sup>[Lean](../../lean/LowerBounds/Joint/Statement/ShortPieces.lean), figures [computed](../../code/calc/bounds/local-nonce-sharing.py)</sup>

| Least error per response | $`\mathbf{w}`$ open | $`\mathbf{w}`$ hidden |
|-|-|-|
| two signers, squared Hellinger distance | about $`2^{-19}`$ | about $`2^{-24}`$ |
| 25 signers and one curious party, squared Hellinger distance | $`2^{-26}`$ | |
| 25 signers and one curious party, total variation | $`2^{-13}`$ | $`2^{-15.4}`$ |

The table's figures come from evaluating the two bounds for a standard key at pass rate one half. The entries for hidden $`\mathbf{w}`$ apply to simulators that make one draw without $`\mathbf{A}`$ or $`\mathbf{t}`$ and filter on $`\mathbf{A}\mathbf{z} - c\mathbf{t}`$ and $`\mathbf{t}`$ ([proof](../../proofs/lower-bounds/summed-pieces.md#4-key-free-proofs-with-a-hidden-commitment)).

When the pieces are independent of each other and of the challenge, a scheme that signs without a cap cannot keep parts of the key secret. In attempts that pass, a signer's piece is biased against the challenge in a fixed direction, and least squares on the pieces it drew lets the signer find that direction.<sup>[computed](../../code/calc/security/attacks-bounds-local-pieces.py)</sup> Added up, these directions give the key minus a public term. They are short next to $`q`$: a test with pass probability $`p`$ cannot tilt the pieces by more than $`\ln(1/p)`$ in relative entropy.<sup>[proof](../../proofs/lower-bounds/local-nonce-sharing.md#4-the-pieces-define-a-short-sharing); [Lean](../../lean/LowerBounds/Joint/Statement/Induced.lean) for their length and sum</sup>

The upshot is that, on an uncapped key, local pieces induce a short sharing, no matter which sharing the design stores, so long as the parts its test reads do not change. A signer ends up with one such part for each signer set. The section on short sharings below covers this induced sharing, but the later bounds on whole pieces and on one share per party do not.

The tests written into the standard go further. Suppose the nonce is a sum of pieces known to their makers, drawn afresh and independently of the challenge and the key. Its coefficients are to be independent and identically distributed within a polynomial, symmetric and unimodal about a centre within 50 of 0, and on a pass no coefficient may take any particular value with probability above 1/16. Take $`\mathbf{t}_0`$, the part of the key's vector that the public key drops, to be known, and model the matrix and the challenges as random oracles. For an observer or for one of the makers of the pieces, the standard's tests then narrow each polynomial of $`\mathbf{s}_1`$ down to a list of 512 candidates with probability at least one half:<sup>[proof](../../proofs/lower-bounds/summed-pieces.md#2-the-theorem); counts [computed](../../code/calc/bounds/summed-pieces.py)</sup>

- within $`2^{43}`$ passes, for three keys out of four, if the ranges of the pieces sum to at most the standard's;
- in at most $`2^{46}`$ passes, for three keys out of five, with up to 25 independent pieces of size at most $`2^{20}`$ that are identically distributed or log-concave, if the nonce has deviation at most $`\gamma_1/\sqrt{3}`$ (the standard bounds its coefficients by $`\gamma_1`$) and a coefficient passes with probability at least 0.9;
- in $`2^{40}`$ passes or fewer, for an observer, on three keys out of four, if the nonce is peaked, as is any Gaussian with deviation at most $`\gamma_1/3`$.

Some makers need far fewer passes. With one maker drawing its piece from a wide range next to another maker's narrow one, the maker of the wide piece read half of the polynomials after 40 or so passes, and after 1,280 signed with its recovered $`\mathbf{s}_1`$, on all 8 keys.<sup>[measured](../../code/calc/security/attacks-bounds-local-pieces.py) at full size, with ideal joint tests</sup>

## Leakage of short sharings

In a short sharing, the shares and the reconstruction weights are all short. A signer set can be divided into two parts that may each be corrupt, which requires $`T \le 2f`$, and the sum of a part's weighted shares is that part's contribution.

The two contributions add up to the key with no wrap. This forces their means, taken together, to move by one whenever the key moves by one. A contribution spread over a width $`W`$ whose mean moves by $`d`$ reveals the key with advantage $`d/W`$, using a test whose acceptance probability increases along the range. Figure 1 attains the bound, with a width of 4 and an advantage of one in four.<sup>[Lean](../../lean/LowerBounds/Joint/Statement/Shares.lean)</sup>

Variance obeys an analogous bound. If neither part can predict the key well enough to remove more than a fraction $`\varepsilon`$ of its variance, the two contributions have deviations whose sum is at least $`1/\sqrt{\varepsilon}`$ times the deviation of the key.<sup>[Lean](../../lean/LowerBounds/Joint/Statement/Shares.lean)</sup> These bounds rule out privacy in Shamir's sense for any short sharing. The proof for such a sharing concedes part of the key to the coalition and proves that the remainder is a hard MLWE secret. The loss is in width. A signer's rejection must hide everything that signer contributes, even though only the remainder protects the key.

## Sharing by whole pieces

The simplest remainder is a whole piece. The key here is a sum of pieces, and each piece is known in full to its holders and to no one else. For 2 of 3, each party must lack some piece, and any two parties must jointly hold them all. This leaves each piece missing from at most one party and calls for three pieces.

For any threshold, at most $`T - 1`$ parties may lack a given piece. A coalition of $`f`$ parties lacks the piece only if all its members are among those parties, and no piece can be lacked by more than $`\binom{T-1}{f}`$ coalitions. As every coalition needs a piece that it lacks, at least $`\binom{N}{f}/\binom{T-1}{f}`$ pieces are required. If all but one signer may be corrupt, the bound becomes $`\binom{N}{T-1}`$.<sup>[Lean](../../lean/LowerBounds/Joint/Statement/Shares.lean)</sup> The count is Theorem 1 of [Micali and Sidney, 1995](../../references.md#ms95). [Replicated sharing](../test-split/rime.md), from [Ito, Saito and Nishizeki](https://doi.org/10.1007/BF02620229), achieves it at $`f = T - 1`$. A gap between $`f`$ and $`T`$ lowers the count. For 17 of 25 with 8 corrupt, 880 pieces suffice.<sup>[computed](../../code/calc/bounds/joint.py)</sup>

## One share per party

Each party holds one share, and real or complex weights reconstruct the key. In the approach of [Dibert and Csirmaz, 2014](https://eprint.iacr.org/2012/411), the key and the shares are vectors whose squared length is their variance, and uncorrelated values correspond to perpendicular vectors.

For 2 of 3, the key together with one share determines the other shares, which puts all of them in one plane. No three lines in a plane are pairwise perpendicular, and at best each pair is 60 degrees apart. A share predicts a quarter of the variance of another, this being the squared cosine of that angle. The coalition is then short of three quarters of what the last signer contributes. That signer has to mask everything it contributes, $`4/3`$ times as much as the part that stays hidden. The ratio of the variance a signer must mask to the variance that stays hidden from the coalition is that signer's variance factor.

For $`N`$ shares in $`T`$ dimensions, the variance factor of some signer is no smaller than $`T(N-T+1)/N`$.<sup>[Lean](../../lean/LowerBounds/Joint/Statement/Shares.lean)</sup> The value at 17 of 25 is 6.1, and a packing argument raises it there to 8.5 for complex weights and 34 for real ones.<sup>[proof](../../proofs/lower-bounds/short-shares.md#5-one-share-each), [computed](../../code/calc/terms/short_shares.py)</sup> The shift this signer must hide scales up by the square root of the factor, and under local tests [attempts grow exponentially in the shift](local-nonces.md), an attempt being one nonce meeting one challenge.

This bound concerns scalar weights. A weight from the ring acts on each embedding of the ring separately, and the factor summed over the embeddings may be lower. With slack, meaning weights that reconstruct a multiple of the key, one choice of weights gets to 1.27 at 2 of 3.<sup>[computed](../../proofs/lower-bounds/short-shares.md)</sup>

## Slack over the ring

Over the ring, a short sharing leaks unless it has slack. Nothing wraps in a short sharing, so it reconstructs the key over the integers, with weights in $`\mathbb{Z}[X]/(X^{256}+1)`$. Sending $`X`$ to 1 and reducing modulo 2 maps it to a sharing over the field of two elements. In the 2-of-3 case the key and the three shares are now vectors in a plane. Each pair of shares must span the plane, and no share may coincide with the key, so the four vectors are nonzero and distinct. Over that field, however, a plane has just three nonzero vectors.

It follows that, for $`1 \lt T \lt N`$, a linear sharing with one share for each party, in which $`T - 1`$ shares leave every key possible, must have slack: when each set of $`T`$ shares reconstructs the same multiple of the key, $`1 - X`$ divides its multiplier.<sup>[Lean](../../lean/LowerBounds/Joint/Statement/Shares.lean)</sup> The shares $`s + r`$, $`s - r`$ and $`r`$ illustrate this. Each pair containing $`r`$ reconstructs $`s`$ itself, whereas the pair $`s + r`$, $`s - r`$ reconstructs no more than $`2s`$. The multiple common to every pair is therefore $`2s`$, and $`2 = 1 - X^{256}`$.

The multiplier can be 1 once that condition is dropped, but then the sharing leaks. The shares $`r`$, $`s + r`$ and $`s + (1 - X)r`$ reconstruct $`s`$ itself, and the holder of the third share knows $`s`$ modulo $`1 - X`$, that is, one bit of each polynomial. In the case of Shamir's points, [Albrecht and Lai, 2021](https://eprint.iacr.org/2021/202) show that, starting at five parties, the multiplier must have a higher power of $`1 - X`$ as a factor (Proposition 12 and Lemma 2). Their point sets give a short multiplier (Theorem 1), but the weights and shares grow.

## Known sharings and bounds

Known sharings run between two extremes.

At one end is Shamir sharing at roots of unity, which puts the parties on a circle, like the subtractive sets of Albrecht and Lai (section 3.1 of their paper). It gives each party one share and holds back the growth of the Lagrange weights. Even so, the weights grow exponentially when $`T`$ and $`N - T`$ both rise in proportion to $`N`$. The roots of unity in ML-DSA's ring all have order $`2^i`$, and at the points that ring provides the variance factor is even larger.

At the other end is replicated sharing whose pieces take values [correlated with one another](../test-split/rime-shorter.md). It has the shortest shares, averaged over signers, of any linear Gaussian sharing that reconstructs the key exactly. Either a dealer draws the pieces, or many public noisy sums do so in the dealer's place.<sup>Lean for [the bound](../../lean/LowerBounds/Looks/Main.lean) and [a sharing that attains it](../../lean/LowerBounds/Looks/Least/Main.lean); [proof](../../proofs/rime-variants.md#91-the-shortest-linear-sharing) for replicated pieces</sup> The table sets both against the bounds.

| | 3 of 5 | 17 of 25 | Kind |
|-|-|-|-|
| whole pieces, in all, $`\binom{N}{T-1}`$ | 10 | 2,042,975 | bound, met by replicated sharing |
| whole pieces, per party, $`\binom{N-1}{T-1}`$ | 6 | 735,471 | bound, met by replicated sharing |
| one share each, scalar weights, variance factor at least | 1.8 (real weights 1.9) | 8.5 (real weights 34) | bound, [computed](../../code/calc/terms/short_shares.py) |
| Shamir at the $`N`$-th roots of unity, independent coefficients of one variance, factor at least | $`2^{1.9}`$ | $`2^{27.9}`$ | [computed](../../code/calc/bounds/joint.py) |
| correlated replicated pieces, factor | 1.36 | 2.21 | least mean factor ([computed](../../code/calc/bounds/local-nonce-sharing.py)), [below 4 at any size](../../proofs/rime-variants.md#91-the-shortest-linear-sharing) |

One signer is honest and the rest are corrupt ($`f = T - 1`$). Each factor is the ratio of the variance that a signer must mask to the variance left hidden. The last row gives the average over signers, and the two rows before it give the worst signer.

A joint test under zero-sum masks also bears part of this factor. At 17 of 25 and error $`2^{-64}`$, a key-independent proof against all coalitions of 16 needs 27 attempts or more at some set of signers; with 17 of 17 signers holding one independent part each, the figure is 15.<sup>Lean ([27](../../lean/LowerBounds/Reject/Masked/Counts/Main.lean), [15](../../lean/LowerBounds/Reject/Checked/Main.lean)), [proof](../../proofs/lower-bounds/masked-sharing.md)</sup> This bound on proofs takes as hypotheses:

- an open $`\mathbf{w}`$;
- pieces redrawn in each attempt, and one challenge per nonce;
- equal Gaussian pieces at deviations 124,000 and 24,500;
- a hidden part of the key that, by a heuristic, is hard for each coalition of 16;
- real Gaussian sharings that treat all coefficients identically;
- an error taken given all key material.

A test that reads each piece only along one fixed vector held by its signer, with factor at most $`2^{40}`$, pushes the count up to 60 attempts.<sup>[Lean](../../lean/LowerBounds/Reject/Rests/Main.lean), [proof](../../proofs/lower-bounds/whole-root.md)</sup> For factors of a few units, such a test pays the whole square root of the factor.

For a key with a bounded lifetime, each party can keep [a count for each signer set](../test-hidden/glaze-set-counts.md) on disk, and this brings the variance down to about that of a fixed set.

Each design below pays one of these bounds or stands outside their hypotheses.

- Rime, like the published schemes Mithril and Pebble, holds whole pieces. The cost of all three is in the number of pieces, and they work only for small $`N`$.
- [Hermine](../published/published-own-verifier.md)'s pieces are far fewer and depend on one another. It supports as many as 64 parties and uses Raccoon's verifier rather than the stock one.
- [Nilas](../test-skipped/nilas.md) draws a fresh key for exactly $`T`$ signers, and each of them then needs only one piece.
- Moulin, Graupel and Gyre leave the shares uniform and relocate the test. Moulin [runs it in MPC](../test-hidden/one-scalar-test.md) on a joint nonce. Graupel [shares a decryption key](../test-hidden/graupel.md) instead of the signing key. Gyre assumes an honest majority and lets [the response wrap](../test-opened/wrapped-response.md), so that the response can be opened and tested publicly.

Sharings in which a dealer gives each party a moderate number of short vectors occupy the ground between the two extremes, about two million pieces and one very wide share. In them the mean factor (the variance factor averaged over signers) goes down as more vectors are dealt. They have hardly been explored. At 17 of 25, [recursive sharing](../../proofs/lower-bounds/local-nonce-sharing.md#5-short-sharings-held-or-virtual) attains a mean factor of 8.2 with 139 dealt vectors per party.<sup>[computed](../../code/calc/bounds/recursive-sharing.py)</sup> Another example is [a cut into two blocks](../test-hidden/glaze-block-keys.md), which divides the parties in two. Terms that a few parties share across a cut reach mean factors of 6.00, 4.45, 3.64 and 3.28, the first three with further cuts inside a block, and the numbers of dealt vectors are 411, 1,233, 3,814 and 11,666 respectively.<sup>[proof](../../proofs/lower-bounds/few-vectors.md#1-sharings-on-few-vectors); [computed](../../code/calc/variants/call_price_sharings.py)</sup>

A hash changes a party's storage. If the response uses a Shamir share and shortness is required only of the vector that the test reads, [seeds of small groups](../test-hidden/glaze-group-keys.md) allow a party to derive many short vectors from a few stored seeds. [Sums that their holders open](../test-hidden/glaze-menu.md#six-optimizations) decrease the factor further.

The bound $`T(N-T+1)/N`$ holds for one share per party. A bound for several shares per party grows exponentially with the group at a bounded factor, when $`T`$ is a fixed fraction of the group. At 17 of 25, though, it gives a factor of just 2.80 for two vectors, and it ends near 64.<sup>[Lean](../../lean/LowerBounds/FewVectors/Main.lean) for the growth and the 2.80; [proof](../../proofs/lower-bounds/few-vectors.md#2-a-bound-on-few-vectors); [computed](../../code/calc/variants/call_price_vectors.py)</sup>

In [Arzaki et al., 2026](https://eprint.iacr.org/2026/2841) each party receives one short share, but a gap opens between privacy and reconstruction. Their sharing is private against 6 of 60 parties; a random set of 46 reconstructs it with probability 0.99, and each set of 56 reconstructs it with certainty. The main problem they leave open (section 7) is to find a threshold short sharing with one share per party, or a few. With scalar weights, the bounds above are consistent with such a sharing at a variance factor of 8.5 for 17 of 25, or about 34 for real weights. No known sharing approaches these values.

[The proofs](../../proofs/lower-bounds/short-shares.md) cite the further sources and related work on the count of whole pieces and on published bounds on sharings.

## Related material

[The proofs](../../proofs/lower-bounds/short-shares.md) set out each bound in full. Beyond that they discuss what a test on uniform shares can still do and keys that survive when parties forget, and they include a table of published sharings. [A companion](../../proofs/lower-bounds/local-nonce-sharing.md) is devoted to short pieces, sharings kept under MPC, two small families, and why openings that decode exactly cannot carry local noise. The statements in Lean are [Shares](../../lean/LowerBounds/Joint/Statement/Shares.lean), [KeyFree](../../lean/LowerBounds/Joint/Statement/KeyFree.lean), [ShortPieces](../../lean/LowerBounds/Joint/Statement/ShortPieces.lean) and [Induced](../../lean/LowerBounds/Joint/Statement/Induced.lean). Short shares, moreover, [resist refreshing](../across/keys.md). For the reasons above, Shamir shares fail when used as [consensus votes](../../proofs/lower-bounds/linear-votes.md). With [a renewal](../test-hidden/glaze-renewal.md), a key on small groups can follow a few committees on wider copies, on ML-DSA-87's verifier at ML-DSA-65's level and within a budget of read parties; [a bound on what each epoch adds](../../proofs/lower-bounds/epochs.md) goes with it.
