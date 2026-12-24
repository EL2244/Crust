# What seeds and dealings can save under an honest majority

The bounds below apply to the bytes that a signer sends in threshold ML-DSA designs that skip the rejection test and open $`\mathbf{w}`$ whole, with $`h = T - f`$ honest signers. They set the limits of what [groups](../../ideas/test-skipped/nilas-groups.md), [masks](../../ideas/test-skipped/packed-seeds.md) and [mixed lots](../../ideas/test-skipped/mixed-lots.md) can do, and take the bounds in [a signer's bytes](signer-bytes.md) as a foundation.

[Those general bounds](signer-bytes.md) only require the $`h`$ honest signers to send, collectively, about one response. With 17 signers of whom 8 are corrupt, that works out at some 200 bytes each. Designs that skip the test send a great deal more under an honest majority. One fact explains most of the gap: a short nonce is a sum of terms, and each term is known completely to at least one party. Four results derive from it:

- Section 1 finds that values that add need $`f + 1`$ senders.
- Section 2 shows that short messages, when nothing is sent before the commitment, require terms with many holders.
- Section 3 adds that terms dealt in advance remove that limit but are not free either.
- In Section 4, the entropy of the response bounds the traffic sent after the challenge.

Section 5 catalogues how a design can fall outside these bounds.

**Model.** The nonce is the sum of independent *terms* $`\bar{\mathbf{y}}_g`$, with term $`g`$ known to a set $`V_g`$ of *holders*. Terms are ideal draws, mutually independent and, as a collection, independent of all keys and coins, so a seed counts as its term. A party's message is computed from its terms, from keys it shares, and from public data that are independent of the terms. The challenge may also enter a response. The coordinator's only inputs are messages and public data, and from them it computes $`\tilde{\mathbf{w}}`$, an estimate of $`\bar{\mathbf{A}}\bar{\mathbf{y}}`$, and then $`\mathbf{z}`$. Term $`g`$ is *hidden* from a set $`C`$ of parties if $`V_g \cap C = \emptyset`$. $`d`$ is the root mean square of $`\tilde{\mathbf{w}} - \bar{\mathbf{A}}\bar{\mathbf{y}}`$. The hint absorbs $`d \approx 12{,}000`$: Nilas's row for 17 signers [lies just under this value](plain-sums.md#2-theorems), and [1% of its honest sessions fail](../../specs/nilas.md#8-sizes-and-test-vectors). At that scale, $`\tilde{\mathbf{w}}`$ holds at least 11,038 to 11,175 bits of information on the image of a term in the groups design, with deviation 545 to 947, for all but $`2^{-40}`$ of the matrices.<sup>[proof](group-bytes-dealt.md#2-the-entropy-of-an-image)</sup>

## 1. Values that add need $`f + 1`$ senders

**Proposition 1.** Let each coefficient of $`\tilde{\mathbf{w}}`$ be computed from values that a set $`S_k`$ of parties sends for it, in the class (P1) to (P3) of [plain sums](plain-sums.md#2-theorems). If no $`f`$ parties find $`\mathbf{s}_1`$ from one attempt with chance $`p_{\mathrm{rel}} - \pi`$, then each coefficient has $`f + 1`$ senders or more ($`\lvert S_k \rvert \ge f + 1`$, Corollary 3(a) there). Here $`p_{\mathrm{rel}}`$ is the chance of a release, and $`\pi`$ is under 0.00045 where the error at the coefficient has a root mean square of 12,000 or less. So if each sent value serves one coefficient of one attempt and is as wide as it, the mean party sends the share $`(f+1)/T`$ of a vector or more, since $`T`$ parties send $`f + 1`$ values for each coefficient.<sup>[proof](plain-sums.md#3-proofs)</sup>

Slicing, sums under masks, and Nilas on $`f + 1`$ signers in turn are all in this class, and the last of them attains the bound. Proposition 1 is the form, for shared inputs, of the folklore result that a secure sum costs each party a whole vector, which [Zhao and Sun, 2024](https://arxiv.org/abs/2205.08458) prove. Packing is outside the class, be it across coefficients or across the digits of one coefficient. In secure aggregation with dropouts, the second round is packed like this ([Zhao and Sun, 2021](https://arxiv.org/abs/2101.07750)). If the keys are held by groups, large groups are needed for that packing ([Wan et al., 2024](https://arxiv.org/abs/2204.11364)).

## 2. With no message ahead, short messages need large groups

**Proposition 2.** Let no message pass before those that give $`\tilde{\mathbf{w}}`$, and let each of these have at most $`\ell`$ bits. (a) A term whose first part is Gaussian of deviation 545 or more, independent of $`\bar{\mathbf{A}}`$ and of its second part, has at least $`I/\ell`$ holders, with $`I = 11{,}038`$ bits or more at $`d = 12{,}000`$, for all but $`2^{-40}`$ of the matrices. (b) If each term has $`m`$ holders or more, then for each direction some set of $`f`$ parties leaves hidden at most the share $`\binom{T-f}{m}/\binom{T}{m}`$ of the nonce's variance.<sup>proof</sup>

*Proof.* (a) is [Theorem 3 of the dealt bounds](group-bytes-dealt.md#2-the-entropy-of-an-image). (b) A term is hidden from the share $`\binom{T - \lvert V_g \rvert}{f}/\binom{T}{f} \le \binom{T-f}{m}/\binom{T}{m}`$ of all sets of $`f`$ parties. Average the hidden variance over these sets. $`\square`$

Part (b) follows Theorem 3.5 of [Benhamouda et al.](../../references.md#gprss) and Theorem 1 of [Micali and Sidney](../../references.md#ms95). It is attained by the family of all sets of size $`m`$ if masks credit all hidden terms. For a covering by $`n`$ sets, the hidden share is $`1/n`$ in a design that hides one term only. For the coverings in Table 1, this share is 1.8 to 2.6 times smaller, up to $`m = 7`$. Part (a) is loose. For a message of 480 bytes it gives three holders, one fewer than groups use, and it does not bound the response.

**Table 1.** The hidden share of (b) at 17 with 8 corrupt, beside the size $`n`$ of a listed covering, for a form that hides one term alone.<sup>[computed](../../code/calc/variants/majority_groups.py)</sup>

| $`m`$ | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|-|-|-|-|-|-|-|-|-|
| hidden share, one in | 4 | 8 | 19 | 49 | 147 | 540 | 2,701 | 24,310 |
| least covering in the [La Jolla tables](../../references.md#ljcr) | 10 | 20 | 42 | 122 | 282 | 947 | 3,239 | 24,310 |

At the nonce widths that give the fewest bytes for $`m = 2`$ to 8, each term in the family of all sets of size $`m`$ has width 55 to 102, much narrower than part (a) requires.<sup>[computed](../../code/calc/variants/majority_groups.py)</sup>

## 3. Dealt terms

Messages ahead lift part (a): a single party may draw a term and deal it. Take the class (D1) to (D4) of [the dealt bounds](group-bytes-dealt.md#1-dealt-terms). A row of $`\mathbf{z}`$ is $`\mathbf{D}\mathbf{x} + \mathbf{e}`$, for one share of each signer and values $`\mathbf{e}`$ that the coordinator forms from messages ahead; rows may have any lengths, $`m`$ in the mean. A batch of $`k`$ nonces is the image of terms of $`g \le m`$ holders each, each term is *full* (the differences of its values span the whole space), and no $`f`$ parties get an exact linear equation in $`\mathbf{s}_1`$ from the responses of a batch. The modulus $`P`$ is an odd prime or has an odd prime factor, and a signer with a zero column in $`\mathbf{D}`$ sends nothing. [Columns](../../ideas/test-skipped/columns.md) lie outside, since a term there moves along its holder's own column of $`\mathbf{D}`$ only, and a response costs the share 0.2.

**Proposition 3.** In this class each row has at most $`h`$ values, and for the mean row length $`m`$ the mean signer sends, for each response, at least the share $`\frac{m+f}{mT} + \frac{1}{m}\max_{g \le u \le m}\frac{m-u}{u}\binom{h-g}{u-g}/\binom{h}{u}`$, the maximum over integers $`u`$, of 1,280 values. For $`g = 1`$ this is $`\frac{m+f}{mT} + \frac{m-1}{mh}`$.<sup>[proof](group-bytes-dealt.md#1-dealt-terms)</sup>

For $`T = 17`$ and $`h = m = 9`$, the share that single dealers send is 0.210, attained in a count of values. That count neglects the noise that comes from mixing 17 dealt terms into nine nonces. A response on seeds at $`m = 5`$ has about the same share. With 16 and 10 bits and a commitment of $`1/h`$ of a vector, a signer sends about 0.75 kB.<sup>[computed](../../code/calc/variants/majority_groups.py)</sup> Over all row lengths, and rounded down, the bound for $`g = 2`$ and 3 is 0.135 and 0.124.<sup>[proof](group-bytes-dealt.md#1-dealt-terms); figures [computed](../../code/calc/bounds/group-bytes-dealt.py)</sup>

In a count of values, terms on sets of $`g`$ with masks on sets of $`g + 1`$ attain $`\frac{1}{m} + \frac{m-g}{mh}`$, which is 0.198 and 0.185. Each party sends $`m - g`$ values of one combination of its terms under its masks, and $`h`$ nonces are served by them.<sup>sketch</sup> Their noise is not accounted for here either. The second term gets smaller if dealers outnumber signers, for $`h`$ in that term counts all honest dealers.

## 4. Entropy

**Proposition 4.** Let $`V`$ hold the terms and keys of $`f`$ parties, the challenge and all else that the code for $`\mathbf{z}`$ reads beside the messages after the challenge, as in [the general bounds](signer-bytes.md#theorem-2-key-free-simulation). Let the response, given $`V`$, be a known value plus $`D_\sigma`$ on 1,280 coefficients. (So $`V`$ holds neither $`\mathbf{t}`$ nor $`\tilde{\mathbf{w}}`$ nor its shares.) Then the messages of the other signers after the challenge have $`1280\log_2(\sigma\sqrt{2\pi e})`$ bits or more in sum. A proof by [one noisy copy](../../ideas/test-skipped/short-lived-keys.md#the-responses-as-one-noisy-copy-of-the-key) with budget $`B`$ and posterior width $`\hat\sigma`$ needs $`\sigma \ge \hat\sigma\sqrt{B}`$.<sup>proof</sup>

*Proof.* The response is a function of these messages and of $`V`$, so their length bounds its entropy. The second claim is $`1/\hat\sigma^2 \ge B/\sigma^2`$. $`\square`$

Groups use widths 608 and 947, and at these the bound is 201 and 212 bytes for each of nine honest signers.<sup>[computed](../../code/calc/variants/majority_groups.py)</sup> (The 224 bytes given by [Theorem 3 there](signer-bytes.md#theorem-3-no-rejection) for $`2^{10}`$ attempts relate to proofs that add leaks.) The commitment adds 153 and 155 bytes on average, by Proposition 2(a).<sup>[proof](group-bytes-dealt.md#2-the-entropy-of-an-image)</sup> At these budgets the total required is therefore 0.35 to 0.37 kB, for a combiner that does not solve for values. The count for $`f = 1`$ is 214 bytes. Conditioned on $`\tilde{\mathbf{w}}`$ and $`\mathbf{t}`$, the response retains at most about 47 bytes for each honest signer at width 608, and about 57 at width 947: its entropy less the information that the commitment carries.<sup>[computed](../../code/calc/bounds/group-bytes-dealt.py)</sup>

## 5. Ways out

- Narrow terms. In [columns](../../ideas/test-skipped/columns.md), each term is one polynomial held by one party, and the response becomes a fifth as large. Proposition 1 governs the commitment all the same. Alternatively, a signer may add noise to the packed share of $`\mathbf{w}`$ that it holds. The term so added has no first part. Its hidden share is controlled by the least singular value of $`h`$ columns of $`\mathbf{D}`$, so the second part of the nonce would escape (b). Whether some $`\mathbf{D}`$ keeps that value large enough at $`m = 7`$ or 8 is open.
- More parties. If all 25 parties are live and 8 of them corrupt, $`h = 17`$.
- A coordinator that solves for values. Knowing $`\mathbf{w} + c\mathbf{t}`$, the coordinator can test candidate wrapped coefficients of $`\mathbf{z}`$. A value that wraps ends up near the opposite edge, so the coordinator tries sets of such positions, the likeliest first, until $`\mathbf{A}\mathbf{z}`$ lies near $`\tilde{\mathbf{w}} + c\mathbf{t}`$.<sup>sketch</sup> Express the modulus $`P`$ of the response as $`2k`$ times its deviation. For $`k = 4.3`$, 2% of signatures have some coefficient that wraps. At $`k = 3`$, about 3.5 coefficients of 1,280 wrap. The saving from this step is therefore $`\log_2(4.3/3) \approx 0.52`$ bit on each coefficient sent.<sup>estimated, from normal tails</sup>
- Fixed bytes. Links, parts and tags cost 64 to 320 bytes. Most of this disappears with a log that fixes, for each nonce, the message, the sum of the commitments and the signer set. Batching messages under one request has the same effect.
- Nonces that nobody knows. The model excludes MPC and encryption. They cost hundreds of kilobytes, or else [an assumption further from ML-DSA](../../ideas/test-hidden/graupel.md).
