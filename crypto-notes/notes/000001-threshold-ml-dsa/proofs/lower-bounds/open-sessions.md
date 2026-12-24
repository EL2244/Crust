# Sums of open sessions

This page adds to [the bound on rounds](rounds.md) an estimate of what a forgery costs when it uses many unused commitments. [open-sessions.py](../../code/calc/bounds/open-sessions.py) produces the numbers. The letters $`k`$, $`a`$ and $`h`$ have their meaning on this page only.

A coalition that has seen $`k`$ unused commitments of an honest signer can forge with $`k`$ challenges that add up to the challenge of a new message. The forger in the bound on rounds has a harder task: two messages with the same challenge.

With the verifier of ML-DSA-65 as FIPS 204 specifies it, the work goes down from $`2^{114}`$ with one session to $`2^{78}`$ or so with 15 sessions and $`2^{70}`$ with 63. Where at least 35 bits of the request are free, a binding factor needs about 190 bits. If no part of the request is free, the factor must have at least 158 bits to resist 15 sessions and 168 to resist 63. The same count puts one session at 157 bits under a hashed shift, and at 159 when no shift is used, as the requests and the targets then come from one list. The algebra of the sum is proved. The costs are classical estimates for one algorithm and one expected solution, and they differ by a bit or two from [the proved figures](rounds-factor.md#1-a-free-field) of $`2^{114}`$ calls and 155 and 157 bits.

It is the attack of [Drijvers et al., 2019](https://eprint.iacr.org/2018/417), transposed to lattices. In Appendix A of the full paper, [Damgård, Orlandi, Takahashi and Tibouchi, 2021](https://eprint.iacr.org/2020/1110) outline it and describe it as subexponential without settling its cost. They point out that the bound on the sum restricts the number of sessions, but to a smaller degree in a large group where all signers except one are corrupt. This page works out that cost. [Benhamouda et al., 2021](https://eprint.iacr.org/2020/945) (Theorem 1, section 6) construct a forgery from many open sessions against several blind, multi- and threshold Schnorr schemes. It runs in polynomial time as soon as enough sessions are open.

The estimates are for a class of strawman signers, defined below. ML-DSA itself falls outside the class, as its signer publishes no commitment ahead of time, and no published scheme receives a cost estimate on this page.

## 1. The class

- **Local nonces, shown whole and ahead.** Signer $`j`$ draws its own pieces and publishes $`\mathbf{w}^{(j)} = \mathbf{A}\mathbf{y}^{(j)} + \mathbf{y}'^{(j)}`$ before the message. All pieces have one width, and every commitment is fresh.
- **One round, and requests that the coalition picks.** The coordinator and all but $`h`$ of the $`T`$ signers are corrupt. An answer leaves its signer after that signer's own test, or with no test.
- **Several unused commitments.** Each honest signer has $`k`$ commitments published and not yet used. A batch that is published ahead counts, even if its sessions run one after another.

Write $`\mathbf{s}_1 = \mathbf{s}_H + \mathbf{s}_C`$ for the parts of the honest and the corrupt signers, and $`\mathbf{w}_i = \mathbf{A}\mathbf{y}_i + \mathbf{y}'_i`$ for the sum of the honest commitments in session $`i`$. From the answers of session $`i`$ the coalition takes away its own terms, masks included, and holds $`\mathbf{z}_i = \mathbf{y}_i + c_i\mathbf{s}_H`$.

## 2. The sum of sessions is a signature

**Lemma 1 (the sum).** Let $`\mathbf{w}^\ast = \sum_i \mathbf{w}_i`$, let $`c^\ast`$ be the challenge at the point $`(\mu^\ast, \mathsf{HighBits}(\mathbf{w}^\ast))`$, and let $`c^\ast = c_1 + \dots + c_k`$. Put $`\mathbf{z}^\ast = \sum_i \mathbf{z}_i + c^\ast\mathbf{s}_C`$. Let $`\mathbf{z}^\ast`$ pass its bound, and let the gap $`\sum_i \mathbf{y}'_i + c^\ast\mathbf{s}_2 - c^\ast\mathbf{t}_0`$ stay below $`\gamma_2`$ and change at most $`\omega`$ high parts of $`\mathbf{w}^\ast`$. Then $`\mathbf{z}^\ast`$, with the hint that marks these, is a valid signature on $`\mu^\ast`$. <sup>proof; [Lean](../../lean/LowerBounds/Rounds/Statement/Sums.lean) at ML-DSA-65</sup>

*Proof.* $`\mathbf{z}^\ast = \sum_i \mathbf{y}_i + c^\ast\mathbf{s}_1`$, so $`\mathbf{A}\mathbf{z}^\ast - c^\ast\mathbf{t}_1 2^d`$ is $`\mathbf{w}^\ast`$ less the gap. The coalition knows both vectors, and marks where their high parts differ. $`\square`$

On a toy instance of degree 32 whose answers go out without a test, three sessions forge in 0.59 of 300 runs. One session given the same number of calls finds a match in 0.37. With a binding factor that takes one of 16 values, none succeed.<sup>[measured](../../code/calc/bounds/open-sessions.py)</sup>

An honest signature adds $`T`$ pieces, and $`\mathbf{z}^\ast`$ adds $`kh`$. For $`kh \le T`$ the sum passes as an honest signature does, and all $`kh`$ answers arrive at least as often as the $`T`$ answers of a session. The cost for each success is therefore at most the work of the search divided by the chance $`p`$ that one attempt signs, as with one session. <sup>sketch</sup> The condition does not limit $`k`$ in practice, since slack under the bounds allows more pieces: if Gaussian sums of 17 pieces pass the bound on $`\mathbf{z}`$ with chance 0.99, sums of 31 lose 1.7 bits. <sup>[computed](../../code/calc/bounds/open-sessions.py)</sup>

**Lemma 2 (parity).** A signed sum of $`k`$ challenges is a challenge only if $`(k+1)\tau`$ is even. <sup>[Lean](../../lean/LowerBounds/Rounds/Statement/Sums.lean)</sup> The coefficients of a challenge add up to $`\tau`$ modulo 2. So an exact sum has $`k`$ odd at ML-DSA-44 and ML-DSA-65, while two sessions can combine at ML-DSA-87. Parity is no defence. The coalition knows $`\mathbf{A}\mathbf{s}_H`$ up to a short error, so it can aim at $`c^\ast = \sum_i c_i - 1`$ and shift the summed commitment $`\mathbf{w}^\ast`$ by that vector, and Lemma 1 holds with any such public shift.<sup>[Lean](../../lean/LowerBounds/Rounds/Statement/Sums.lean) at ML-DSA-65</sup> At ML-DSA-65 two sessions then meet the relation with chance $`2^{-276}`$,<sup>[computed](../../code/calc/bounds/open-sessions.py)</sup> though we know no search that gains from it.

## 3. The search

Each session gets a hashed list of requests from the coalition, and $`\mathbf{w}^\ast`$ gets a hashed list of target messages. The goal is one entry from each list with $`c^\ast = \sum_i c_i`$ over the integers. For $`k = 3`$ and $`\tau = 49`$, four uniform challenges obey this with chance $`2^{-315.6}`$. <sup>[computed](../../code/calc/bounds/open-sessions.py)</sup> Four lists of $`2^{79}`$ entries are therefore large enough to hold a solution, and the hard part is finding it efficiently. The tree that follows finds it using lists of $`2^{94}`$.

We use the tree of [Wagner, 2002](https://doi.org/10.1007/3-540-45708-9_19) on blocks of coordinates. Split the 256 coordinates into $`a`$ blocks, for $`2^a`$ lists. At level $`l`$ join pairs of lists, and keep the sums that vanish on block $`l`$. Challenges are sparse, so early blocks are cheap: two challenges cancel on a coordinate with chance near 0.67. The chance that a tuple meets all blocks of a subtree comes from a saddle point over the fixed weights. It agrees with the exact count for $`k = 3`$ to 0.1 bit, and with list sizes in a toy of degree 48 to 0.2 bit. <sup>[computed](../../code/calc/bounds/open-sessions.py)</sup>

**Table 1.** $`\log_2`$ of the work, in calls and list entries, with no binding factor and $`p = 1`$ (estimated). Memory is of the same order.

| Sessions $`k`$ | 1 | 3 | 7 | 15 | 31 | 63 | 255 |
|-|-|-|-|-|-|-|-|
| $`\tau = 39`$ (ML-DSA-44) | 97 | 85 | 76 | 70 | 66 | 63 | 59 |
| $`\tau = 49`$ (ML-DSA-65) | 114 | 97 | 86 | 78 | 73 | 70 | 65 |
| $`\tau = 60`$ (ML-DSA-87) | 130 | 108 | 95 | 86 | 80 | 76 | 70 |

A corrupt signer allowed to choose its commitment along with the request can push all sessions to the same commitment. One list then suffices for all sessions and can be prepared ahead of time. This saves up to $`\log_2 k`$ more bits. <sup>sketch</sup> The gain diminishes with $`k`$: a sum of more challenges has wider coefficients. [ROS](../../ideas/ground/yardsticks.md) is faster than any of these searches, but its coefficients are inverses of differences of challenges and would not be short.

## 4. What a binding factor must carry

Let the request mix a second commitment into each session by a hashed factor with $`G`$ values that scales a secret vector. The target commitment now depends on all $`k`$ factors, so the coalition fixes one value for each session. What it pays depends on the request.

**A request with a free part.** Call a field *free* if the coalition can change it so that the factor moves and the input of the challenge at one fixed value of the factor does not. A salt, the signer set, a list of attempts, a choice among commitments and the commitments of a corrupt signer are such fields. The coalition searches as if the factor were fixed, and afterwards varies the free field until the hash gives the fixed value. In the toy, with one session, a factor among 16 with a free salt falls in 0.61 of the runs at 411 calls, against 2,254 calls with no free part.<sup>[measured](../../code/calc/bounds/open-sessions.py)</sup> If the field takes about $`G\ln k`$ values or more, this costs that many calls for each session, so the total is the work of Table 1 plus about $`kG\ln k`$.<sup>sketch</sup> One session forges in about $`2\sqrt{B} + G`$ calls, where $`B \approx 2^{225}`$ is the number of challenges, with $`G`$ values at hand. For $`p \ge 2^{-60}`$ and runs under $`2^{100}`$ calls it costs under $`2^{192}`$ for each success unless $`G/p`$ exceeds $`2^{190.5}`$.<sup>[Lean](../../lean/LowerBounds/Rounds/Statement/Salt.lean)</sup> If the field takes $`F \lt G`$ values, the coalition needs $`G/F`$ matches. Where the forgery may be on a message that the signers accept as a request, one list serves as requests and targets, and the coalition pays about $`G + \sqrt{BG/F}`$. Put $`r = \min(F, \lfloor 2^{-40}G \rfloor)`$, and let set-up and session make $`Q`$ calls. For $`G \ge 2^{41}`$ and $`G/r \le 2^{-41}B`$ [the forger costs](rounds-factor.md#1-a-free-field) at most $`(1.58\sqrt{BG/r} + 1.79\,G + 1.41\,Q)/p`$ in calls over chance. At $`p = 1`$ the factor then needs $`157.3 + \log_2 F`$ bits for small $`F`$, 190.3 at $`F = 2^{35}`$, 191.0 at $`2^{37}`$ and 191.8 at $`2^{45}`$.<sup>proof; [computed](../../code/calc/bounds/rounds-factor.py)</sup>

**A request with no free part.** Let the input of the challenge read the whole request. It can do so through $`\mu`$, or through a public shift $`\mathbf{A}\mathbf{u}`$ of the commitment that is hashed from the request. A shift leaves the field free once its value is fixed too: the coalition varies the field until factor and shift both take the fixed values, at $`GV`$ calls for a shift with $`V`$ values. So a shift serves only if $`GV`$ has the bits that a factor needs against that field, nearly 192 for a large one. With no free part, the coalition keeps the requests that give the fixed value, at $`G`$ calls for each entry. Only the session lists pay this. The target list may be long, and the joins may use all the time that the level allows. Short lists then suffice, as in the extended tree of [Minder and Sinclair, 2012](https://doi.org/10.1007/s00145-011-9097-y), whose first levels let the lists grow.

**Table 2.** Bits of $`G`$ against $`2^{192}`$ calls and steps, with no free part and $`p = 1`$ (estimated). The first row of each pair is how far our tree succeeds, with memory of the order of its steps from $`k = 7`$ on. The second is a cap by counting for that $`k`$ and the exact relation, with no shift of the target: beyond it the lists hold less than one solution on average. The column $`k = 1`$ is for separate lists of requests and targets, as under a hashed shift. If the request enters through $`\mu`$ alone, one list serves as both, and each entry of this column is 2 bits higher. In calls over chance [that forger](rounds-factor.md#1-a-free-field) beats 157.3 and 125.6 bits, and against classical calls on one session 158.7 suffice at ML-DSA-65 in a generic model.<sup>proof; [computed](../../code/calc/bounds/rounds-factor.py)</sup>

| Sessions $`k`$ | 1 | 3 | 7 | 15 | 31 | 63 | 255 |
|-|-|-|-|-|-|-|-|
| $`\tau = 49`$ (ML-DSA-65), the tree succeeds up to | 157 | 148 | 152 | 158 | 164 | 168 | 173 |
| $`\tau = 49`$ (ML-DSA-65), cap | 157 | 148 | 155 | 164 | 171 | 177 | 200 |
| $`\tau = 60`$ (ML-DSA-87), the tree succeeds up to | 125 | 135 | 144 | 151 | 158 | 163 | 172 |
| $`\tau = 60`$ (ML-DSA-87), cap | 125 | 136 | 149 | 161 | 170 | 176 | 198 |

- The requirement rises with the group size. At 15 sessions it is much the same as for one session, and at 31 sessions and beyond it is larger. If all but one of 64 signers are corrupt, it is at least 168 bits, which means a factor of 33 signs. For [one session](rounds-factor.md#1-a-free-field) the figure is 30. A charge for memory narrows this gap, as the forger of one session uses a great deal less memory.
- Widening the challenge space is of little help. Restricted to level 192, the verifier of ML-DSA-87 saves 32 bits with one session, and 1 to 5 bits, row for row, with 63. For that verifier, two sessions already beat 130 bits.
- A factor with twice as many bits as the security level stops the attack, whether or not there is a free part, if it is nearly uniform and scales a fresh vector. The cap climbs above the level once lists of a few entries suffice: the coalition picks the factor value that the most requests share. At 384 bits, it is rare for two requests within $`2^{192}`$ calls to share a factor. Virtually all lists then have one entry, and the chance that a target fits is at most about $`1/B`$. <sup>sketch</sup> A dense ternary factor carries 405.8 bits ($`256 \log_2 3`$). That is enough for level 192 but not for level 256, which needs 512 bits.
- Factors of different signers do not add. The coordinator can send each honest signer requests of its own, and solve $`\sum_i c_i = c^\ast`$ signer by signer, at that signer's factor alone. Take 9 honest signers of 17 with 18 bits each. One birthday search against five of them fixes $`c^\ast`$ at $`2^{159.7}`$ calls, and each of the other four falls to three sessions at $`2^{142.4}`$, each search sized for four expected solutions. That makes $`5 + 4 \times 3 = 17`$ pieces.<sup>[computed](../../code/calc/bounds/open-sessions.py)</sup> If a signer cannot check the commitments of the others in its request, one session is enough, since each factor is ground separately. The bits do add if masks between honest signers, keyed by the whole request, bind their answers to it. They also add at $`T = N`$ with checked commitments and one unused commitment for each signer.

## 5. Ways out

| Way out | Why the sum fails |
|-|-|
| commit, then open after the message | no list can be made |
| a shift, coin or salt that stays secret until the message is bound | the same |
| a factor of twice the level on a fresh secret vector | section 4 |
| one published and unused commitment among all honest parties at any time | $`k = 1`$; one for each party is too many at $`N \gt T`$ with $`T - 1`$ corrupt, since each of the $`N - T + 1`$ honest parties can serve as the last signer, and parallel attempts count too |
| a nonce that is [as wide for the coalition as for outsiders](../../ideas/walls/joint-nonces.md), and fills the bounds | a Gaussian sum of three loses 117 bits at $`p = 0.2`$, though only 18 at $`p = 0.99`$ <sup>[computed](../../code/calc/bounds/open-sessions.py)</sup>; our designs with joint nonces leave slack, and rest on the first three rows |
| only $`\mathbf{w}_1`$ is shown, and responses fill the box as the standard's do | three responses pass the bound together with chance $`2^{-749}`$, and 55 hints mend the carries of three low parts with chance at most $`2^{-615}`$ <sup>[computed](../../code/calc/bounds/open-sessions.py)</sup> |

The last three rows defeat the sum but leave the search of one session standing, so its 155 to 157 or 192 bits are still needed. The rows are all about sums with short coefficients, and they prove nothing else. Whether a faster search exists is open. [Hauck, Kiltz, Loss and Nguyen, 2020](https://eprint.iacr.org/2020/769) (section 7) ask the same for lattice blind signatures, identifying short challenges and bounded responses as the obstacles.

## 6. Our designs

The attack reaches none of the designs below at their own parameters. Each takes the second way out of section 5, and rests on it.

| Design | Verdict | Evidence |
|-|-|-|
| [Freshet](../../ideas/chain/freshet.md) | a salt stays secret until the message is bound, so no list can be made | sketch |
| [Frazil](../../ideas/test-hidden/frazil.md) | the commitment opens ahead, and a late coin stays secret until the message is bound, so no list can be made; with known coins three lists [forge](../frazil.md#8-limits) in about $`2^{103}`$ steps | sketch; estimated |
| [Moulin in two rounds](../moulin-two-rounds.md#2-the-theorem), [Pingo in two rounds](../pingo-two-rounds.md#7-rules-attacks-and-limits) | the same; with known coins three sessions forge in about $`2^{100}`$ steps | sketch; estimated |
