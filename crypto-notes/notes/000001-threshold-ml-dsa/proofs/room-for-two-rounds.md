# Room for two rounds

This page checks three published ways of signing in two rounds with lattices, with their parameter rules taken as printed, for compatibility with the ML-DSA-65 verifier. One of them changes the signature format; the responses of the other two are too wide for the verifier. The constructions and their proofs belong to the authors cited below. Here their printed rules are applied to ML-DSA-65's dimensions. The result is a sketch about those printed rules. It is not a lower bound, and it is not an attack. The page [what a changed verifier buys](../ideas/published/published-own-verifier.md) discusses schemes that alter the verifier. [One script](../code/calc/published/room.py) prints every computed number except $`\beta_0 \approx 10`$ in section 3, which is one division, and the two figures that scale with it.

A stock ML-DSA-65 verifier (FIPS 204 exactly as specified) accepts a response only when each coefficient lies in a fixed box. Every two-round proof below obtains a simulation in one of two ways:

- It alters the input to the challenge hash, and with it the signature format.
- It conceals a trapdoor or a planted vector inside the signers' nonces, at the expense of width.

The first kind never passes the stock verifier. For the second kind, what matters is whether the printed width stays inside the box. Already at the first signature, it does not.

## 1. Claim

**Claim.** Take the two-round lattice signers whose challenge hashes a commitment (with a trapdoor, or with DualMS's second key), those with Zhu and Tessaro's proof, and those with Ringtail's proof. The first kind changes the signature's format. For the other two, the printed rules at ML-DSA-65's shape give a response whose standard deviation passes $`\gamma_1 = 2^{19}`$ at the first signature, for two signers under Zhu and Tessaro's rule and for one under Ringtail's.

**The room.** The verifier accepts only $`\lVert\mathbf{z}\rVert_\infty \lt \gamma_1 - \beta = 524092`$ over $`1280`$ coefficients. A Gaussian $`\mathbf{z}`$ passes with probability 0.99 up to a standard deviation of $`117268 = 2^{16.8}`$.<sup>[computed](../code/calc/published/room.py)</sup> The 55 hints leave less room on the second part of the nonce ([flooding](../ideas/test-skipped/flooding.md)). We ignore this, in the schemes' favour. Both papers write Gaussians as $`\exp(-\pi x^2/s^2)`$, so a width $`s`$ is a standard deviation of $`s/\sqrt{2\pi}`$.

## 2. Commitments change the format

A stock signature is $`(\tilde{c}, \mathbf{z}, \mathbf{h})`$. From these values the verifier computes the high bits, which it then hashes. A trapdoor commitment, or DualMS's second key, makes the challenge a hash of a commitment instead. The verifier must then rebuild that commitment from extra data that differs between schemes:

- In [DOTT](https://eprint.iacr.org/2020/1110) (section 1.2), it is the opening.
- In [Gür, Katz and Silde](https://eprint.iacr.org/2023/1318) (section 5.1), it is the commitment's randomness.
- In the multi-signature [DualMS](https://eprint.iacr.org/2023/263) (section 1.1), it is a second response. DualMS's simulator signs with a planted short secret in place of a trapdoor.

In each case the signature carries more than $`(\tilde{c}, \mathbf{z}, \mathbf{h})`$, so the stock verifier cannot check it.

## 3. Zhu and Tessaro's rule

We follow [Zhu's thesis](https://digital.lib.washington.edu/researchworks/items/b358eb62-8210-4162-b9d0-d4d21eb18f6e) (Figure 13.2, Theorem 13.2.1 and section 13.2.2).

The reduction plants a short kernel vector in the matrix, and the coefficients of this vector have size at most $`\beta_0`$. Next a Rényi step conceals a shift along this vector in the key and in each nonce, and the widths are dictated by this concealment. Let $`n`$ be the degree, $`k + \ell`$ the number of columns, $`\tau`$ the challenge weight, $`\lambda`$ the security level and $`Q_s`$ the number of signatures. The key's width and the width of one nonce are bounded below by

```math
s_{\mathrm{key}} = 2\beta_0\sqrt{(k+\ell)n}, \qquad s_{\mathrm{nonce}} = s_{\mathrm{key}} \cdot \tau \cdot \sqrt{8nQ_s} .
```

Each signer holds $`1 + \lceil 2\lambda/\log_2(2n) \rceil`$ nonces under signed monomials, and the standard deviations add in quadrature across all nonces of all signers. Table 1 instantiates the rule at $`n = 256`$ and $`k + \ell = 11`$. Beyond that, the standard deviation grows with $`\sqrt{Q_s}`$.

Two checks find our reading of the rule consistent with the thesis. At $`\lambda = 128`$ the rule reproduces the 26 weights of Figure 13.5. Starting from the key width $`2^{10.6}`$ printed in that figure, it arrives at the nonce width $`2^{52.6}`$. The key width, the challenge weight of 64 and $`Q_s = 2^{60}`$ are inputs of this second check. $`Q_s`$ is not printed in the figure, and the accompanying text describes that value as typical. The second check therefore isolates the nonce's rule.

The printed key width fixes $`\beta_0`$ as well. For $`k + \ell = 11`$ and $`n = 512`$ the rule gives $`\beta_0 = 2^{10.6}/(2\sqrt{11 \cdot 512}) \approx 10`$. That value serves the figure's own modulus, which has to hold nonces of width $`2^{52.6}`$ and is far larger than ML-DSA-65's. Table 1's rows take $`\beta_0 = 1`$, the smallest possible value and the most favourable to the scheme, or 4. At $`\beta_0 = 10`$ the first row would be in the region of $`2^{22.8}`$, over 60 times the room.

| Inputs | $`\tau`$ | Nonces | Key | Summed response | Times the room |
|-|-|-|-|-|-|
| favourable: $`\beta_0 = 1`$, $`\lambda = 128`$ | 49 | 30 | 42 | $`2^{19.5}`$ | 6.2 |
| the rule's own $`\tau`$ | 60 | 30 | 42 | $`2^{19.8}`$ | 7.6 |
| $`\lambda = 192`$, outside the rule's condition $`n \ge 2\lambda`$ | 49 | 44 | 42 | $`2^{19.7}`$ | 7.5 |
| $`\beta_0 = 4`$ | 49 | 30 | 169 | $`2^{21.5}`$ | 24.8 |

**Table 1.** Standard deviations for two signers and one signature.<sup>[computed](../code/calc/published/room.py)</sup> In the first row a response passes with chance $`2^{-1176}`$.

## 4. Ringtail's rule

In [Ringtail](https://eprint.iacr.org/2024/1113), a response holds the term $`\mathbf{R}\mathbf{u}`$. Here $`\mathbf{R}`$ is the matrix of narrow nonces and $`\mathbf{u}`$ the vector of hashed weights. The simulator samples $`\mathbf{u}`$ with a gadget trapdoor, and the trapdoor sets the width.

By Theorem 2.8 and section 3.3, a radix $`\rho`$ with $`\kappa = \lceil \log_\rho q \rceil`$ digits takes $`2k + k\kappa`$ columns. The width of the weights grows as follows, where the last factor is the paper's estimate of the trapdoor's largest singular value:

```math
s_u \propto \sqrt{2\rho} \cdot (2\rho + 1) \cdot \left(\sqrt{n(2k + k\kappa)} + \sqrt{2nk}\right) .
```

Once the constant is fitted to the first row of the paper's Table 2, the formula matches the other two rows to 0.15 bits or better. A version that omits the factor $`\sqrt{2\rho}`$ is off by 1.27 bits. As all three rows have 4 or 5 digits, they do not reveal how the width grows with the number of digits. To capture that growth we use the printed form, with one exception. Its slowly growing factor $`\sqrt{\log(2\kappa(1 + 1/\varepsilon))/\pi}`$ is frozen in the fitted constant at its value for 4 digits, which favours the scheme.

We take the narrow nonces' width 6.1 from the first row of the paper's Table 2, where the others have 6.2 and 9.9. Section 3.3 makes it a multiple $`\alpha \gt 2`$ of a smoothing parameter, which does not depend on $`q`$. Each coefficient of $`\mathbf{R}\mathbf{u}`$ sums $`n(2k + k\kappa)`$ products.

At $`q = 8380417`$ and $`k = 6`$, radix 2 is best. It gives:

- 150 narrow columns and one wide column;
- a first message of 667 kB;
- a standard deviation of $`2^{19.1}`$ for the columns' part of one response, 4.8 times the room.<sup>[computed](../code/calc/published/room.py)</sup>

The wide nonce must hide that part. Section 3.3 sizes it by a Hint-LWE instance: $`\sigma^\ast \ge \eta_\varepsilon(\mathbb{Z}^n)\sqrt{B_u} \cdot 2\alpha/\sqrt{\alpha^2-4}`$ for some $`\alpha \gt 2`$, with $`B_u = s_u^2 \cdot 2n(n \ln 2 + \lambda)`$. We fit its constant to the 128-bit row of Table 2. The bound then gives the 192-bit row exactly, where a second instance with $`B_c = \tau^2 Q_u`$ binds, and the 256-bit row within 0.3 bits.

At ML-DSA-65's shape and one signature, the wide nonce needs a standard deviation of $`2^{20.3}`$, 11 times the room. At $`\lambda = 192`$ it needs $`2^{20.5}`$. Radix 2 stays best.<sup>[computed](../code/calc/published/room.py)</sup>

## 5. What the claim leaves open

We do not alter the form of any rule. For Zhu and Tessaro's rule the constants are the printed ones; for Ringtail's they are fitted to the paper's Table 2. Bits could be saved by any one of unequal widths, average norms in place of worst-case ones, or a better gadget sampler.

One step of the thesis may cost bits. When bounding a norm, the proof of its Lemma 12.3.3 treats the ring elements $`u_i`$ as if they were scalars. A bound that holds for all ring elements can be as much as $`\sqrt{n}`$ larger. This leaves the asymptotic result intact. The remark concerns the thesis, the text that section 3 follows.

An exact preimage can hit any target in $`R_q^6`$. Its weights then carry 35,326 bits, an amount that would take 3,926 signed monomials.<sup>[computed](../code/calc/published/room.py)</sup> A simulator that merely approximates its target to within the signer's noise needs fewer weights, for [Lemma 2 of the proof for gadget tokens](gadget-tokens.md#3-tools) lets the gadget's step be about as large as one signer's noise.

The claim is silent on the scheme on which [Tanuki](../references.md#tanuki) is built ([Espitau, Katsumata and Takemure, 2024](https://eprint.iacr.org/2024/496), section 8). That scheme's printed sizes are based on cryptanalysis of a one-more problem, not on the rules above. Tanuki's write-up, for its part, prints no sizes, and it aims to prove unforgeability under MLWE and common variants of MSIS.
