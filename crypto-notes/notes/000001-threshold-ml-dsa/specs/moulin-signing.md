# Moulin: the signing layer

This file defines the arithmetic that the forms of Moulin have in common: the distributions, the rejection test and the assembly of a standard ML-DSA-65 signature that an unmodified FIPS 204 verifier accepts. Where a form specifies some of this arithmetic itself, the form's version takes precedence. How values are shared and multiplied is left to [unaided Moulin](moulin-unaided.md) and [majority Moulin](moulin-majority.md). The assumptions and the claims appear in the [proof](../proofs/moulin-signing.md).

A Moulin attempt falls into three parts. Before the message, an MPC samples a nonce, noise and a mask, after which each party computes a share of the commitment $`\mathbf{w}`$ from its share of the nonce. After the message, public code determines a challenge and the parties open one scalar, which settles whether the attempt is rejected. If the attempt passes, the shares of $`\mathbf{z}`$ sum to a signature. Sections 2 to 7 are arranged in the same order. Section 8 states what the layer shows as an ideal functionality, and section 9 is a list of what an MPC must guarantee to use it.

## 1. Conventions

Symbols of FIPS 204 keep their meaning, at $`(k, \ell) = (6, 5)`$. We write $`\bar{\mathbf{A}} = [\mathbf{A} \mid \mathbf{I}]`$, so $`\mathbf{t} = \bar{\mathbf{A}}\mathbf{s}`$. A vector shaped like $`\mathbf{s}`$ has 11 polynomials, or 2,816 coefficients. In each flat vector, coefficient $`i`$ of polynomial $`j`$ stands at place $`256j + i`$. Its first part (polynomials 0 to 4) faces $`\mathbf{s}_1`$ and its second part (5 to 10) faces $`\mathbf{s}_2`$. For a nonce we write $`\bar{\mathbf{y}} = (\mathbf{y}, \mathbf{y}')`$, with the same upper index on all three. A pair such as $`g = (g_1, g_2)`$ acts part by part. The conjugate $`a^\ast = a(X^{-1})`$ keeps $`a_0`$ and has $`-a_{256-i}`$ at place $`i`$.

Shared values $`[x]`$ lie in $`\mathbb{F}_P`$. The layer needs six things from the MPC: linear maps, products, openings, uniform secret values, uniform secret *signs* in $`\lbrace -1, 1\rbrace`$ with *bits* $`(1 + \text{sign})/2`$, and uniform secret *trits* in $`\lbrace -1, 0, 1\rbrace`$. For a number held as shared bits and a public $`k`$, the shared bit $`[a \lt k]`$ comes from any exact comparison circuit. We write $`x \bmod^{\pm} m`$ for the centred residue, $`[x]_P`$ for the residue in $`[0, P)`$ and $`\lfloor x \rceil`$ for rounding to the nearest integer.

The message $`M'`$ is the formatted input of $`\mathsf{Sign\_internal}`$, and $`\mu = H(H(\mathsf{pk}, 64) \Vert M', 64)`$ as in the standard.

## 2. Parameters

Table 1 holds the common constants, and a *parameter set* adds those of Table 2. The size of the signer set $`S`$ selects the parameter set for each batch of attempts. The key does not depend on it.

**Table 1. Common constants**

| Symbol | Value | Role |
|-|-|-|
| $`P`$ | $`240 q 2^{13} + 1 = 16{,}476{,}570{,}255{,}361`$ | prime of 44 bits; $`P \equiv 1`$ modulo $`q`$, 3 and $`2^{17}`$ |
| $`\sigma_x^2`$ | 472,433,829,120 | variance of a nonce coordinate |
| $`J`$, $`\Omega`$ | $`2^{31}`$, $`3 \cdot 2^{42}`$ | step and range of the noise $`E`$ |
| cells | 120 of width $`2^{37}`$ | partition of $`[0, P)`$ by the top 7 bits |
| $`\mathsf{cap}_0`$, $`\mathsf{cap}_1`$ | 181,888; 3,184,000,000 | key test (section 3.2) |
| $`\mathsf{cap}_c`$ | 1,250 | challenge filter (section 6) |
| offsets | $`2^{13}`$, of which 16 are hashed | section 6 |
| quotient mask | 20 bits | section 3.3 |
| $`\sigma_W`$ | $`13.2 \lVert(\mathsf{a}_1, \dots, \mathsf{a}_{13})\rVert \approx 2^{36.865}`$ | masks of share conversion (sections 2.1 and 8) |

**Table 2. Parameter sets for the standard key**<sup>[computed](../code/calc/moulin/params.py)</sup>

| Symbol | small: up to 40 signers | large: 41 to 128 signers |
|-|-|-|
| scales $`g_1, g_2`$ | 5, 20 | 6, 24 |
| lifts $`\Lambda_1, \Lambda_2`$ | 196,608; 49,152 | 163,840; 40,960 |
| bound $`B`$ on $`\lVert\pmb{\nu}\rVert/\sigma_x`$ | 0.05226282 | 0.06271583 |
| window $`W_{\mathrm{lo}}`$ | 1,341,888,974,713 | 1,608,560,234,020 |
| window $`W_{\mathrm{hi}}`$ | 10,705,314,658,420 | 10,207,528,307,714 |
| dither, first part | $`\mathsf{Chain}(20; 715 \cdot 2^{44})`$ | $`\mathsf{Chain}(20; 658 \cdot 2^{44})`$ |
| dither, second part | $`\mathsf{Chain}(19; 925 \cdot 2^{41})`$ | $`\mathsf{Chain}(19; 754 \cdot 2^{41})`$ |
| $`\sigma_e`$ (nominal width over $`P`$) | 11,432; 1,810 | 10,731; 1,544 |
| $`\sigma_r`$ | 10,058; 1,196 | 9,728; 1,050 |

Either set is safe at any size, since the proof rests on one honest dither; 40 is only near the size at which their rates cross. The scales and lifts satisfy $`2 g_j q \Lambda_j + 1 = P`$ and $`g_2 = 4 g_1`$. The nonce of the signature is about $`\mathbf{x}/2g`$, for the shared nonce $`\mathbf{x}`$ of section 4.1, and the key shifts $`\mathbf{x}`$ by $`\pmb{\nu} = 2 g c \mathbf{s}`$.

**Conditions on a parameter set.** Put $`\vartheta = 1 - 1/P`$, $`\theta_{\max} = (W_{\mathrm{lo}} - 4J)/6\sigma_x^2`$ and $`\theta_{\mathrm{cap}} = (\Omega - W_{\mathrm{hi}})/6\sigma_x^2`$. Sections 3.2, 4.2 and 5.1 define $`\Gamma'`$, the dither and $`\mathsf{c}_E`$. The [proof](../proofs/moulin-signing.md) needs the following.

1. The caps bound the shift: $`4 g_1^2 (49 \mathsf{cap}_0 + 2\sqrt{\mathsf{cap}_c \mathsf{cap}_1}) \le \vartheta^2 B^2 \sigma_x^2`$.
2. The rejection theorem applies: $`B = \min(\theta_{\max}/9, \theta_{\mathrm{cap}}/16.8) \le 0.06273`$. The tables round this $`B`$ up in the last digit.
3. The public chance $`p_0(v)`$ of section 7 is positive, and $`p_0(v) e^{9B} \le 0.989`$. The mass $`\mathsf{c}_E\sum_{j \ge W_{\mathrm{lo}}} e^{-j/6\sigma_x^2}`$ is under $`0.738 - 2^{-41}`$, and nothing wraps: $`W_{\mathrm{lo}} - 6\sigma_x^2\theta_{\mathrm{cap}} + P \gt \Omega + 4J`$.
4. The tests on the key do not wrap: $`\Gamma'_0 \lt P`$ for every key in range, $`63.5\ \mathsf{cap}_0^2 \lt P`$, and $`P \gt (2^{20} + m)q`$ for a bound $`mq`$ on $`\lvert\bar{\mathbf{A}}\mathbf{s}\rvert`$ ($`m = 2{,}560`$ for the standard key).
5. The dither splits as $`\sigma_e^2 = \sigma_r^2 + \vartheta^2 \sigma_x^2/640 g^2`$, and $`\sigma_r`$ smooths the lattice $`\lbrace \bar{\mathbf{y}} : \bar{\mathbf{A}}\bar{\mathbf{y}} = 0 \bmod q\rbrace`$ to within $`2^{-240}`$ for all but a $`2^{-202}`$ share of matrices.
   The [narrower dithers](moulin-unaided-three-rounds.md#5-narrower-dithers) meet another form of this condition, under a theorem of their own.
6. A dither has at most 21 draws and stays under $`2^{18}P`$. Its last weight $`\mathsf{a}`$ is at most the next weight of the chain, which keeps $`13.2\sigma'/\sigma \gt 1.9258`$ for the widths $`\sigma'`$ before and $`\sigma`$ after each draw.

### 2.1 Discrete Gaussians

Wide Gaussians are weighted sums of draws from one table for $`D_{13.2}`$. Put $`\varrho_k = e^{-k^2/(2 \cdot 13.2^2)}`$ and $`M_k = \lfloor 2^{128}\varrho_k/(1 + 2\sum_{j=1}^{155}\varrho_j)\rfloor`$, computed exactly, and $`\mathsf{tail}_k = M_k + \dots + M_{155}`$ for $`k = 1, \dots, 155`$.

**Gauss**(16 random bytes)
1. Read the bytes as a little-endian integer $`x`$.
2. Count the $`k`$ with $`\mathsf{tail}_k \gt \lfloor x/2 \rfloor`$, scanning the whole table.
3. Return the count, negated if $`x`$ is odd.

Let $`\mathsf{a}_1 = 1`$, $`\mathsf{a}_2 = 6`$ and $`\mathsf{a}_{i+1} = 7\mathsf{a}_i - \mathsf{a}_{i-1}`$. The distribution $`\mathsf{Chain}(m)`$ is $`\sum_{i \le m} \mathsf{a}_i G_i`$ for independent outputs $`G_i`$ of Gauss, and $`\mathsf{Chain}(m; \mathsf{a})`$ adds one more draw times $`\mathsf{a}`$. Its nominal width is 13.2 times the norm of the weights.

## 3. The key

### 3.1 Distribution

Each of the 2,816 coefficients of $`\mathbf{s}`$ is $`j_0 + 3 j_1`$ for two fresh trits. This is uniform on $`[-4, 4]`$, the distribution of FIPS 204 at $`\eta = 4`$.

A trit costs one opened cube. Since 3 divides $`P - 1`$ and 9 does not, a nonzero cube $`y`$ has the cube root $`y^{e}`$ for $`e = 3^{-1} \bmod (P-1)/3 = 3{,}661{,}460{,}056{,}747`$. Put $`\varsigma = 7^{(P-1)/3} = 15{,}615{,}747{,}618{,}011`$, a primitive cube root of unity.

**Trit**($`[a]`$ uniform, with $`[a^2]`$)
1. Open $`y = a^3`$. Abort unless $`y^{(P-1)/3} = 1`$.
2. Put $`[j] = ([a] y^{-e} - [a^2] y^{-2e})/(\varsigma - \varsigma^2)`$.

The value $`a y^{-e}`$ is a uniform cube root of unity given $`y`$, and step 2 maps $`1, \varsigma, \varsigma^2`$ to $`0, 1, -1`$. A [run](../code/calc/moulin/majority-engine.py) at the true $`P`$ confirms this in 50 of 50 trials.<sup>measured</sup>

The appendix gives a variant with another key distribution.

### 3.2 Autocorrelation and key test

The polynomial $`\Gamma' = \sum_{i \lt 5} s_i s_i^\ast + 16\sum_{i \ge 5} s_i s_i^\ast`$ is self-conjugate, so its coefficient 128 is zero and coefficients 0 to 127 fix it. Unaided Moulin keeps these 128 values with the key, and majority Moulin keeps them scaled. A parameter set scales them to $`\Gamma = g_1^2\Gamma' = \sum_i g^2 s_i s_i^\ast`$. The key *passes the key test* if

```math
\Gamma'_0 \le \mathsf{cap}_0 \qquad\text{and}\qquad \sum_{j=1}^{127} (\Gamma'_j)^2 \le \mathsf{cap}_1 .
```

Each inequality gives a shared bit, and only the two bits open. A key passes with chance 0.991.<sup>[computed](../code/calc/moulin/keys.py)</sup>

**TestBit**($`[x]`$, a public $`\mathsf{cap}`$, a mask $`[r]`$ of section 5.2 with its bits)
1. Open $`\tilde{x} = [x + r]_P`$.
2. Return $`[r \lt \tilde{x} + 1] - [r \lt [\tilde{x} - \mathsf{cap}]_P] + [\tilde{x} \lt \mathsf{cap}]`$, where the last term is public.

The result is 1 exactly if $`r`$ lies in the cyclic interval $`[\tilde{x} - \mathsf{cap}, \tilde{x}]`$, that is, if $`[x]_P \le \mathsf{cap}`$. A [run](../code/calc/moulin/majority-engine.py) on plain values confirms it in 10,000 of 10,000 trials, and a bound off by one fails it.<sup>measured</sup>

### 3.3 The public key

The matrix must be fixed after $`\mathbf{s}`$. So $`\rho`$ comes from a *late seed* $`\mathsf{sd}`$ of twelve uniform shared values, which opens only once $`\mathbf{s}`$ is bound: $`\rho = (\sum_{i \lt 10} \mathsf{sd}_i P^i) \bmod 2^{256}`$, as 32 little-endian bytes.

The product $`\bar{\mathbf{A}}\mathbf{s}`$ modulo $`P`$ is an integer vector, whose quotient by $`q`$ would show more than $`\mathbf{t}`$. A *quotient mask* $`\pmb{\kappa}`$ of 1,536 uniform 20-bit numbers hides it.

**OpenKey**
1. Take $`\mathbf{A} = \mathsf{ExpandA}(\rho)`$ by coefficient, centred modulo $`q`$.
2. Open the two test bits and $`\tilde{\mathbf{t}} = [\bar{\mathbf{A}}\mathbf{s} + q\pmb{\kappa}]_P`$.
3. Refuse the key unless both bits are 1 and every coefficient of $`\tilde{\mathbf{t}}`$ is below $`2^{20} q`$.
4. Put $`\mathbf{t} = \tilde{\mathbf{t}} \bmod q`$, $`(\mathbf{t}_1, \mathbf{t}_0) = \mathsf{Power2Round}(\mathbf{t})`$ and $`\mathsf{pk} = \mathsf{pkEncode}(\rho, \mathbf{t}_1)`$.

Each $`\tilde{\mathbf{t}}`$ that OpenKey accepts is at most as likely as $`\mathbf{t}`$ plus $`q`$ times a uniform 20-bit vector would be, so a forger gains nothing from it beyond $`\mathbf{t}`$.<sup>[proof](../proofs/moulin-signing.md)</sup> All of $`\mathbf{t}`$ is public, $`\mathbf{t}_0`$ included. OpenKey runs once on each $`\mathbf{s}`$, and a retry draws a fresh $`\mathbf{s}`$: a second opening under another matrix gives $`\mathbf{s}_1`$ by linear algebra.<sup>[computed](../code/experiments/attacks-moulin-majority/variants/rules-events.toml) on a key of the crate</sup>

## 4. The nonce

### 4.1 A block of four nonces

A *block* has $`n_B = 11{,}264 = 44 \cdot 256`$ coordinates and serves four attempts. It takes 22 signs and two products per coordinate. Its four nonces are not independent, and the rejection theorem takes all four as unseen. So if any attempt of a block meets the key or a message, no nonce of the block may open, before or after, not even that of a void or unused attempt.

**Block**
1. For each $`j \lt n_B`$ take a vector $`\mathsf{sg}_j`$ of 14 signs, and let $`\mathsf{nb}_j`$ be the sum of 7 bits.
2. Put $`[\mathsf{en}_j] = \frac12\langle \mathsf{wt}, \mathsf{sg}_j\rangle + \frac12\langle \mathsf{wt}', \mathsf{sg}_j\rangle \cdot \mathsf{nb}_j`$, with the weights below.
3. Put $`[\mathbf{x}'] = (\mathbf{H}_{44} \otimes \mathbf{H}_{256})[\mathsf{en}]`$.
4. Multiply each coordinate of $`\mathbf{x}'`$ by one more fresh sign.
5. Attempt $`i \lt 4`$ takes the 2,816 coordinates from $`2816 i`$ on as its nonce $`[\mathbf{x}]`$.

```text
wt  = (3619, -315, 3996, -16632, 12137, -2316, -488, 2319, -309, 406, -1354, -8323, -446, -3430)
wt' = (102, 745, 99, 3126, -2489, 877, 569, 242, 746, 718, 851, 1997, 727, 1440)
```

$`\mathbf{H}_{256}`$ is Sylvester's matrix, with entry $`(-1)^{\text{popcount}(i \wedge j)}`$. $`\mathbf{H}_{44}`$ is Paley's matrix of the first kind: entry $`(a, b)`$ is $`1`$ if $`a = b`$ or $`a = 0`$, else $`-1`$ if $`b = 0`$, else $`1`$ if $`b - a`$ is a nonzero square modulo 43 and $`-1`$ if not. Coordinate $`256a + i`$ has index $`a`$ in the first factor and $`i`$ in the second. The weights make the Hermite coefficients of degrees 4 to 8 of $`\mathsf{en}_j`$ nearly vanish, and $`\lvert x\rvert \le 11264 \cdot 33843 \lt P/2`$ always.<sup>[computed](../code/calc/moulin/hermite.py)</sup>

For each attempt the MPC also forms the product polynomial $`[u] = \sum_{i \lt 11} g x_i s_i^\ast`$.

### 4.2 From modulus $`P`$ to modulus $`q`$

Let the parties of $`S`$ hold additive shares $`\mathbf{x}^{(i)}`$, with $`\mathbf{x} = \mathbf{x}^{\mathrm{pub}} + \sum_i \mathbf{x}^{(i)} \bmod P`$ for a public term that may be zero. Each party acts alone.

**Lift**($`\mathbf{x}^{(i)}`$)
1. Draw the dither $`\mathbf{e}^{(i)}`$, each coefficient from its part's distribution in Table 2.
2. Put $`\bar{\mathbf{y}}^{(i)} = \lfloor (q [\Lambda \mathbf{x}^{(i)}]_P + \mathbf{e}^{(i)})/P \rceil \bmod q`$.
3. Put $`\mathbf{w}^{(i)} = \bar{\mathbf{A}}\bar{\mathbf{y}}^{(i)} \bmod q`$.
4. Keep $`\mathbf{y}^{(i)}`$, the first part. Output $`\mathsf{Pack}(\mathbf{w}^{(i)})`$, and erase the rest.

Since $`P \equiv 1 \pmod q`$, step 2 needs no division: modulo $`q`$ it equals $`\mathbf{e}^{(i)} + ((-q[\Lambda\mathbf{x}^{(i)}]_P - \mathbf{e}^{(i)}) \bmod^{\pm} P)`$. Everyone computes $`\bar{\mathbf{y}}^{\mathrm{pub}}`$ from $`\mathbf{x}^{\mathrm{pub}}`$ by step 2 with no dither. The shares of $`\Lambda\mathbf{x}`$ overshoot by a multiple of $`P`$, which step 2 turns into a multiple of $`q`$. So $`\bar{\mathbf{y}} = \bar{\mathbf{y}}^{\mathrm{pub}} + \sum_i \bar{\mathbf{y}}^{(i)}`$ equals $`\vartheta\mathbf{x}/2g + \sum_i \mathbf{e}^{(i)}/P`$ modulo $`q`$, up to a rounding error of at most $`\frac12`$ per term.

### 4.3 Packing the commitment

Only the top 14 bits of each coefficient travel. For $`w \in [0, q)`$ put $`\mathsf{rd}(w) = \lfloor (2^{15} w + q)/2q \rfloor \bmod 2^{14}`$.

- $`\mathsf{Pack}(\mathbf{w})`$ has 768 values, with $`\mathsf{rd}(w_{2j}) + 2^{21}\mathsf{rd}(w_{2j+1})`$ at place $`j`$. A sum $`\mathbf{W}`$ of up to 128 such vectors has no carry between the two fields and stays below $`P`$.
- $`\mathsf{Unpack}(\mathbf{W})`$ gives $`\tilde{\mathbf{w}} \in [0, 2^{14})^{1536}`$. It reads $`W_j \bmod 2^{14}`$ and $`\lfloor W_j/2^{21} \rfloor \bmod 2^{14}`$ at places $`2j`$ and $`2j+1`$, and adds $`\mathsf{rd}(\bar{\mathbf{A}}\bar{\mathbf{y}}^{\mathrm{pub}})`$ modulo $`2^{14}`$.

Sections 4.2 and 4.3, the size rule of Table 2 and Table 3 are those of unaided Moulin. [Majority Moulin](moulin-majority.md) departs from them in three points, in its section 7.2. There $`2f + 1`$ parties run step 2 of Lift on a uniform mask, each with $`1/(f+1)`$ of the dither's variance, so the small set serves all sizes. The result stays Shamir-shared modulo $`q`$. And $`\mathbf{w}`$ opens whole after the message, with $`\mathsf{rd}`$ applied once, to the sum.

## 5. Noise and mask

All values here are integers in the scale of $`6\sigma_x^2\theta`$. In units of $`6\sigma_x^2`$, $`P`$ is 5.81, $`\Omega`$ is 4.65 and a cell is 0.048.

### 5.1 Exponential noise

The binary digits of a geometric variable are independent biased bits. Take twelve numbers $`U_0, \dots, U_{11}`$ of 46 bits and four numbers $`V_0, \dots, V_3`$ of 31 bits, all from fresh bits. Put

```math
E = \sum_{i=0}^{10} 2^{31+i}\,[U_i \lt \mathsf{th}_i] \;+\; 2^{42}\bigl([U_{11} \lt \mathsf{th}_{11}] + [U_{11} \lt \mathsf{th}_{12}]\bigr) \;+\; \sum_{j=0}^{3} V_j .
```

The thresholds are $`\mathsf{th}_i = \lfloor 2^{46}/(1 + e^{2^i J/6\sigma_x^2}) \rceil`$ for $`i \le 10`$. With $`\varpi = e^{-2^{42}/6\sigma_x^2}`$, the last two round $`2^{46}(\varpi + \varpi^2)/(1 + \varpi + \varpi^2)`$ and $`2^{46}\varpi^2/(1 + \varpi + \varpi^2)`$.

```text
th_0..12 =  35171044321101, 35157716557195, 35131061056156, 35077750268263, 34971130405929,
            34757904388039, 34331561979729, 33479753327689, 31783118078596, 28444844837152,
            22182373592940, 14379542418763, 2514429550063
```

On $`[4J, \Omega)`$ the mass of $`E`$ at $`j`$ is $`\mathsf{c}_E e^{-j/6\sigma_x^2}`$ up to a factor $`1 \pm 2 \cdot 10^{-13}`$, with $`6\sigma_x^2 \mathsf{c}_E \approx 1.0108`$. It is at most that elsewhere, and zero outside $`[0, \Omega + 4J)`$.<sup>[computed](../code/calc/moulin/params.py)</sup>

### 5.2 Mask and cells

A *candidate* is a number $`r`$ of 44 fresh bits $`r_0, \dots, r_{43}`$. The MPC opens the bit $`[r \lt P]`$. An attempt makes two candidates and uses the first whose bit is 1, which is then uniform on $`[0, P)`$. If both bits are 0 the attempt is *void* and is dropped, with chance under 0.41%.<sup>[computed](../code/calc/moulin/params.py)</sup>

Cell $`j \lt 120`$ is the interval $`[2^{37} j, \min(2^{37}(j+1), P))`$. The MPC forms the one-hot bits $`[\mathsf{cell}_j] = [\lfloor r/2^{37} \rfloor = j]`$, which are linear in the 128 monomials in $`r_{37}, \dots, r_{43}`$. An attempt keeps $`[E + r]`$ as one value, and the 120 bits $`[\mathsf{cell}_j]`$.

## 6. The challenge

This step is public. Every party and the coordinator run it on $`\mu`$ and $`\tilde{\mathbf{w}}`$. An *offset* moves the nonce by one unit in two coefficients: $`\mathbf{o}_k = (X^{k \bmod 512}, X^{\lfloor k/512 \rfloor}, 0, 0, 0)`$ for $`k \lt 2^{13}`$. Offsets serve two ends. They move $`\mathbf{w}`$ away from the edges of the ranges of its high bits, which saves hints, and they give one nonce several candidate challenges.

**Pick**($`\mu`$, $`\tilde{\mathbf{w}}`$)
1. Let $`\mathbf{a}_0, \mathbf{a}_1`$ be the first two columns of $`\mathbf{A}`$, by coefficient. For each $`k \lt 2^{13}`$ put $`\mathbf{p}_k = \tilde{\mathbf{w}} + \mathsf{rd}(X^{k \bmod 512}\mathbf{a}_0) + \mathsf{rd}(X^{\lfloor k/512 \rfloor}\mathbf{a}_1) \bmod 2^{14}`$, with both products reduced to $`[0, q)`$ before rounding.
2. Score $`k`$ by $`\sum \max(0, \lvert a \bmod^{\pm} 1024\rvert - 390)^2`$ over the 1,536 entries $`a`$ of $`\mathbf{p}_k`$.
3. Sort by score and then by $`k`$, and take the first 16. For each in turn:
   1. $`\mathbf{w}_1 = \lfloor ((\mathbf{p}_k + 512) \bmod 2^{14})/1024 \rfloor`$.
   2. $`\tilde{c} = H(\mu \Vert \mathsf{w1Encode}(\mathbf{w}_1), 48)`$ and $`c = \mathsf{SampleInBall}(\tilde{c})`$.
   3. If $`\sum_{j=1}^{127} (cc^\ast)_j^2 \le \mathsf{cap}_c`$, return $`(k, \mathbf{w}_1, \tilde{c}, c)`$.
4. Return $`\bot`$. The attempt ends.

The product $`cc^\ast`$ is taken over the integers, and $`(cc^\ast)_0 = 49`$. The [code of this layer](../code/moulin/core) reads 256 bytes for SampleInBall. If they fall short, with chance under $`2^{-300}`$, it goes on with a $`c`$ of fewer entries. This is safe wherever $`v`$ takes $`(cc^\ast)_0`$ from that same $`c`$, as in section 7.1, since the test and the bound on the shift then stand. The test in step 3.3 is the *challenge filter*. With the key test it gives $`\lVert\pmb{\nu}\rVert \le B\sigma_x`$ by the Cauchy-Schwarz inequality.

## 7. The rejection test and the signature

### 7.1 One scalar

Gaussian rejection accepts with chance proportional to $`e^{\theta}`$, for $`\theta = -(2\langle\mathbf{x}, \pmb{\nu}\rangle + \lVert\pmb{\nu}\rVert^2)/2\sigma_x^2`$. Once $`c`$ is public, $`6\sigma_x^2\theta`$ is linear in $`[u]`$ and $`[\Gamma]`$. The parties open

```math
v = -12\Bigl(\sum_{j=0}^{255} c_j u_j + (cc^\ast)_0\,\Gamma_0 + 2\sum_{j=1}^{127} (cc^\ast)_j \Gamma_j\Bigr) + E + r \pmod P ,
```

which is $`6\sigma_x^2\theta + E + r`$. It is uniform, since $`r`$ is uniform and serves once.

### 7.2 The accept bit

**Admitted**($`v`$): for each cell $`j`$, with ends $`\mathsf{lo}_j = 2^{37}j`$ and $`\mathsf{hi}_j = \min(\mathsf{lo}_j + 2^{37}, P)`$,
1. put $`\mathsf{up} = [v - \mathsf{lo}_j]_P`$ and $`\mathsf{dn} = [v - \mathsf{hi}_j + 1]_P`$;
2. admit $`j`$ if $`W_{\mathrm{lo}} \le \mathsf{dn} \le \mathsf{up} \lt W_{\mathrm{hi}}`$.

The accept bit is $`[b] = \sum_{j \text{ admitted}} [\mathsf{cell}_j]`$. It is 1 exactly if $`v - r'`$ lies in the window for every $`r'`$ in the cell of $`r`$. So $`b = 1`$ exactly if $`6\sigma_x^2\theta + E`$, modulo $`P`$, lies in a set $`\mathcal{V}(v) \subseteq [W_{\mathrm{lo}}, W_{\mathrm{hi}})`$ that depends only on $`v`$. Put $`p_0(v) = \mathsf{c}_E\sum_{j \in \mathcal{V}(v)} e^{-j/6\sigma_x^2}`$. For $`-\theta_{\mathrm{cap}} \le \theta \le \theta_{\max}`$ the shifted set stays where $`E`$ is exponential, and $`\Pr[b = 1 \mid v] = p_0(v)e^{\theta}`$ up to a factor $`1 \pm 2^{-41}`$.<sup>[proof](../proofs/moulin-signing.md)</sup>

How $`\mathbf{z}`$ comes to open only if $`b = 1`$ is for the protocol to arrange. Unaided Moulin never opens $`b`$ by itself; majority Moulin opens it in a step of its own.

### 7.3 Assembly

Let party $`i`$ hold an additive share $`\mathbf{s}_1^{(i)}`$ of $`\mathbf{s}_1`$ modulo $`q`$. Its share of the response is $`\mathbf{z}^{(i)} = \mathbf{y}^{(i)} + c\mathbf{s}_1^{(i)} \bmod q`$.

**Assemble**($`\sum_i \mathbf{z}^{(i)}`$, pick $`(k, \mathbf{w}_1, \tilde{c}, c)`$)
1. $`\mathbf{z} = (\sum_i \mathbf{z}^{(i)} + \mathbf{o}_k + \mathbf{y}^{\mathrm{pub}}) \bmod^{\pm} q`$.
2. $`\mathbf{h} = [\mathsf{HighBits}(\mathbf{A}\mathbf{z} - c\mathbf{t}_1 2^d) \ne \mathbf{w}_1]`$, coefficient by coefficient.
3. Return $`\bot`$ if $`\mathbf{h}`$ has more than $`\omega`$ ones, or a coefficient of $`\mathbf{z}`$ lies outside $`(-\gamma_1, \gamma_1)`$.
4. Put $`\mathsf{sig} = \mathsf{sigEncode}(\tilde{c}, \mathbf{z}, \mathbf{h})`$. Return it if $`\mathsf{Verify\_internal}(\mathsf{pk}, M', \mathsf{sig})`$ accepts, and $`\bot`$ if not.

These last tests read only released values, so a failure here costs an attempt and reveals nothing further. The verifier meets $`\mathbf{A}\mathbf{z} - c\mathbf{t}_1 2^d = \mathbf{w} + \mathbf{A}\mathbf{o}_k - \mathbf{z}' + c\mathbf{t}_0`$, and the hint closes the gap. Anyone who sees $`\tilde{\mathbf{w}}`$ and $`\mathbf{z}`$ learns $`\mathbf{z}' = \mathbf{y}' + c\mathbf{s}_2`$ up to rounding, which is why the test covers both parts.

**Table 3. Chance that one honest attempt gives a signature**, with independent dithers at all signers, simulated on ideal nonces<sup>[computed](../code/calc/moulin/rates_long.py)</sup>

| signers | 3 | 7 | 17 | 40 | 67 | 100 | 128 |
|-|-|-|-|-|-|-|-|
| standard key | 0.579 | 0.577 | 0.567 | 0.526 | 0.504 | 0.450 | 0.353 |
| lopsided key (appendix) | 0.64 | | 0.62 | | 0.54 | | 0.43 |

The test alone accepts 0.591 of attempts in the small set and 0.531 in the large one.<sup>[computed](../code/calc/moulin/params.py)</sup> The other losses are void attempts, too many hints and the bound on $`\mathbf{z}`$; the last two grow with the summed dithers.

## 8. The ideal signing functionality

The functionality $`\mathcal{F}_{\mathrm{sign}}`$ holds one key. It states all that a run of the layer shows to an adversary who knows every share but those of one honest party $`i_0`$. Each attempt has at most one call of each of steps 4 to 6, in this order.

1. **KeyGen.** Draw $`\mathbf{s}`$ and $`\pmb{\kappa}`$. Once the first $`\mathsf{sd}`$ has fixed $`\rho`$, show the two test bits and $`\tilde{\mathbf{t}}`$. The key is *valid* if OpenKey accepts them.
2. **Convert**, once in each key generation and resharing. Take a 64-byte identifier $`\mathsf{id}`$ from the adversary. Draw 1,280 integers $`\mathsf{wm}`$ and 21 integers $`\mathsf{wb}_j`$ from $`\mathsf{Chain}(13)`$. Show $`\mathbf{s}_1 - \mathsf{wm}`$, then a uniform $`\mathsf{sd}`$ of twelve values, which gives weights $`\mathsf{cw}_j = G(\mathsf{id}, \mathsf{sd}, j) \in [-128, 128)^{1280}`$ for a random oracle $`G`$, and then $`\langle\mathsf{cw}_j, \mathbf{s}_1\rangle + \mathsf{wb}_j`$ for $`j \lt 21`$, all as integers.
3. **Block**, for a valid key, a parameter set and a set of void attempts that the adversary names. Draw four nonces $`\mathbf{x}`$ as one block and, for each attempt that is not void, $`E`$, a uniform $`r \lt P`$ and a dither $`\mathbf{e}`$.
4. **Open**, once all honest signers have agreed to sign $`M'`$ with this attempt. Take from the adversary $`\bar{\mathbf{y}}^{\mathrm{pub}}`$ and the parts $`\mathbf{x}^{\mathrm{kn}}`$ and $`\mathbf{W}^{\mathrm{kn}}`$ that are not those of $`i_0`$, all fixed before this call. Run Lift on $`\mathbf{x} - \mathbf{x}^{\mathrm{kn}}`$ with the dither $`\mathbf{e}`$, and show $`\mathbf{w}^{(i_0)}`$. The *true* sum is $`\mathbf{W} = [\mathsf{Pack}(\mathbf{w}^{(i_0)}) + \mathbf{W}^{\mathrm{kn}}]_P`$.
5. **Test.** Take any output $`c`$ of SampleInBall that passes the filter, and show $`v`$.
6. **Release**, only if Test took the $`c`$ of $`\mathsf{Pick}(\mu, \mathsf{Unpack}(\mathbf{W}))`$ on the true $`\mathbf{W}`$. Show $`b`$, and if $`b = 1`$ show $`\mathbf{y}^{(i_0)} + c\mathbf{s}_1 \bmod q`$.

A protocol that rounds the summed commitment once realises a second form of this functionality. There Open takes a vector $`\mathbf{w}^{\mathrm{kn}}`$ modulo $`q`$, Release asks for the pick on $`\mathsf{rd}(\mathbf{w}^{(i_0)} + \mathbf{w}^{\mathrm{kn}})`$, and Block takes $`\mathbf{x}^{\mathrm{kn}}`$ and shows the residues of Lift. The same theorem covers it, with prepared attempts counted in place of calls of Open in the factor for dithers.<sup>[proof](../proofs/moulin-signing.md#7-remarks)</sup> [Majority Moulin](moulin-majority.md) (its section 14) takes this form and also splits the dither among several honest parties, which [its proof](../proofs/moulin-majority.md) (section 4, step 3) turns into one.<sup>[Lean](../lean/MoulinMajority/Main.lean#L22 "MoulinMajority.simulation")</sup>

The adversary may set $`\mathbf{W}^{\mathrm{kn}}`$ and its own shares of $`\mathbf{z}`$ to anything. This spoils attempts, or shifts the $`\mathbf{z}`$ of a valid signature by a short vector that the adversary fixed before Open. In unaided Moulin each signer adds a whole dither, so in an honest run anyone can narrow down the number of signers from the width of $`\mathbf{z}`$. A forger against $`\mathcal{F}_{\mathrm{sign}}`$ gives a key-only forger against stock ML-DSA-65 with $`\mathbf{t}_0`$ known, and so solves MLWE or SelfTargetMSIS at the instances of ML-DSA-65. This holds for one KeyGen and at most $`2^{60}`$ calls of Open, at a loss that grows with the number of calls of Convert and is small up to $`2^{22}`$ of them.<sup>[proof](../proofs/moulin-signing.md)</sup>

## 9. What a protocol must guarantee

A protocol realises $`\mathcal{F}_{\mathrm{sign}}`$ only if it keeps the rules below. Each row pairs a rule with what fails when it is broken. The rules are necessary, not sufficient: each protocol needs a proof of its own.

| Rule | If it is broken |
|-|-|
| Signs, bits and trits are uniform, independent and used once. Each conversion has a uniform late seed of its own. | The rejection theorem, or the bound on a conversion, does not apply. |
| An opened square or cube that is zero, or not of its form, ends the run. | A sign or trit of another value biases the nonce or the key. |
| Each stream of random bytes serves one draw. The protocol names the streams. | Repeated bytes repeat dithers and masks. |
| $`\rho`$ opens after $`\mathbf{s}`$ is bound, and a key counts only if the opened $`\mathsf{sd}`$, test bits and $`\tilde{\mathbf{t}}`$ are true. | The key can depend on $`\mathbf{A}`$, or the coordinator puts a key of its own in place of $`\tilde{\mathbf{t}}`$.<sup>[measured on majority Moulin](../code/experiments/attacks-moulin-majority/variants/own-point.toml)</sup> |
| The weights of a conversion come from $`G`$ on the true $`\mathsf{sd}`$ and on an identifier that is fixed before $`\mathsf{sd}`$ opens. | They can follow the key, and a conversion shows more of $`\mathbf{s}_1`$. |
| Wide masks follow $`\mathsf{Chain}(13)`$, stay secret and serve once. | The conversion shows $`\mathbf{s}_1`$.<sup>[measured on majority Moulin, with masks of zero](../code/experiments/attacks-moulin-majority/variants/wide-masks.toml)</sup> |
| The message, $`\bar{\mathbf{y}}^{\mathrm{pub}}`$ and all other parts of $`\mathbf{W}`$ are fixed before the part of $`i_0`$ opens. | A rushing party can steer $`\mathbf{w}_1`$ and forge by a birthday match of challenges, on two lists of about $`2^{113}`$ hash calls each<sup>[measured, scaled](../code/experiments/attacks-moulin-majority/variants/own-point.toml)</sup> from challenges cut to 20 and 24 bits, on majority Moulin. |
| An attempt meets one message and one challenge, and is erased after it. | Two responses on one nonce give $`\mathbf{s}_1`$.<sup>[measured on majority Moulin](../code/experiments/attacks-moulin-majority/variants/message-and-challenges.toml)</sup> |
| The bit $`b`$ shows only if the opened $`\mathbf{W}`$ and $`v`$ are true, and no share of $`\mathbf{z}`$ shows unless also $`b = 1`$. | On a false $`v`$ the chance of $`b`$ follows $`\Gamma`$<sup>[proof](../proofs/moulin-signing-false-value.md#1-a-bit-on-a-chosen-value)</sup>: near the lower end of the window it moves from 0.954 to 0.952 over the lengths of shift that keys take.<sup>[computed](../code/calc/security/attacks-moulin-rejected-responses.py)</sup> A rejected response is [a noisy linear equation in the key](../proofs/moulin-signing-false-value.md#2-responses-with-no-test): it carries 2.4 times the shift $`c\mathbf{s}`$, and about $`2^{25}`$ of them give the key.<sup>[computed, scaled](../code/calc/security/attacks-moulin-rejected-responses.py)</sup> |
| Dithers follow their distribution and stay secret. | $`\mathbf{w}`$ depends on $`\mathbf{x}`$, so $`c`$ depends on the tested value. |
| All honest parties use the same $`\mathbf{A}`$, pick and public coefficients. | Sums show differences of shares, and under two matrices each nonce shows.<sup>[measured on majority Moulin](../code/experiments/attacks-moulin-majority/variants/key-in-each-task.toml)</sup> |
| Steps on secret values take time and memory paths that do not depend on them. | The coordinator sees the time of each reply. In unaided Moulin a draw by rejection may show which words it refused.<sup>[proof](../proofs/moulin-unaided-restarts.md#5-refused-words), Lemma 4</sup> |
| Each honest party forms $`c`$ itself, by Pick on its own $`\mu`$ and the $`\mathbf{W}`$ that was opened to it, and takes no challenge from another party. | A caller names the pick for a message that nobody approved, and an accepted attempt gives a signature on it. If the challenge is not even tested for its form, one response gives the key, with chance at least $`2^{-17}`$ by a loose bound, although the hidden test runs: $`P \equiv 1 \pmod q`$, so the constant $`930{,}000\,P`$ is 0 in the test and 930,000 in $`\mathbf{z}`$.<sup>[Lean](../lean/Moulin/IdealSigner/Broken/Main.lean "Moulin.IdealSigner.Broken.Main.falls")</sup> |

Test vectors for the chains of Gauss, the Hadamard matrix, step 2 of Lift on the first part, $`\mathsf{rd}`$, Pick, the factors of $`v`$ and Admitted are in [code/moulin/core/vectors](../code/moulin/core/vectors). The other algorithms have no vectors of their own. The vectors of the protocols, such as [those of unaided Moulin](../code/moulin/unaided/vectors), pin them inside programs, sessions and runs.

## Appendix: the variant with a lopsided key

A coefficient of $`\mathbf{s}_1`$ is $`\frac12(\pm1\pm2\pm4\pm8\pm15)`$ and one of $`\mathbf{s}_2`$ is $`\frac12(\pm1\pm1\pm2\pm2)`$, on fresh signs, with variances 77.5 and 2.5. More attempts pass. The public key is then an MLWE sample at this distribution, which puts the variant on rung 3 (MLWE at a distribution other than the standard's): we know no reduction to it from the instance of ML-DSA-65. The two parameter sets have different ratios $`g_2/g_1`$, so here $`\Gamma' = \Gamma/g_1^2`$ depends on the set, the stored share holds $`\Gamma`$ itself, and a key keeps one set for life.

**Table 4. Parameter sets for the lopsided key**<sup>[computed](../code/calc/moulin/params_lopsided.py)</sup>

| Symbol | up to 32 signers | up to 128 signers |
|-|-|-|
| $`g_1, g_2`$; $`\Lambda_1, \Lambda_2`$ | 4, 20; 245,760, 49,152 | 5, 30; 196,608, 32,768 |
| $`\mathsf{cap}_0`$; $`\mathsf{cap}_1`$ | 205,062; 2,441,406,250 | 250,040; 3,600,000,000 |
| $`B`$ | 0.04283114 | 0.05908816 |
| $`W_{\mathrm{lo}}`$; $`W_{\mathrm{hi}}`$ | 1,101,273,326,709; 11,154,463,868,027 | 1,516,013,002,906; 10,380,283,139,127 |
| dither, first part | $`\mathsf{Chain}(20; 715 \cdot 2^{44})`$ | $`\mathsf{Chain}(20; 508 \cdot 2^{44})`$ |
| dither, second part | $`\mathsf{Chain}(19; 925 \cdot 2^{41})`$ | $`\mathsf{Chain}(19; 830 \cdot 2^{41})`$ |
