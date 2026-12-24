# Moulin: the lighter layer

A second signing layer for Moulin in the honest-majority setting is specified here. It covers the distributions, the test on two challenges and the assembly of an ML-DSA-44, ML-DSA-65 or ML-DSA-87 signature in standard form, one that the unmodified FIPS 204 verifier accepts. The text is meant for those implementing [Moulin on a quorum and chained Moulin](moulin-quorum.md), and it takes the form of changes to [the signing layer](moulin-signing.md), whose notation it uses. Values are shared, multiplied, opened and released as those documents define. The design is explained in [the idea page](../ideas/test-hidden/moulin-lighter-layer.md), and the claims are given in [the proof](../proofs/moulin-lighter-layer.md).

A batch prepares a *block* of 32 nonces, and separately it prepares *kits*, each holding the noise, masks and cells for one test. The opening of the commitments precedes the message. Following the message, a late coin shifts each commitment, each nonce is given two challenges chosen by public code, and two scalars are opened. Then a verdict indicates which challenge is answered, or that none is. On any point of conflict, the byte-format files listed in section 9 prevail over this text, and the Lean files cited in their first lines prevail over the byte-format files.

## 1. Conventions

Section 1 of the signing layer holds, with $`(k, \ell)`$, $`\eta`$, $`\tau`$, $`\beta`$, $`\gamma_1`$, $`\gamma_2`$, $`\omega`$ and the length of $`\tilde{c}`$ from the parameter set. A vector shaped like $`\mathbf{s}`$ has $`\bar{d} = d_1 + d_2`$ coefficients: $`d_1 = 256\ell`$ in its first part and $`d_2 = 256k`$ in its second. A committee has at most 128 parties. At most $`f`$ are corrupt, with $`1 \le f \le 63`$, and $`2f + 1`$ parties round. Gauss and $`\mathsf{Chain}`$ are those of section 2.1 there. The layer needs no trits. For self-conjugate $`a`$ put $`\lVert a \rVert_\circ^2 = \sum_{j=1}^{127} a_j^2`$. For a list $`\mathsf{l}`$ of integers, $`\mathsf{above}(\mathsf{l}, x)`$ is the number of its entries that exceed $`x`$.

## 2. Parameters

**Table 1. Common constants**

| Symbol | Value | Role |
|-|-|-|
| $`P`$ | $`1944q + 1 = 16{,}291{,}530{,}649`$ | prime of 34 bits; $`P - 1 = 2^3 3^5 q`$ |
| block | 32 nonces | section 4; no other size is defined |
| $`J`$, $`J'`$ | $`2^{23}`$, $`2^{27}`$ | fine and coarse step of the noise |
| cells | 122 of width $`J'`$ | partition of $`[0, P)`$ by the top 7 of 34 bits |
| offsets | $`2^{13}`$, of which 32 are hashed | section 6 |
| wide masks | $`\mathsf{Chain}(9; 9{,}437{,}184)`$ | section 3.3 |

**Table 2. Parameter sets**<sup>Lean, but for the last two rows: [65](../machine/shared/all/lean/Model/Lighter/Rows.lean "Lighter.row65p"), [87](../machine/quorum-87/lean/Model/Lighter/Rows87p.lean "Lighter.row87p"), [44](../machine/chained-44/lean/Model/Lighter/Rows44p.lean "Lighter.row44p")</sup>

| Symbol | ML-DSA-44 | ML-DSA-65 | ML-DSA-87 |
|-|-|-|-|
| scales $`g_1, g_2`$ | 9, 18 | 2, 9 | 2, 12 |
| lifts $`\Lambda_1, \Lambda_2`$ | 108, 54 | 486, 108 | 486, 81 |
| unit $`\Theta`$ | 10,951,958,528/3 | 4,405,800,960 | 4,822,802,432 |
| dither ratios $`\alpha_1, \alpha_2`$ | 1, 1/4 | 9/2, 1/4 | 4, 1/4 |
| signs of a coordinate | 12, 14 | 9, 14 | 9, 14 |
| $`\mathsf{cap}_0`$; $`\mathsf{cap}_1`$ | 58,086; 301,269,196 | 114,679; 1,045,557,020 | 58,701; 219,442,995 |
| $`\mathsf{cap}'_0`$; $`\mathsf{cap}'_1`$ | 2,224; 848,000 | 9,204; 11,500,000 | 3,822; 1,434,000 |
| $`\mathsf{cap}_c`$; $`\mathsf{cap}_+`$ | 930; 5,744,075 | 1,450; 13,984,475 | 2,200; 8,514,670 |
| $`n_{\mathrm{live}}`$; $`n_F`$ | 150; 27 | 162; 44 | 152; 36 |
| window $`W_{\mathrm{lo}}`$ | 1,546,657,819 | 2,657,569,003 | 2,149,932,420 |
| window $`W_{\mathrm{hi}}`$ | 5,496,951,294 | 9,000,416,779 | 7,385,635,176 |
| values $`m_1`$ of a coefficient of $`\mathbf{w}_1`$; margin | 44; 331 | 16; 390 | 16; 390 |
| bytes read by SampleInBall | 256 | 256 | 384 |

The value $`m_1`$ is the standard's $`(q - 1)/2\gamma_2`$. The margin ([390](../machine/shared/quorum/lean/Model/Sign/Pack.lean), [331](../machine/chained-44/lean/Model/Sign/Pack.lean)) and the count of bytes ([256](../machine/quorum-65/lean/Model/Problems.lean), [384](../machine/quorum-87/lean/Model/Problems.lean)) are chosen constants, and stand in the models of the programs. The scales and lifts satisfy $`2 g_i q \Lambda_i + 1 = P`$. A coordinate of part $`i`$ of the shared nonce $`\mathbf{x}`$ has variance exactly $`2 g_i\Theta`$, the nonce of the signature is about $`\mathbf{x}/2g`$, and the key shifts $`\mathbf{x}`$ by $`2gc\mathbf{s}`$. Put $`\Theta' = (1 - 1/P)\Theta`$. A key serves one layer and one column for life. No description of a committee names them, so [the caller keeps this](moulin-quorum.md#12-duties). A changed constant takes [new kind bytes, secrets and keys](moulin-quorum.md#75-rules-that-no-test-enforces) and, above the last two rows, new [certificates in the proof](../proofs/moulin-lighter-layer.md#8-what-lean-covers).

## 3. The key

### 3.1 Distribution

Each coefficient of $`\mathbf{s}`$ is uniform on $`[-\eta, \eta]`$, drawn from fresh bits.

- *$`\eta = 4`$.* For a pair of bits $`(b_0, b_1)`$, open $`b_0 b_1`$, and end the run unless it is 0 or 1. Keep the pair if it is 0, and put $`j = b_0 - b_1`$. Two such digits give $`3j + j'`$.
- *$`\eta = 2`$.* For three bits, open $`b_2(b_0 + b_1)`$, and end the run unless it is 0, 1 or 2. Keep them if it is 0, and take $`b_0 + 2b_1 + 4b_2 - 2`$.

### 3.2 Autocorrelation and key test

Put $`\Gamma = \sum_i g\, s_i s_i^\ast`$ over all $`\ell + k`$ polynomials, each with the scale of its part, and $`\Gamma' = \sum_{i \lt \ell} s_i s_i^\ast`$. Both, and their caps, differ from those of the signing layer. The stored share holds coefficients 0 to 127 of $`[\Gamma]`$. The key *passes the key test* if

```math
\Gamma_0 \le \mathsf{cap}_0, \qquad \lVert\Gamma\rVert_\circ^2 \le \mathsf{cap}_1, \qquad \Gamma'_0 \le \mathsf{cap}'_0, \qquad \lVert\Gamma'\rVert_\circ^2 \le \mathsf{cap}'_1 .
```

The second sum can pass $`P`$, so it is tested in steps. Run TestBit of the signing layer, each time with a mask of its own that is uniform on $`[0, P)`$, on these 73 values in order:

1. $`\Gamma_0`$, against $`\mathsf{cap}_0`$;
2. $`\xi_j = \Gamma_j^2 + \Gamma_{128-j}^2`$ for $`j = 1, \dots, 63`$ and $`\xi_{64} = \Gamma_{64}^2`$, then the sums of $`\xi_j`$ over 1 to 15, 16 to 30, 31 to 45, 46 to 60 and 61 to 64, then the sum of all, each against $`\mathsf{cap}_1`$;
3. $`\Gamma'_0`$ and $`\lVert\Gamma'\rVert_\circ^2`$, against their caps.

Open only the sum of the first 37 bits and the sum of the other 36. Both sums are full exactly if the key passes.<sup>Lean: [65](../machine/quorum-65/lean/Model/LK/Test.lean "testSum_iff"), [87](../machine/quorum-87/lean/Model/LK/Test.lean "testSum_iff"), [44](../machine/chained-44/lean/Model/LK/Test.lean "testSum_iff")</sup> A key that fails is dropped, and a retry draws a fresh $`\mathbf{s}`$.

### 3.3 The public key

There is no quotient mask. All of $`\mathbf{s}`$ moves to the modulus $`q`$, and $`\mathbf{t}`$ opens there. Let $`n_V`$ be the number of rows of the test, 86 in Moulin on a quorum and 49 in chained Moulin. (In Lean these counts stand in the type `VB` of [each](../machine/quorum-65/lean/Model/Cons.lean) [program](../machine/chained-65/lean/Model/Cons.lean), and the field `nV` of the parameter sets is read only by a range condition in `Level.Ok`.) The names $`\mathbf{e}`$, $`\mathbf{v}_j`$ and $`\hat{\mathbf{s}}`$ are local to OpenKey, Key, Convert and their rules. Take uniform $`[\mathsf{bl}]`$ modulo $`P`$ ($`n_V`$ blinds), and uniform $`[\hat{\mathbf{s}}]`$, $`[\hat{\mathsf{bl}}]`$ modulo $`q`$.

**OpenKey**
1. Each party draws $`\bar{d} + n_V`$ wide masks. With $`\mathsf{wm}`$ their sum, open $`\mathbf{e} = (\mathbf{s}, \mathsf{bl}) - \mathsf{wm}`$ modulo $`P`$ and $`\mathbf{e}' = \mathsf{wm} - (\hat{\mathbf{s}}, \hat{\mathsf{bl}})`$ modulo $`q`$, as padded sums. Put $`\mathbf{u}^{\mathrm{cv}} = (\mathbf{e} \bmod^{\pm} P) + \mathbf{e}' \bmod q`$ on the first $`\bar{d}`$ places.
2. Once all honest parties hold the same $`\mathbf{e}`$ and $`\mathbf{e}'`$, open the late seed $`\mathsf{sd}`$ of twelve uniform values modulo $`P`$. Put $`\rho = (\sum_{i \lt 12} \mathsf{sd}_i P^i) \bmod 2^{256}`$ as 32 little-endian bytes and $`\mathbf{A} = \mathsf{ExpandA}(\rho)`$, and expand $`n_V`$ uniform rows $`\mathbf{v}_j \in [-8, 7]^{\bar{d}}`$ from the run's identifier and $`\mathsf{sd}`$.
3. Once all honest parties hold the true $`\mathsf{sd}`$, open $`\bar{\mathbf{A}}\hat{\mathbf{s}}`$ modulo $`q`$, the two sums of section 3.2, $`o_j = \langle\mathbf{v}_j, \mathbf{s}\rangle + \mathsf{bl}_j`$ modulo $`P`$ and $`o'_j = \langle\mathbf{v}_j, \hat{\mathbf{s}}\rangle + \hat{\mathsf{bl}}_j`$ modulo $`q`$.
4. Refuse the key unless it passes the key test and, for each $`j`$, $`((o_j - e_{\bar{d}+j}) \bmod^{\pm} P) = o'_j + e'_{\bar{d}+j} + \langle\mathbf{v}_j, \mathbf{u}^{\mathrm{cv}}\rangle`$ modulo $`q`$.
5. Put $`\mathbf{t} = \bar{\mathbf{A}}\hat{\mathbf{s}} + \bar{\mathbf{A}}\mathbf{u}^{\mathrm{cv}}`$ and form $`\mathsf{pk}`$ as in the signing layer. Keep $`[\mathbf{s}]`$ and $`[\Gamma]`$ modulo $`P`$, and the first part of $`[\hat{\mathbf{s}}] + \mathbf{u}^{\mathrm{cv}}`$ as $`[\mathbf{s}_1]`$ modulo $`q`$.

OpenKey runs once on each $`\mathbf{s}`$. A resharing moves the three kept sharings and converts nothing.

## 4. The nonce

### 4.1 A block of 32 nonces

The two parts are drawn apart. Part $`i`$ has $`n_i = 32 d_i`$ coordinates, and nonce $`a \lt 32`$ takes those from $`d_i a`$ on.

**Block**, for each part
1. For each $`j \lt n_i`$ take a vector $`\mathsf{sg}_j`$ of fresh signs, one for each weight below, and let $`\mathsf{ns}_j`$ be the sum of four more.
2. Put $`[\mathsf{en}_j] = \frac14\langle\mathsf{wt}, \mathsf{sg}_j\rangle + \frac14\langle\mathsf{wt}', \mathsf{sg}_j\rangle \cdot \mathsf{ns}_j`$, which is an integer.
3. Put $`[\mathbf{x}'] = (\mathbf{C} \otimes \mathbf{H})[\mathsf{en}]`$.
4. Multiply each coordinate of $`\mathbf{x}'`$ by one more fresh sign. The result is this part of the 32 vectors $`\mathbf{x}`$.

```text
44, part 1  wt  = (-2888, -2838, -552, -2030, -1452, -1718, 322)
            wt' = (-683, -459, 662, -54, -146, -94, -614)
    part 2  wt  = (2198, 3044, -2926, 1730, -1294, -1778, 2698, 184, 1560)
            wt' = (280, -1528, -102, 394, 1305, -392, 688, -941, 436)
65, part 1  wt  = (-1648, 1470, 228, -382)
            wt' = (-273, 360, 297, 400)
    part 2  wt  = (1392, 1940, -1852, 1094, -818, -1104, 1722, 104, 986)
            wt' = (177, -966, -64, 250, 833, -243, 441, -597, 279)
87, part 1  wt  = (-1500, 1200, 140, -312)
            wt' = (-224, 394, 178, 396)
    part 2  wt  = (1458, 2030, -1940, 1140, -854, -1146, 1802, 106, 1036)
            wt' = (186, -1014, -65, 263, 871, -255, 458, -623, 293)
```

$`\mathbf{C}`$ is a Hadamard matrix of order $`n_C`$, given by one integer for each row: entry $`(a, b)`$ is $`-1`$ if bit $`b`$ of row $`a`$ is set, and 1 if not. $`\mathbf{H}`$ is Sylvester's matrix of order $`n_i/n_C`$. Coordinate $`j`$ has index $`\lfloor j n_C/n_i \rfloor`$ in the first factor and $`j \bmod (n_i/n_C)`$ in the second. For both parts at ML-DSA-44 and for part 2 at ML-DSA-87, $`n_C = 1`$ and $`\mathbf{C} = (1)`$.

```text
65, part 1 (20)  0, 649753, 250931, 501861, 1003721, 958867, 869159, 689743, 330911, 661821,
                 275067, 550133, 51691, 103381, 206761, 413521, 827041, 605507, 162439, 324877
65, part 2 (12)  0, 2953, 1811, 3621, 3147, 2199, 303, 605, 1209, 2417, 739, 1477
87, part 1 (28)  2, 178956971, 51376328, 161831534, 205505312, 110455226, 16714892, 173385446,
                 66859568, 156670874, 267438272, 89812586, 264446732, 90814886, 252480572,
                 94824086, 204615932, 110860886, 13157372, 175008086, 52629488, 163161434,
                 210517952, 115774826, 36765452, 194663846, 147061808, 241784474
```

The 32 nonces are not independent, and the proof treats all of them as unseen. If any nonce of a block meets the key or a message, no nonce of that block may be opened, before or after, and this includes unused ones.

For each nonce the MPC also forms $`[u] = \sum_i x_i s_i^\ast`$, with no scale. Since 512 does not divide $`P - 1`$, a product $`ab^\ast`$ modulo $`X^{256} + 1`$ is read from the 648 values $`a(\varsigma^j)\,b(\varsigma^{-j})`$, for $`\varsigma = 14{,}924{,}693{,}152`$ of order 648: interpolate them to $`\sum_m \lambda_m X^m`$ modulo $`X^{648} - 1`$, and take $`\lambda_m - \lambda_{m+392}`$ as coefficient $`m \lt 256`$.

### 4.2 From modulus $`P`$ to modulus $`q`$

Rounding is that of [majority Moulin, section 7.2](moulin-majority.md#72-rounding-from-p-to-q): $`2f + 1`$ parties round a uniform mask, and the result $`\bar{\mathbf{y}}`$ stays shared modulo $`q`$. It runs with the prime, lifts and length of this file, audits 8 of 40 pairs as the packed batch does, and takes another dither. On part $`i`$ put

```math
\mathsf{sq} = \Bigl\lceil \frac{\alpha_i \Theta P^2}{13.2^2 \cdot 2g_i (f + 1)} \Bigr\rceil ,
```

and take $`\mathsf{Chain}(n_0; \mathsf{a})`$ by the rule there, with $`\mathsf{a}`$ positive. So any $`f + 1`$ dithers, over $`P`$, have at least $`\alpha_i`$ times the variance of $`\mathbf{x}/2g`$. The batch opens $`\mathbf{w} = \bar{\mathbf{A}}\bar{\mathbf{y}}`$ whole.

## 5. A kit

A kit serves the two tests of one nonce, one on each *side*. All values are integers, in steps of which $`\Theta'`$ make one unit of [the log-ratio](../proofs/moulin-lighter-layer.md#the-test). Two tables hold cut points in units of $`2^{-50}`$, rounded to the nearest integer:

```math
F_m = \bigl\lfloor n_{\mathrm{live}} 2^{42} e^{-mJ'/\Theta'} \bigr\rceil \quad (m \lt n_F), \qquad
A_m = \Bigl\lfloor 2^{50}\,\frac{1 - e^{-(m+1)J/\Theta'}}{1 - e^{-J'/\Theta'}} \Bigr\rceil \quad (m \lt 15).
```

The files linked at Table 2 list them.<sup>[computed](../code/calc/moulin/lighter-layer.py)</sup>

**Kit** (356 fresh bits)
1. Take a number $`U`$ of 50 bits. Put $`U_1 = U`$ and $`U_2 = 2^{50} - 1 - U`$.
2. For each side $`s = 1, 2`$ take a number $`U'_s`$ of 50 bits, three numbers $`V_{s,0}, V_{s,1}, V_{s,2}`$ of 23 bits and a mask $`r_s`$ of 34 bits.
3. Put $`\mathsf{live}_s = [U_s \lt F_0]`$ and

```math
E_s = J'\bigl(\mathsf{above}(F, U_s) - 1\bigr) + J\bigl(15 - \mathsf{above}(A, U'_s)\bigr) + V_{s,0} + V_{s,1} + V_{s,2} .
```

4. Open the bits $`[r_s \lt P]`$, and end the run unless each is 0 or 1. Drop the kit unless both are 1.
5. Keep, for each side, $`[E_s + r_s]`$ as one value and the 122 bits $`[\mathsf{cell}_{s,j}] = \mathsf{live}_s \cdot [\lfloor r_s/J' \rfloor = j]`$.

Any exact circuit serves. No two cut points of $`F`$ share their top 8 bits, and none of $`A`$ their top 4. So the one-hot bits of the top of a number select one cut point and the count above it, and one comparison on the low bits ends the count.<sup>[Lean](../machine/quorum-65/lean/Model/LC/Coin.lean "countU, countA")</sup>

## 6. Two challenges

This step is public. For $`w \in [0, q)`$ put $`\mathsf{rd}(w) = \lfloor (2048 m_1 w + q)/2q \rfloor \bmod 1024 m_1`$. The protocol gives each listed nonce a *late shift* $`\mathbf{d}`$, a vector of $`\ell`$ polynomials that has 512 uniform bits as the coefficients of polynomials 2 and 3 and is zero elsewhere.

**PickTwo**($`\mu`$, $`\mathbf{w}`$, $`\mathbf{d}`$)
1. Put $`\tilde{\mathbf{w}} = \mathsf{rd}((\mathbf{w} + \mathbf{A}\mathbf{d}) \bmod q)`$. Form $`\mathbf{p}_k`$ and its score for each $`k \lt 2^{13}`$ as in steps 1 and 2 of Pick, over all $`d_2`$ entries, with this $`\mathsf{rd}`$, offsets of $`\ell`$ polynomials, the modulus $`1024 m_1`$ and the margin of Table 2 in place of 390.
2. Sort by score and then by $`k`$, and take the first 32. For each put $`\mathbf{w}_1 = \lfloor ((\mathbf{p}_k + 512) \bmod 1024 m_1)/1024 \rfloor`$, and hash it to $`\tilde{c}`$ and $`c`$ as in the standard.
3. If two of the 32 strings $`\mathbf{w}_1`$ are equal, return $`\bot`$.
4. Keep, in order, each $`c`$ with $`\tau`$ nonzero coefficients and $`\lVert cc^\ast \rVert_\circ^2 \le \mathsf{cap}_c`$.
5. For each kept $`c`$ in order, and for each earlier kept $`c'`$ in order, put $`a = (c' + c)(c' + c)^\ast`$ and $`\zeta = \mathsf{cap}_+ - a_0\mathsf{cap}_0`$. If $`\zeta \ge 0`$ and $`4\,\mathsf{cap}_1\lVert a \rVert_\circ^2 \le \zeta^2`$, return $`c_1 = c'`$ and $`c_2 = c`$, each with its $`k`$, $`\mathbf{w}_1`$ and $`\tilde{c}`$.
6. Return $`\bot`$.

Products are taken over the integers. Step 5 is the *pair test*. SampleInBall reads the bytes of Table 2, and a $`c`$ that they do not fill is dropped in step 4.

## 7. The test and the signature

If all nonces of a list have a pair, each takes the fresh kit that the list names. Otherwise nothing opens, and all are spent. For each nonce and $`s = 1, 2`$ the parties open, in one round,

```math
v_s = -\Bigl(\sum_{j=0}^{255} c_{s,j} u_j + (c_sc_s^\ast)_0\,\Gamma_0 + 2\sum_{j=1}^{127} (c_sc_s^\ast)_j \Gamma_j\Bigr) + E_s + r_s \pmod P .
```

Admitted is that of section 7.2 of the signing layer, with $`J'`$ for $`2^{37}`$. Put $`[b_s] = \sum [\mathsf{cell}_{s,j}]`$ over the cells that $`v_s`$ admits. The *verdict* is $`[b] = [b_1] - [b_2]`$. It names $`c_1`$ if $`b = 1`$, $`c_2`$ if $`b = -1`$, and none if $`b = 0`$. Only the first place of the list with $`b \ne 0`$ answers, and no verdict behind it shows.

Take $`\hat{\mathbf{y}}`$ and $`\bar{\mathbf{y}}^{\rm pub}`$ from majority Moulin's section 7.2. A party's share of the response to $`c_s`$ is the first part of its share of $`\hat{\mathbf{y}}`$, plus $`c_s`$ times its share of $`[\mathbf{s}_1]`$ modulo $`q`$, both of degree $`f`$. Interpolate $`f + 1`$ shares at 0, and run Assemble of section 7.3 of the signing layer on the result, the first part of $`\bar{\mathbf{y}}^{\rm pub}`$ and the pick of $`c_s`$, with $`\mathbf{d}`$ added in step 1. At ML-DSA-87 the message $`M'`$ is not empty, as in both signing functions of the standard.

## 8. The ideal signing functionality

$`\mathcal{F}_{\mathrm{light}}`$ holds one key and, if it passes the key test, states what a run reveals of it beyond uniform values.<sup>Lean: [steps 1 and 2](../machine/quorum-65/lean/Model/Fun.lean "E2E.FKey.kr"), [3 to 6](../machine/shared/all/lean/Model/Lighter/StarDef.lean "Lighter.Layer.stepS")</sup> The game counts a key that fails [as a loss](../machine/quorum-65/lean/Model/PF2/Defs.lean "E2E.PF2.StLow") for the adversary, so a protocol never signs under it. The two sums then reveal how many of its tests fail. A call outside these rules gets no answer, and in steps 1 and 2 it ends the game as a loss for the adversary.

1. **Key**, once. Draw $`\mathbf{s}`$, $`\mathsf{sd}`$ and $`\bar{d} + n_V`$ wide masks $`\mathsf{wm}`$, those of one honest party. Show $`\mathbf{s} - \mathsf{wm}`$ on the first $`\bar{d}`$ places, as integers, and $`\mathsf{sd}`$. Take a shift $`\mathbf{e}^{\mathrm{adv}}`$ modulo $`q`$, and then show $`\bar{\mathbf{A}}\mathbf{s}`$. The public key is that of $`\mathbf{t} = \bar{\mathbf{A}}(\mathbf{s} + \mathbf{e}^{\mathrm{adv}})`$.
2. **Convert**, once, after $`\mathsf{sd}`$ shows. Take $`n_V`$ rows $`\mathbf{v}_j \in [-8, 7]^{\bar{d}}`$, and show the integers $`\langle\mathbf{v}_j, \mathbf{s}\rangle + \mathsf{wm}_{\bar{d}+j}`$.
3. **Block**, after Key. Take $`1 \le f \le 63`$ and known parts $`\mathbf{x}^{\mathrm{kn}}`$. Draw a block. Round each $`\mathbf{x} - \mathbf{x}^{\mathrm{kn}}`$ as $`f + 1`$ parties do, to $`\bar{\mathbf{y}}`$, and show $`\bar{\mathbf{A}}\bar{\mathbf{y}}`$. All 32 nonces are free.
4. **List.** Take $`\mu`$ and 1 to 20 distinct free nonces, each with a vector $`\mathbf{w}^{\mathrm{kn}}`$. They are no longer free, and $`\mu`$ counts as signed. Draw and show a late shift for each, and run PickTwo on $`\bar{\mathbf{A}}\bar{\mathbf{y}} + \mathbf{w}^{\mathrm{kn}}`$. If one has no pair, the list ends.
5. **Test**, once for a list. Draw a kit for each nonce, and show all $`v_s`$.
6. **Release**, once, after Test. Show the first place with a verdict other than 0, this verdict, and $`\mathbf{y} + c_s\mathbf{s}_1 \bmod q`$ for the challenge that it names. The nonces at later places are free again. If there is no such place, show that.

[The theorem on forgery](../proofs/moulin-lighter-layer.md#3-the-theorem-on-forgery) takes lists of one to three nonces of one block, in the order stated there, and at most 24 lists for a block.

## 9. What a protocol must guarantee

Rows 1 to 3, 11 and 12 of [section 9 of the signing layer](moulin-signing.md#9-what-a-protocol-must-guarantee) hold, without the words on trits and cubes. The rows below replace rows 4 to 10. All are necessary, and not sufficient. A batch is *keyed* if an honest party sends in it a value formed from one of the three kept sharings, and the rules on keyed batches hold before this message and after it. Each batch that meets a message is keyed.

| Rule | If it is broken |
|-|-|
| $`\rho`$ opens after $`\mathbf{s}`$ is bound and checked. A key counts only if $`\mathsf{sd}`$, $`\bar{\mathbf{A}}\hat{\mathbf{s}}`$, both sums and all $`o_j`$, $`o'_j`$ are true. | The key depends on $`\mathbf{A}`$, or the coordinator puts in a key of its own. |
| All honest parties hold the same $`\mathbf{e}`$ and $`\mathbf{e}'`$ before any honest share of $`\mathsf{sd}`$ can be read, and the true $`\mathsf{sd}`$ before any share of step 3. | The cheaters shift $`\mathbf{e}'`$ to pass each row and choose $`\mathbf{t}`$, or open $`\hat{\mathbf{s}}`$ under two matrices. |
| The rows $`\mathbf{v}_j`$ come from a random oracle on the true $`\mathsf{sd}`$ and an identifier fixed before it. | A shift passes step 4. |
| Wide masks follow Table 1. They, the blinds, $`\hat{\mathbf{s}}`$ and the masks of the key test serve once and stay secret, and all but the kept sharings are erased. | OpenKey reveals $`\mathbf{s}`$, or the key test its 73 values. |
| Each place of each list has a uniform late shift of its own. No honest share of the coin can be read until more than $`f`$ parties have approved the message, and so many holders have marked coin and nonces that no other message, list or $`\mathbf{w}`$ can meet the coin, or a nonce before it is free again. | The commitments are public, so the coordinator chooses among challenges. |
| A list takes distinct free nonces only, for one message. In a list a nonce meets one shift, one pair and one kit, the same at all honest parties. | A nonce is tested until it passes. |
| Each nonce takes a rounding pair of its own that is never audited. In a keyed batch no value of a kit (but for the two bits of its step 4), sign, $`\mathsf{en}`$, $`\mathbf{x}'`$, $`\mathbf{x}`$, $`u`$ or mask of the key opens, nor $`\hat{\mathbf{x}}`$ or $`\hat{\mathbf{y}}`$ of a rounding pair that is not audited, whole or in single coordinates. | An open $`\mathbf{x}`$ with its $`u`$ is an exact equation in $`\mathbf{s}`$, an open kit turns $`v_s`$ into one, an open $`\hat{\mathbf{y}}`$ turns a response into $`c\mathbf{s}_1`$, and the theorem takes the whole block as unseen. |
| A party erases the kits of a list once it has formed its shares of the verdicts. When it ends the list, it erases these kits, and $`u`$ and $`\hat{\mathbf{y}}`$ of each nonce that is not free again. Until then, and at a party that never took the list, they stay secret. | A later leak of its memory opens them. |
| Each side has its own mask, fine noise and cells, and side 2 reads the complement of the same $`U`$. A kit serves one nonce in one list. | One mask under two scores opens an equation in the key. With independent coins both sides often pass, at a rate that follows the key. |
| The $`v_s`$ open only on the ordered pair that PickTwo gives for the true $`\mathbf{d}`$, with one $`\mathbf{w}`$ at all honest parties. Each is checked by itself, and a verdict shows only on true values. | The coordinator chooses the challenge, the verdict follows $`\Gamma`$ ([as shown for the signing layer](../proofs/moulin-signing-false-value.md#1-a-bit-on-a-chosen-value)), or errors that cancel release a response that was not tested. |
| Only the verdict $`b_1 - b_2`$ is used. Neither bit, nor their sum, nor a bit $`\mathsf{live}_s`$ opens or selects a key. | The theorem covers three outcomes, and no more. |
| A share of a response shows only for the challenge that the verdict names, at the first place with $`b \ne 0`$. No verdict behind this place shows. At most one response on a nonce opens, in all lists together. | A refused response is a noisy equation in the key, and two responses give $`\mathbf{s}_1`$. |
| A nonce is free again only behind a released place, and then meets a new shift and a new kit. | A refused nonce leans towards the shift that it refused. |
| Dithers follow section 4.2. In a keyed batch an honest party erases the dithers, residues and seeds of the rounding pairs that are not audited, on both parts. They, and each key that gives them, stay secret for ever, also after the nonce is spent. | $`\mathbf{w}`$ depends on $`\mathbf{x}`$, and the theorem takes the whole variance of $`f + 1`$ dithers. |

Byte formats and labels are in the files on bytes [for a quorum](../machine/quorum-65/moulin/SPEC.md) and [for chained Moulin](../machine/chained-65/moulin/SPEC.md) at ML-DSA-65, sections 1 and 5 to 8, with the values [at ML-DSA-87](../machine/quorum-65/moulin/SPEC.md#11-values-at-ml-dsa-87) and [at ML-DSA-44](../machine/chained-65/moulin/SPEC.md#10-ml-dsa-44).

## Appendix: full weights

An engine that opens an inner product as one value can give each further sign weights of its own: $`\mathsf{en}_j = \frac12\sum_i \mathsf{sg}_i(\mathsf{wt}_i + \sum_e \mathsf{wt}'_{e,i}\,\mathsf{sg}'_e)`$. A coordinate then takes 8 and 13 signs at ML-DSA-65, 8 and 14 at ML-DSA-87, and 10 and 13 at ML-DSA-44. The sets `row65`, `row87` and `row44` of [the Lean file](../machine/shared/all/lean/Model/Lighter/Rows.lean) give weights, units, windows and tables. The rejection theorem covers them at [lower orders](../proofs/moulin-lighter-layer.md#2-the-rejection-theorem). The theorem on forgery and the programs take the sets of Table 2.
