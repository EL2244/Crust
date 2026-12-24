# Graupel: specification

This file specifies Graupel's base protocol with a dealer. It is written for implementers and for readers of the code in [code/graupel](../code/graupel). [The page on Graupel](../ideas/test-hidden/graupel.md) explains the construction. The [proof](../proofs/graupel.md) and [key generation and resharing](graupel-keygen.md) are each given in a separate file. In this file, the *host* denotes the machine or program, with its store and all processes on that store, that runs a party.

## 1. Overview

For $`2 \le T \le N \le 128`$, any $`T`$ of the $`N`$ parties produce a signature accepted by ML-DSA-65's Verify_internal (FIPS 204, Algorithm 8). Their only communication is with an untrusted coordinator. All parties hold one and the same public *table* of ciphertexts. Among its entries are encryptions of the evaluation keys, of the seed for every nonce and of the signing key (more in [keys.md](../ideas/across/keys.md)). Each party also holds a Shamir share of the *opening key* $`\mathsf{ok}`$, a PRF key per other party, and its own PRF key for coins.

| Phase | Round | Each signer sends | The coordinator returns |
|-|-|-|-|
| preprocessing | P1 | a commitment to a random opener | all commitments |
| | P2 | the opener | all openers |
| | (local) | evaluates blocks of seven attempts on the coin | |
| | P3 | the batch's digest; for each attempt, a commitment and its masked share of $`\mathbf{w}`$ | all commitments, and the sum of the masked shares |
| online | R1 | the opener for $`\mathbf{w}`$, masked until all honest signers share its view, and its part of the key to each other signer's mask | all openers |
| | R2 | its masked share of the scalar $`v`$ | the rounded sum $`v'`$ |
| | R3 | its share of the lock, and its masked share of $`\mathbf{z}`$ | nothing; it outputs a signature or starts new attempts |

No party accepts a ciphertext from another party or from the coordinator. Instead it derives every ciphertext itself from the table, the coin, the challenge and $`v'`$.

## 2. Encodings and hash functions

Integers are unsigned and little-endian. A number inside a hash input is encoded in two bytes unless this specification gives another width. A vector of values below $`M`$ is encoded with $`\lceil\log_2M\rceil`$ bits per value, low bit first, and padded with zero bits to a byte boundary. A decoder refuses any other length, any value not below $`M`$ and any padding bit that is set. A vector mod $`Q`$ is encoded prime by prime, as six consecutive vectors of this kind.

| Function | Definition | Model in the proof |
|-|-|-|
| $`H`$ | SHAKE256, as in FIPS 204 | random oracle |
| $`\mathsf{Hash}(\mathit{label}; x_1, \dots)`$ | SHA3-512 of $`\mathrm{enc}(\mathit{label}) \Vert \mathrm{enc}(x_1) \Vert \cdots`$ | collision resistant |
| $`G(\mathit{label}; x_1, \dots)`$ | cSHAKE256 of $`\mathrm{enc}(x_1) \Vert \cdots`$, with an empty function name and the label as customization string | random oracle |
| $`\mathsf{PRF}_k(\mathit{label}; x_1, \dots)`$ | KMACXOF256 under $`k`$ of $`\mathrm{enc}(x_1) \Vert \cdots`$, with the label as customization string | PRF; random oracle in the proof for adaptive corruption |
| $`\mathsf{Xof}`$ | SHAKE128, for ExpandA and for the generator's vectors | random oracle |

By $`\mathrm{enc}`$ we mean encode_string of NIST SP 800-185, and each label is an ASCII string that starts with graupel/, a prefix left out of the labels below. A list (of commitments, openers, values, signers or attempts, the last two with one byte per entry) or a reply enters as one part, in the bytes that were sent. A purpose or a row's name enters as ASCII, with no prefix. A party's number, an index or a digit is a number. The outputs of $`G`$, $`\mathsf{PRF}`$ and $`\mathsf{Xof}`$ are *streams*, read from the front. $`\mathsf{Uniform}(\mathit{stream}, M, n)`$ returns $`n`$ values below $`M`$: each read consumes $`\lceil\lceil\log_2M\rceil/8\rceil`$ bytes, keeps the low $`\lceil\log_2M\rceil`$ bits, and is dropped if the value is not below $`M`$. After 256 consecutive dropped reads the value is 0; this happens with chance under $`2^{-256}`$ per value. A dot in place of $`n`$ means as many values as the use needs.

## 3. Parameters

The parameters of ML-DSA-65 are those of FIPS 204. Polynomials lie in $`R = \mathbb{Z}[X]/(X^{256}+1)`$, and a vector of polynomials is listed polynomial after polynomial, each from coefficient 0. Polynomial $`j`$ of $`\mathbf{s} = (\mathbf{s}_1, \mathbf{s}_2)`$ is $`\mathbf{s}[j]`$, for $`j \lt 11`$, and $`\mathbf{x}`$ is indexed likewise. For $`a \in R`$, $`a^\ast = a(X^{-1})`$ and $`a_k`$ is coefficient $`k`$. The inner product $`\langle a, b\rangle`$ runs over coefficients. Table 1 holds the values that the structure fixes. Table 2 holds the constants that are tuned to [the rejection test](#6-the-test). [The proof](../proofs/graupel.md#12-constants) holds at these values, and none of them may be changed alone.

**Table 1.** Structure.

| Name | Value | Use |
|-|-|-|
| $`P`$; $`P^4`$ | 769; 349,707,832,321 | plaintext prime; modulus of $`v`$ |
| $`R_2`$; $`R_1`$ | degree 15,360; degree 61,440 | rings of $`\mathsf{ok}`$ and of $`\mathsf{sk}`$ (section 4) |
| $`q_0, \dots, q_{33}`$ | section 4 | 29 chain primes and five special primes |
| $`Q`$; $`Q'`$ | $`q_0 \cdots q_5`$ (166.8 bits); $`q_{29}q_{30}`$ (59.6 bits) | modulus of ciphertexts under $`\mathsf{ok}`$; special modulus of the lock rows |
| attempts per block; blocks per batch | 7; 1 to 8 | |
| moduli of sent values | $`2^{14}`$; $`2^8P^4`$; $`2^{11}`$; $`2^8q`$ | $`\mathbf{w}`$; $`v`$; lock; $`\mathbf{z}`$ |
| lock secrets | 5, of 960 ternary values | section 9.4 |
| opener; commitment and digest; unlock string; pair key and coin key | 48; 64; 32; 32 bytes | |
| offsets ranked; tried | $`2^{13}`$; 16 | section 11 |

**Table 2.** Tuned constants.

| Name | Value |
|-|-|
| key distribution | that of FIPS 204: each coefficient of $`\mathbf{s}_1`$ and $`\mathbf{s}_2`$ is uniform on $`[-4, 4]`$ |
| ratio of widths $`\varrho`$ | 6 |
| key test | $`49\mathsf{a}_0 + 2\sqrt{1250\sum_{0 \lt k \lt 128}\mathsf{a}_k^2} \le 5280^2`$, for $`\mathsf{a} = \sum_{j \lt 5}\mathbf{s}[j]\mathbf{s}[j]^\ast + \varrho^2\sum_{j \ge 5}\mathbf{s}[j]\mathbf{s}[j]^\ast`$ |
| filters on $`c`$ | 1,250; 12; 392 (section 11) |
| $`\mathsf{step}_0`$, widths | 36, 28, 26, 27, 38, 17, 35, 26, 26, 21, 19, 17, 19, 17, 16 |
| $`\mathsf{step}_0`$, values | 14, 7, 4, 7, 10, 16, 22, 24, 26, 31, 27, 32, 32, 40, 137 |
| $`\mathsf{step}_1`$, widths | 40, 36, 32, 32, 28, 28, 24, 24, 20, 20, 20, 16, 16, 16, 16 |
| $`\mathsf{step}_1`$, values | 27, 21, 25, 41, 49, 68, 77, 63, 75, 99, 112, 134, 137, 202, 140 |
| nonce scales $`K_1 = \varrho K_2`$; $`K_2`$ | 197,256; 32,876, with $`\kappa_i = qK_i/P^4`$ (4.72705; 0.787842) |
| weight of $`\mathbf{u}`$ | 40 |
| squares (count, weight) | (223; 17,365) and (123; 31,483) |
| smoothing terms (count, weight) | (40; 1), (40; 300), (40; 90,000), (99; 385,727) |
| constant $`E_0`$ | 7,661,000,000 |
| $`\gamma_0`$ | $`17365 \cdot 223 \cdot 31483 \cdot 123 \cdot P^8 \big/ \bigl(20480 \cdot (17365 \cdot 223 + 31483 \cdot 123) \cdot (K_1q)^2\bigr) \approx 4.2309657`$ |
| window | 5 to 25 of 32 |
| margin of the offset score | 122 |
| noise thresholds | $`2^{-104.3}`$ on $`\mathbf{u}`$; $`2^{-120.5}`$ on a head; $`2^{-123}`$ on a one-hot vector; $`2^{-121.5}`$ on $`\mathbf{x}`$ |

These values give the deviations 86,354.6 and 14,392.4 for $`\kappa_1\mathbf{x}`$ and $`\kappa_2\mathbf{x}`$, and the scale $`L = 2^{35.877}`$.<sup>[computed](../code/calc/graupel/spec_numbers.py)</sup> The test accepts with chance 0.5048.<sup>[computed](../code/calc/graupel/accept_rate.py)</sup> About 99.2% of keys pass the key test (2,977,430 of 3,000,000, with a standard error of 0.005%).<sup>[computed](../code/calc/graupel/accept_rate.py)</sup> An accepted attempt gives a signature if the unlock strings decode and $`\mathbf{z}`$ and the hints fit. In a model in the clear, this has chance about 0.9985, 0.997, 0.976 and 0.861 at 3, 17, 67 and 128 signers, with standard errors under 0.001.<sup>[computed](../code/calc/graupel/attempts_finer.py)</sup>

## 4. Rings, slots and ciphertexts

**Rings.** $`R_2 = R[\zeta_7, \zeta_{11}]`$ and $`R_1 = R_2[\zeta_5]`$, where $`\zeta_r`$ is a primitive $`r`$-th root of unity. An element of $`R_1`$ is a list of 240 *components* in $`R`$. Component $`60a + 10b + c`$ multiplies $`\zeta_5^{2^a}\zeta_7^{3^b}\zeta_{11}^{2^c}`$, for $`a \lt 4`$, $`b \lt 6`$ and $`c \lt 10`$. An element of $`R_2`$ has the 60 components $`10b + c`$. Since the nontrivial powers of $`\zeta_r`$ sum to $`-1`$, the unit $`\mathbf{1}`$ of $`R_2`$ has 1 at $`X^0`$ of each component, and $`y \in R_2`$ stands in $`R_1`$ as the four *parts* $`(-y, -y, -y, -y)`$. The automorphism $`[e, a, b, c]`$ sends $`X \mapsto X^e`$, $`\zeta_5 \mapsto \zeta_5^{2^a}`$, $`\zeta_7 \mapsto \zeta_7^{3^b}`$ and $`\zeta_{11} \mapsto \zeta_{11}^{2^c}`$.

**Primes.** Each prime is 1 mod $`197{,}120 = 2^9 \cdot 5 \cdot 7 \cdot 11`$. At *level* $`l`$ the modulus is $`q_0 \cdots q_{l-1}`$.

```
q[0..28]  = 232798721 234572801 232207361 231024641 236346881 236938241 230039041 378470401
            378273281 1001566721 268477441 269660161 1002355201 95208961 94026241 1000975361
            536166401 537349121 266506241 19909121 20697601 21091841 16360961 21880321
            14784001 24640001 24837121 13009921 47308801
q[29..33] = 935925761 931392001 939079681 939671041 929420801
```

**Evaluation form.** For a prime $`q_i`$ let $`g \ge 2`$ be the least integer with $`g^{(q_i - 1)/r} \ne 1`$ for $`r = 2, 5, 7, 11`$, and put $`\psi = g^{(q_i - 1)/197120}`$. Entry $`256(60a + 10b + c) + t`$ of an element of $`R_1`$ is its value at $`X = \psi^{385(2\mathrm{brv}(t) + 1)}`$, $`\zeta_5 = \psi^{39424 \cdot 2^a}`$, $`\zeta_7 = \psi^{28160 \cdot 3^b}`$ and $`\zeta_{11} = \psi^{17920 \cdot 2^c}`$, where $`\mathrm{brv}`$ reverses eight bits. An element of $`R_2`$ has the first 15,360 entries of its image in $`R_1`$.

**Plaintexts.** Let $`\pi = 16(\zeta_5^2 + \zeta_5^3) - 9(\zeta_5 + \zeta_5^4)`$ and $`\bar\pi = 16(\zeta_5 + \zeta_5^4) - 9(\zeta_5^2 + \zeta_5^3)`$, so $`\pi\bar\pi = -P`$. Plaintexts lie in $`R_1/\pi^e`$, for $`e = 1`$ or $`4`$. This ring is a product of 15,360 copies of $`\mathbb{G}_e = \mathbb{Z}_{P^e}[\sqrt7]`$, and $`\mathbb{G}_1`$ is the field of $`P^2`$ elements. Let $`\psi_0 = (7 + \sqrt7)^{3P^6} \in \mathbb{G}_4`$; it has order 197,120 and equals $`336188036121 + 216629288788\sqrt7`$. For $`z \lt 3`$, $`m \lt 20`$ and $`a \lt 256`$, *slot* $`(z, m, a)`$ is the evaluation at

```math
X = \psi_0^{385e_a}, \quad \zeta_5 = \psi_0^{39424 \cdot 2^{1 + 2\lfloor m/10 \rfloor}}, \quad \zeta_7 = \psi_0^{28160 \cdot 3^{2z}}, \quad \zeta_{11} = \psi_0^{17920 \cdot 2^{m \bmod 10}},
```

where $`e_a = 5^a \bmod 512`$ for $`a \lt 128`$ and $`e_a = 512 - e_{a-128}`$ otherwise. The *slot row* $`(z, m)`$ is the set of 256 slots with these $`z`$ and $`m`$. Modulo $`P`$ the value of $`X`$ is $`\xi_a\sqrt7`$, with $`\xi_a \in \mathbb{Z}_P`$. Write $`\mathrm{rot}(a, i) = 128\lfloor a/128 \rfloor + (a + i \bmod 128)`$. The map $`X \mapsto X^5`$ brings the value of slot $`\mathrm{rot}(a, 1)`$ to slot $`a`$.

**Ciphertexts.** A ciphertext under a key $`\mathsf{k}`$ is a pair $`(\mathsf{ct}_0, \mathsf{ct}_1)`$ modulo a product $`M`$ of primes. Its *phase* is $`\mathsf{ct}_0 + \mathsf{ct}_1\mathsf{k} \bmod M`$. During the evaluation, $`\pi^e`$ times the phase is a short element that is congruent modulo $`\pi^e`$ to a known unit times the plaintext (BGV). To *drop* a level is to divide both halves by its prime with rounding, which divides the unit by that prime. Under $`\mathsf{ok}`$ we read the phase over $`Q`$ as a fraction mod 1 in each coefficient, which holds the plaintext in its high bits. Errors are stated on this scale.

## 5. The block in the clear

This section defines what a block encrypts. Its inputs are the seed and a 48-byte block identifier $`\mathit{id}`$. The seed is three elements $`\mathbf{k}_b`$ of $`R_1/\pi`$, read by slot as $`\mathbf{k}_b[z, m, a] \in \mathbb{G}_1`$.

**Step 1: residues.** For $`i \lt 8`$, $`g \lt 8`$ and $`r \lt 48`$, run $`\mathsf{Xof}`$ on the ASCII bytes graupel/generator, then $`\mathit{id}`$, then one byte each for $`i`$, $`g`$ and $`r`$, with no $`\mathrm{enc}`$. Read the output in words of two bytes. Drop each word from $`85P = 65{,}365`$ on, with the cap of section 2 on dropped reads, and reduce the others mod $`P`$. The first 512 residues are the coefficients of two polynomials, first $`\alpha`$ and then $`\alpha'`$. Put $`\nu_{i,g,r}[a] = \alpha(\xi_a\sqrt7) + 707\sqrt7 \cdot \alpha'(\xi_a\sqrt7)`$. This is the value of $`\alpha + \sqrt{-7} \cdot \alpha'`$ at each slot with position $`a`$, for $`\sqrt{-7} = \zeta_7 + \zeta_7^2 + \zeta_7^4 - \zeta_7^3 - \zeta_7^5 - \zeta_7^6`$. At each slot, take eight inner products of length 384 over $`\mathbb{G}_1`$ and keep the trace of each:

```math
\varphi_i[z, m, a] = 2y_0 \quad\text{for}\quad y_0 + y_1\sqrt7 = \sum_{g \lt 8}\sum_{b \lt 3}\sum_{d \lt 16}\nu_{i,g,16b+d}[\mathrm{rot}(a, 16g)] \cdot \mathbf{k}_b[z, m, \mathrm{rot}(a, 16g + d)].
```

The sum meets each of the 128 positions $`\mathrm{rot}(a, \cdot)`$ once in each $`\mathbf{k}_b`$. So the seed splits into $`3 \cdot 20 \cdot 2 = 120`$ independent secrets of 768 residues. Each $`\varphi_i`$ is the inner product of one secret with a fresh uniform vector in $`\mathbb{Z}_P^{768}`$, which the 60 slots of one position share. Residues are centred in $`[-384, 384]`$.

**Step 2: look-ups and signs.** A step map is odd and is 0 on $`[-16, 16]`$. From 17 on it takes the values of Table 2 on runs of the listed widths. For $`i \lt 3`$ and $`z \lt 3`$, put $`W_{3i+z}[m, a] = \mathsf{step}_0(\varphi_i[z, m, a]) + \mathsf{step}_1(\varphi_{3+i}[z, m, a])`$. A residue $`\varphi`$ has the quarter $`h = \lfloor \max(\lvert\varphi\rvert - 1, 0)/96 \rfloor`$ and two signs, $`\mathrm{sg}_0 = (-1)^{\lfloor h/2 \rfloor}`$ and $`\mathrm{sg}_1 = (-1)^h`$. For $`w \lt 4`$ put $`\mathrm{sign}_w[m, a] = \prod_{z \lt 3}\mathrm{sg}_{w \bmod 2}(\varphi_{6 + \lfloor w/2 \rfloor}[z, m, a])`$.

**Step 3: mixing.** Four arrays of $`20 \cdot 256`$ integers pass through a matrix of size 20,480 with entries $`\pm1`$ and orthogonal rows. It is a complementary pair of length 10, then ten butterfly stages, nine in Mix and one in the last line.

```
Mix(t0, t1):
  G0 = [1, 1, -1, 1, -1, 1, -1, -1, 1, 1];  G1 = [1, 1, -1, 1, 1, 1, 1, 1, -1, -1]
  sh(m, i) = 10*floor(m/10) + (m + i) mod 10
  n0[m, a] = sum over i < 10 of  G0[i]*t0[sh(m,i), a] + G1[i]*t1[sh(m,i), a]
  n1[m, a] = sum over i < 10 of  G0[-i mod 10]*t1[sh(m,i), a] - G1[-i mod 10]*t0[sh(m,i), a]
  for k = 0..8:
    r[m, a] = n1[m, rot(a, 2^k)]      if k < 7
              n1[m, a xor 128]        if k = 7
              n1[(m + 10) mod 20, a]  if k = 8
    (n0, n1) = (n0 + r, n0 - r)
  return (n0, n1)

(n0, n1) = Mix(W0 + W1, W2 + W3);   (n2, n3) = Mix(W4 + W5, W6 + W7)
wire[0..3] = (n0 + n2, n1 + n3, n0 - n2, n1 - n3), each times sign[w] entry by entry
```

**Step 4: the seven attempts.** Attempt $`k`$ reads its nonce from the wires, its mask bits from $`\mathrm{sign}_3`$, and its exponential noise from $`W_8`$. No entry serves twice.

```
Place(k, j):                                  # wire and row of polynomial j < 11
  if k < 6: return (2*floor(k/3) + j mod 2, 6*(k mod 3) + floor(j/2))
  return [(1,5), (1,11), (1,17), (0,18), (1,18), (0,19), (1,19), (2,18), (3,18), (2,19), (3,19)][j]

Attempt(k):
  x[j][a] = wire[w][m, a]  for (w, m) = Place(k, j), a < 256          # coefficient a of x_j
  m = [5, 11, 17][k mod 3];  d = 2*floor(k/3)
  at = [31, 63, 95, 127, 159, 10, 42, 74, 106, 138, 170, 202]
  bit[i] = (1 - sign[3][m, rot(at[i], d)] * sign[3][m, rot(at[i], d + 1)]) / 2,  i < 12
  r      = sum over i < 12 of bit[i] * floor((P^4 + 2^i) / 2^(i+1))
  cell   = 16*bit[0] + 8*bit[1] + 4*bit[2] + 2*bit[3] + bit[4]
  s(i)   = W8[[0, 2, 3, 4, 6, 8, 9][k] + 10*floor(i/256), i mod 256]
  U1     = s(123) + ... + s(345);   U2 = s(0) + ... + s(122)
  t(i)   = W8[[5, 11, 17, 15, 1, 7][floor((219k + i)/256)], (219k + i) mod 256]
  U3     = sum over i < 219 of [1, 300, 90000, 385727][min(floor(i/40), 3)] * t(i)
  E      = 17365*U1^2 + 31483*U2^2 + U3 + E0
  return (x, E + r mod P^4, cell)
```

Write $`\kappa\mathbf{x}`$ for the vector whose polynomial $`j`$ is $`\kappa_1\mathbf{x}[j]`$ for $`j \lt 5`$ and $`\kappa_2\mathbf{x}[j]`$ otherwise. With the key, an attempt also has $`\mathbf{u} = \sum_{j \lt 5}\mathbf{x}[j]\mathbf{s}[j]^\ast + \varrho\sum_{j \ge 5}\mathbf{x}[j]\mathbf{s}[j]^\ast \in R`$.

## 6. The test

For a challenge $`c`$, let $`\mathsf{ac}(c) = (1, (cc^\ast)_1, \dots, (cc^\ast)_{127})`$. The table holds $`\Gamma \in \mathbb{Z}^{128}`$, a noisy rounding of $`\bar\Gamma = \gamma_0(49\mathsf{a}_0, 2\mathsf{a}_1, \dots, 2\mathsf{a}_{127})`$. The opened scalar and the accept bit at a value $`v' \in [0, P^4)`$ are

```math
v = E + r - 40\langle c, \mathbf{u}\rangle - \langle\mathsf{ac}(c), \Gamma\rangle \bmod P^4, \qquad b' = 1 \iff \bigl(\mathrm{range}(v') - \mathsf{cell}\bigr) \bmod 32 \in [5, 25],
```

with $`\mathrm{range}(v') = \lfloor 32\lfloor v'/P^3 \rfloor/P \rfloor`$. Let $`\mathrm{refused}(v') \in \lbrace 0, 1\rbrace^{32}`$ have 1 at each value of $`\mathsf{cell}`$ for which $`b' = 0`$. The last two terms of $`v`$ equal $`L\theta`$ up to rounding, where $`\theta`$ is the log-ratio of Gaussian rejection sampling on $`\kappa\mathbf{x} + c\mathbf{s}`$.

## 7. The table and the dealer

**Rows.** A *row* is a ciphertext with $`\mathsf{ct}_0 + \mathsf{ct}_1\mathsf{k} = \text{payload} + \mathbf{e}`$ modulo each of its primes, for one integer error $`\mathbf{e}`$ of its own. The table stores only $`\mathsf{ct}_0`$. The *uniform half* $`\mathsf{ct}_1`$ is expanded from the table's public seed, with one stream per row and prime (see Bytes, below). A *switching key* for a source $`\mathsf{src}`$ at level $`l`$ with $`n'`$ special primes lives modulo $`q_0 \cdots q_{l-1} \cdot \Pi'`$, where $`\Pi' = q_{29} \cdots q_{29+n'-1}`$. It cuts the chain primes into digits and has one row for each digit. That row's payload is $`\Pi' \cdot \mathsf{src}`$ modulo the primes of its digit and 0 modulo the others.

A *key switch* turns a pair $`(y_0, y_1)`$ into a ciphertext with phase $`y_0 + y_1\mathsf{src}`$ plus noise. It cuts $`y_1`$ into the key's digits, centred, sums their products with the rows, adds $`y_0`$ times the special primes, and divides by these primes with rounding to the nearest integer. It may use fewer special primes than the key holds. It then takes the first ones and, before the cut, multiplies $`y_1`$ by the inverse of the product of the unused ones, modulo each chain prime.

**Table 3.** The 72 rows, in the order of the file.

| Name | Rows | Ring, key | Level; special primes | Digits start at | Payload or source |
|-|-|-|-|-|-|
| signing-key | 1 | $`R_2`$, $`\mathsf{ok}`$ | 6; 0 | | $`\lfloor Q/q \rceil\mathbf{s}_1`$ in components 0 to 4 |
| zero | 3 | $`R_2`$, $`\mathsf{ok}`$ | 6; 0 | | 0 (they serve resharing) |
| lock | 20 | $`R_2`$, $`\mathsf{ok}`$ | 6; 2 | 0, 3 | row $`4j + 2h + g`$: digit $`g`$ of the source $`\mathbf{g}_j\mathsf{ok}^h`$ |
| relinearize | 6 | $`R_1`$, $`\mathsf{sk}`$ | 29; 5 | 0, 5, 10, 15, 20, 25 | $`\mathsf{sk}^2`$ |
| to-opening | 6 | $`R_1`$, $`\mathsf{ok}`$ | 6; 2 | 0, 1, 2, 3, 4, 5 | $`\mathsf{sk}`$ |
| rotate-16 | 6 | $`R_1`$, $`\mathsf{sk}`$ | 29; 5 | 0, 5, 10, 15, 20, 25 | $`[449, 0, 0, 0]\mathsf{sk}`$ |
| frobenius | 6 | $`R_1`$, $`\mathsf{sk}`$ | 29; 5 | 0, 5, 10, 15, 20, 25 | $`[257, 2, 3, 5]\mathsf{sk}`$ |
| invert-zeta5 | 3 | $`R_1`$, $`\mathsf{sk}`$ | 9; 4 | 0, 3, 6 | $`[1, 2, 0, 0]\mathsf{sk}`$ |
| rotate-source | 7 | $`R_1`$, $`\mathsf{sk}`$ | 29; 5 | 0, 4, 8, 12, 16, 20, 25 | $`[5, 0, 0, 0]\mathsf{sk}`$ |
| zeta11-source | 2 | $`R_1`$, $`\mathsf{sk}`$ | 18; 5 | 0, 9 | $`[1, 0, 0, 1]\mathsf{sk}`$ |
| invert-source | 3 | $`R_1`$, $`\mathsf{sk}`$ | 27; 5 | 0, 9, 17 | $`[511, 0, 2, 0]\mathsf{sk}`$ |
| seed | 3 | $`R_1`$, $`\mathsf{sk}`$ | 29; 0 | | none: the phase is $`\mathbf{e}_b/\pi`$, and $`\mathbf{k}_b = \mathbf{e}_b \bmod \pi`$ |
| conjugate-key | 5 | $`R_1`$, $`\mathsf{sk}`$ | 8; 0 | | $`\pi^{-4}\sum_{j \lt 11}\mathsf{ConjFactor}(i, j) \cdot \mathbf{s}[j]^\ast`$ (Appendix A) |
| gamma | 1 | $`R_1`$, $`\mathsf{sk}`$ | 6; 0 | | $`\lfloor Q/P^4 \rceil\Gamma`$ in component 0 |

A lock secret $`\mathbf{g}_j`$ has 960 values. Value $`16r + i`$ is the coefficient of $`X^i`$ in component $`r`$, for $`i \lt 16`$, and all other coefficients are 0. Each lock row needs a uniform half and an error of its own: two rows on one half reveal the difference of their payloads, which gives $`\mathbf{g}_j`$ for rows $`4j`$ and $`4j + 1`$, and two on one error reveal $`\mathsf{ok}`$. A run recovers all 960 values of $`\mathbf{g}_2`$ from its two digit rows on one half, and all of $`\mathsf{ok}`$ and a forgery from two rows on one error.<sup>[measured](../code/calc/security/attacks-graupel-false-table.py)</sup>

**Table 4.** What the dealer draws. All draws are independent, ternary distributions are symmetric, and norms are Euclidean over coefficients. $`D_\sigma`$ is the discrete Gaussian of deviation $`\sigma`$. A draw outside its bound is drawn again.

The noise certificate uses the bounds on $`\mathsf{sk}`$, $`\mathsf{ok}`$ and the errors, and the proof of smudging reads the one on $`\mathbf{g}_j`$. The bounds on errors are far above honest norms (the deviation times the root of the degree: about 560 in $`R_2`$, 1,120 in $`R_1`$ and 70,500 for $`\mathbf{e}_b`$), since they are what key generation can test. A product with $`\pi`$ stretches a vector by at most 62.744,<sup>[computed](../code/calc/graupel/proof-numbers.py)</sup> and 4.53 times this stretch is 284.23. Table 4 rounds 284.23 up in the deviation of $`\mathbf{e}_b`$ and down in its bound. Errors and secrets are drawn coefficient by coefficient in the basis of section 4, so errors are spherical in this tensor basis and not in the canonical embedding. Drawing over all powers of $`\zeta_5, \zeta_7, \zeta_{11}`$ and then reducing would give the second form; this specification does not do so.

| Value | Distribution | Bound |
|-|-|-|
| the table's seed; pair keys; coin keys | uniform | |
| $`\rho`$, $`\mathbf{s}`$ | as in KeyGen_internal (FIPS 204, Algorithm 6) on a uniform 32-byte seed, with a new seed until the key test passes | |
| $`\Gamma_k`$, $`k \lt 128`$ | discrete Gaussian of deviation 2 centred at $`\bar\Gamma_k`$, cut at distance 27 | |
| $`\mathsf{sk}`$ | ternary, 0 with chance 15/16 | size at most 643.8 at each complex embedding; squared sizes sum to at most 2,255,000 over each set of 256 embeddings that agree on $`\zeta_5, \zeta_7, \zeta_{11}`$, and to at most 230,680,000 over one of each conjugate pair |
| $`\mathsf{ok}`$ | ternary, 0 with chance 1/2 | size at most 902.5 at each embedding |
| $`\mathbf{g}_0, \dots, \mathbf{g}_4`$ | ternary, 0 with chance 1/2 | norm at most 27 each |
| error of a row | $`D_{4.53}`$ | norm at most 42,200 |
| $`\mathbf{e}_b`$ of a seed row | $`D_{284.3}`$ | norm at most $`9380 \cdot 284.2`$ |

**Bytes.** The table is its 32-byte seed followed by $`\mathsf{ct}_0`$ of each row in the order of Table 3, prime after prime (chain primes, then special primes). Rows in $`R_2`$ are written and expanded by coefficient, and rows in $`R_1`$ in evaluation form. The half of row number $`r`$ of a kind at the prime $`q_i`$ is $`\mathsf{Uniform}(G(\texttt{uniform-half}; \mathit{seed}, \mathit{name}, r, q_i), q_i, \cdot)`$, with the name of Table 3 and $`q_i`$ in four bytes. The file has 268,738,592 bytes. Its hash is $`\mathsf{Hash}(\texttt{table}; \cdot)`$ on one string made of the digests $`\mathsf{Hash}(\texttt{table-piece}; \cdot)`$ of its pieces of $`2^{20}`$ bytes, the last one shorter. A loader refuses a table of another form, and one in which all three zero rows have $`\mathsf{ct}_1 = 0`$ at one entry of one prime in evaluation form (chance $`2^{-66.9}`$).<sup>[computed](../code/calc/graupel/spec_numbers.py)</sup>

**The dealer** draws the values of Table 4 (Appendix B), sets $`\mathbf{t} = \mathbf{A}\mathbf{s}_1 + \mathbf{s}_2`$ and $`\mathsf{pk}`$ as in FIPS 204, and writes the table. It shares $`\mathsf{ok}`$ by a uniform polynomial of degree $`T - 1`$ over $`R_2/Q`$, with party $`i`$'s share at the point $`i`$. It gives each party the table and its record of section 12.1 (the group key, its number, its share, its pair keys, its coin key, the committee's order number and hash, the origin and the mark) over a private and authentic channel. It erases all secrets of the deal, the keys of its links among them, once all parties have reported their store (section 13), or when the key is given up, as rules N4 and N5 there allow. A dealer holds the signing key; [key generation](graupel-keygen.md) replaces it.

## 8. The evaluation

$`\mathsf{Load}`$ reads the table, expands the halves, drops the level $`q_7`$ of each conjugate row, derives 17 more switching keys (Table 5) and 48 seed ciphertexts, and splits the gamma row into strands. $`\mathsf{Eval}(\mathit{id})`$ outputs a block. Both are deterministic, read no secret, and must give the same bytes at all signers.

This specification does not fix these bytes. The reference code fixes them, including its floating-point steps, and one test vector pins them on one test block.

Signers whose blocks differ get different batch digests $`\mathit{bid}`$ (section 12.2), and the batch fails. The digest leaves out the strands of the gamma row. Signers that differ there fail at R2 and R3, where pads hash $`\mathsf{ct}_v`$. This section states what the evaluator must output and outlines how it is computed.

**Seed ciphertexts.** Number $`16b + d`$, for $`d \lt 16`$, is seed row $`b`$ after $`d`$ images under $`X \mapsto X^5`$. Each image takes a key switch by rotate-source with all five special primes. The certificate has a term for the noise of these switches, and that term reads only the uniform halves and Table 4.

**Strands.** Once the challenge is known, a party needs inner products of public vectors with encrypted polynomials, with no key switch. So a polynomial $`\mathbf{a} \in (\mathbb{R}/\mathbb{Z})[X]/(X^{256}+1)`$ is kept as 16 *strands* under $`\mathsf{ok}`$. Strand $`i`$ has the phase $`Q\sum_{m \lt 16}\mathbf{a}_{16m+i}X^{16m} \cdot \mathbf{1}`$, up to error. $`\mathsf{Load}`$ forms $`\mathsf{U}^\Gamma`$, the strands of $`\sum_k\Gamma_kX^k/P^4`$. *Junk* is any term at $`X^{16}, X^{32}, \dots, X^{240}`$ times $`\mathbf{1}`$ beside a wanted value. It depends on secrets, and no message reads it.

**A block** holds, under $`\mathsf{ok}`$ and modulo $`Q`$:

- $`\mathsf{ct}_x`$: eight ciphertexts in $`R_2`$, parts 0 to 3 of one ciphertext in $`R_1`$ and then of a second. Part $`a`$ is components $`60a`$ to $`60a + 59`$. At $`X^a`$ and slot row $`(0, m)`$, the plaintext of ciphertext $`g`$ is $`\mathrm{wire}_{2g}[m, a] + \sqrt{-7} \cdot \mathrm{wire}_{2g+1}[m, a]`$, with the unit $`F`$ of Appendix A. The *free rows* of wire 3 are the exception: row $`(z, m) = (\lfloor k/3 \rfloor, [5, 11, 17][k \bmod 3])`$ holds $`259P^3X^{\mathsf{cell}_k}`$ in place of the wire. Rows with $`z \ne 0`$ hold other secret values. $`\mathsf{ReadOut}`$ (section 9.1) takes their phases to $`\kappa\mathbf{x}/q`$ for each attempt and reads none of these.
- $`\mathsf{U}^u_k`$: for each attempt $`k`$, 16 strands of $`40\mathbf{u}/P^4`$;
- $`\mathsf{U}^{\mathrm{hot}}`$: 16 strands of $`\sum_kX^{32k + \mathsf{cell}_k}/P`$, the one-hot vectors of all seven attempts;
- $`\mathsf{heads}`$: one ciphertext with phase $`Q\sum_k(E + r - E_1)_k/P^4 \cdot X^{32k} \cdot \mathbf{1}`$, plus junk at $`X^{16}, X^{48}, \dots, X^{240}`$. The *head* of attempt $`k`$ is $`(E + r - E_1)_k`$. Here $`E_1 = E_0 + E_0' \bmod P^4 = 7{,}618{,}311{,}056`$, where $`E_0' = 349{,}665{,}143{,}377`$ is the sum of the mask's twelve weights times $`2^{-1} \bmod P^4`$;
- 14 certified bounds for each attempt, as IEEE 754 binary64 values. Each bounds the error over $`Q`$ of one read-out (Appendix A) at level 6: in Euclidean norm over 256 coefficients for $`40\mathbf{u}/P^4`$, at $`X^0`$ for the head, in norm for the one-hot vector, and in norm for each of the eleven polynomials of $`\mathbf{x}`$. The first three hold under $`\mathsf{sk}`$, before the last stage of Table 6.

**The circuit.** Table 6 follows the levels. A look-up first computes the signed number of the run, in $`[-15, 15]`$, as an odd polynomial mod $`P`$. A ciphertext mod $`\pi`$ with unit 1 is then multiplied by $`\pi^{-3}`$ and read mod $`\pi^4`$, where its upper digits are unknown. Let $`w(y) = \prod_{s=-15}^{15}(y - s)`$, which is divisible by $`P`$ at such a $`y`$. An expansion $`\sum_{i \lt 4}a_i(y)w(y)^i`$ with $`\deg a_i \le 30`$ gives the map's value mod $`P^4`$ whatever these digits are. A sign $`e`$ lifts by $`(35e - 35e^3 + 21e^5 - 5e^7)/16`$, and the circuit leaves the 16 in the unit.

**Derived keys.** To derive the row of one digit at level $`l`$, work at the level $`l'`$ of Table 5, and let $`\Pi = q_l \cdots q_{l'-1}`$. Take the public pair $`(0, y)`$, where $`y`$ is $`\Pi`$ modulo the primes of the digit and 0 modulo the others. Apply the source's map to both halves and switch by the source, as often as listed. Relinearize has no map, and its switch multiplies the phase by $`\mathsf{sk}`$. Each switch uses the source's digits below $`l'`$ and all five special primes. Then multiply by the new key's special primes and divide by $`\Pi`$. An element of $`R_1`$ of norm $`n`$ has size at most $`175.28n`$ at each embedding. The factor rounds up $`\sqrt{61440/2}`$: the coefficients are real, and at each embedding the basis elements have size 1 and their squares sum to 0.<sup>[Lean](../lean/Graupel/Proof/NoiseRingOrbit.lean#L82 "Graupel.Proof.Noise.spread_held")</sup> A derived row's error keeps this size with $`n = 84{,}400`$, twice a dealt row's. This rests on the working levels, and no test of a block shows a level that is too low.

**Table 5.** Derived keys.

| Map | Level; special primes | Digits start at | Source, times | Working level |
|-|-|-|-|-|
| relinearization | 18; 5 | 0, 5, 9, 13 | relinearize, 1 | 25 |
| $`X \mapsto X^{5}`$; $`X^{25}`$ | 14; 13; both 5 | 0, 4, 8, 11 | rotate-source, 1; 2 | 20; 19 |
| $`X \mapsto X^{113}`$; $`X^{481}`$ | 12; 5 | 0, 4, 8 | rotate-source, 4; 8 | 18 |
| $`X \mapsto X^{449}`$; $`X^{385}`$; $`X^{257}`$; $`X^{129}`$ | 12; 5 | 0, 4, 8 | rotate-16, 1; 2; 4; 6 | 18 |
| $`X \mapsto X^{511}`$ | 12; 5 | 0, 4, 8 | invert-source, 3 | 22 |
| $`[1, 0, 0, i]`$, $`i = 1, \dots, 5`$ | 9; 4 | 0, 3, 6 | zeta11-source, $`i`$ | 18 |
| $`[1, 0, 2, 0]`$; $`[1, 0, 4, 0]`$ | 16; 5 | 0, 4, 8, 12 | invert-source, 4; 2 | 27 |

**Table 6.** The circuit by level.

| Stage | Plaintext | Levels | Operations |
|-|-|-|-|
| inner products | mod $`\pi`$ | 29 to 28 | 3,072 plaintext products, Horner's rule over $`X \mapsto X^{449}`$, then the sum with the image under $`[257, 2, 3, 5]`$ (Frobenius); a residue $`y`$ enters as $`y - \pi\lfloor y/\pi \rceil`$ |
| run numbers; quarters | mod $`\pi`$ | 28 to 18 | six odd polynomials of degree 767; two of degree 384 in $`\varphi^2`$, giving $`707^h`$ |
| lift of the maps | mod $`\pi^4`$ | 18 to 9 | six expansions in $`w(y)`$ |
| signs | mod $`\pi`$ | 18 to 14 | with $`y = 707^h`$ and $`707^2 = -1`$: $`\mathrm{sg}_1 = y^2`$ and $`\mathrm{sg}_0 = ((1 + 707)y^3 + (1 - 707)y)/2`$, each multiplied over $`z \lt 3`$ |
| lift of the signs | mod $`\pi^4`$ | 14 to 10 | the degree-7 polynomial, four times |
| one-hot vectors | mod $`\pi`$ | 14 to 7 | mask bits, spread by rotations, product of five factors; placed at the scale $`\pi^3`$ in free rows of the last wire |
| mixing and signs | mod $`\pi^4`$ | 10 or 9 to 7 | automorphisms and additions; a plaintext product takes each sign to level 9, carries $`q_9`$ and clears the free rows; then one product per wire |
| squares, mask bits | mod $`\pi^4`$ | 9 or 10 to 7 | prefix sums by rotation, three products |
| slots to coefficients | mod $`\pi^4`$ | 7 | wires 0, 1 and wires 2, 3 join as $`x + \sqrt{-7} \cdot x'`$; 16 baby and 16 giant steps send slot $`a`$ to $`X^a`$ |
| outputs | mod $`\pi^4`$ | 7 to 6 | heads by plaintext weights; $`\mathbf{u}`$ by products with the conjugate rows; $`\mathbf{x}`$ switched to $`\mathsf{ok}`$ |
| strands and heads | | 6 | partial traces by automorphisms and a key switch to $`\mathsf{ok}`$, as listed below |

**The last stage.** Each key switch here uses all special primes of its key. Where Tables 3 and 5 both hold a key for its map, it uses the key of Table 5. First multiply by the element dual to the weights under the trace (Appendix A), and by $`1/80 \bmod Q`$ for strands or $`1/128 \bmod Q`$ for heads, since the traces multiply by these gains. Then shift the seven one-hot vectors by $`X^{32k}`$ and add them. To *sweep* is to add the images under $`[1, 0, 0, i]`$ for $`i = 1, \dots, 4`$ at once, then under $`[1, 0, 0, 5]`$, then under $`[1, 0, 2, 0]`$ and $`[1, 0, 4, 0]`$ at once.

- *Strands.* Add the image under invert-zeta5 and sweep, which gives $`y`$. With $`y'`$ its Frobenius image, $`\mathsf{T}_0`$ is $`y + y'`$ plus its image under $`X \mapsto X^{257}`$, and $`\mathsf{T}_1`$ is $`X^{-1}(d - d')`$, for $`d = y - y'`$ and its image $`d'`$ under the same map. For $`i = 1, 2, 3`$, split each $`\mathsf{T}_j`$ into the sum and the difference with its image under $`X^{385}`$, $`X^{449}`$, $`X^{481}`$, and put $`\mathsf{T}_{j+2^i} = X^{-2^i}`$ times the difference. For even $`j`$, switch $`\zeta_5\mathsf{T}_j + \mathsf{T}_{j+1}/\zeta_5`$ to $`\mathsf{ok}`$. Multiply by $`1 - \zeta_5^2 - 2\zeta_5^3 + 2\zeta_5^4`$ for strand $`j`$, or by its conjugate for strand $`j + 1`$, and add the four parts in evaluation form.
- *Heads.* To merge $`y`$ and $`y'`$ at $`n`$ is to form $`y + X^ny'`$ plus the image of $`y - X^ny'`$. Merge head $`k`$ with head $`k + 4`$, then $`k + 2`$, then $`k + 1`$, at 128, 64 and 32 under $`X^{511}`$, $`X^5`$ and $`X^{25}`$, where head 7 is the pair $`(0, 0)`$. Sweep, add the images under Frobenius, $`X^{257}`$, $`X^{385}`$, $`X^{449}`$ and $`X^{481}`$ in turn, switch to $`\mathsf{ok}`$ and add the four parts in evaluation form.

**The certificate.** Each ciphertext down to the outputs carries a bound on its noise at each complex embedding, computed from public values, the bounds of Table 4 and the bound on a derived row above. The last stage carries none. Its noise has a fixed worst case, the further terms of Table 7, which holds for the steps listed above.

A block *passes* if three tests hold for each attempt. The first three bounds are at most 0x3969FDF8BCCE533D, 0x3866A09E667F3BCC and 0x3840000000000000, the largest binary64 values within the first three thresholds of Table 2. Each bound on $`\mathbf{x}`$ is at most the second of these. With each of these eleven bounds rounded up to a multiple of $`2^{-170}`$, their squares sum to at most $`2^{-243}`$, the square of the fourth threshold. Bit patterns are compared as unsigned integers, so a negative, infinite or undefined bound fails.

**What the proof takes from the evaluator.** For keys and rows inside Table 4's bounds, a block that passes, a challenge that passes the filters and any $`v' \in [0, P^4)`$, the ciphertexts of section 9 have the phases of Table 7.

**Table 7.** Phases over $`Q`$, mod 1. Norms are Euclidean, over coefficients unless embeddings are named. The norm over all 15,360 complex embeddings is at least 16 times the norm over coefficients. The error on $`v`$ is the head's bound plus 7 times the bound on $`\mathbf{u}`$, since $`c`$ has norm 7. The gamma row and the rounded constants of section 9.2 add under $`2^{-140}`$. The error on $`1 - b'`$ is $`\sqrt{11}`$ times the sum of the seven one-hot bounds, since the window refuses 11 cells, and the proof takes the weaker $`2^{-118.41}`$. These bounds, and the norm on $`\mathbf{x}`$, come from the thresholds of Table 2. The two further terms are the worst case of the last stage ([Lean](../lean/Graupel/Statement/Circuit/LastStage.lean#L197 "Graupel.Proof.Noise.Figures"), [proved](../lean/Graupel/Proof/NoiseSplitMain.lean), [test](../code/graupel/fhe/src/keys/tests.rs)), the fourth row is the worst case of the product in section 9.3 ([Lean](../lean/Graupel/Proof/TwoRowsSwitch.lean#L56 "Graupel.Proof.Two.Rows.switch_law"), [test](../code/graupel/fhe/src/lock/tests.rs)), and the fifth is [computed](../code/calc/graupel/spec_numbers.py) from the bound on the error of a row.

| Ciphertext | Phase | Error |
|-|-|-|
| $`\mathsf{ReadOut}`$ of $`\mathsf{ct}_x`$ | $`\kappa\mathbf{x}/q`$ | norm $`2^{-121.5}`$ |
| $`\mathsf{ct}_v`$; $`\mathsf{ct}_\delta`$ | $`(v/P^4 + \text{junk})\mathbf{1}`$; the same with $`\delta = v - v'`$ | $`2^{-101.49}`$ on the value; a further term of norm $`2^{-118.55}`$ over embeddings |
| $`\mathsf{ct}_b`$ | $`((1 - b')/P + \text{junk})\mathbf{1}`$ | $`2^{-118.46}`$ on the value; a further term of norm $`2^{-123.9}`$ over embeddings |
| $`\mathsf{Switch}_j(\mathsf{ct})`$, any $`\mathsf{ct}`$ | $`\mathbf{g}_j`$ times the phase of $`\mathsf{ct}`$ | norm $`2^{-110.09}`$ |
| $`\mathsf{ct}_z`$ | $`c\mathbf{s}_1/q`$ in components 0 to 4 | norm $`2^{-145.82}`$ |

## 9. Operations under the opening key

All steps here are exact, in integers mod $`Q`$.

### 9.1 Shares of a phase

For a signer set $`S`$, party $`i`$ has the Lagrange weight $`\lambda_i = \prod_{j \in S \setminus i}j/(j - i) \bmod Q`$. Its share of a phase is $`\mathsf{Share}_i(\mathsf{ct}) = \lambda_i\mathsf{ct}_1\mathsf{ok}^{(i)}`$, plus $`\mathsf{ct}_0`$ if $`i`$ is the least party of $`S`$. For polynomial $`j`$ of attempt $`k`$, let $`(w, m) = \mathsf{Place}(k, j)`$. $`\mathsf{ReadOut}`$ joins the shares of the four parts of ciphertext $`\lfloor w/2 \rfloor`$ into 240 components. Polynomial $`j`$ is the sum over $`r \lt 240`$ of component $`r`$ times the integer $`\mathsf{Weights}(k, j)_r`$ of Appendix A, mod $`Q`$.

### 9.2 The scalar, the reject bit and the key

For $`\mathbf{a} \in R`$ and strands $`\mathsf{U}_0, \dots, \mathsf{U}_{15}`$ put $`\mathsf{Dot}(\mathbf{a}, \mathsf{U}) = \sum_{i \lt 16}\bigl(\sum_{m \lt 16}\mathbf{a}_{16m+i}X^{-16m}\bigr)\mathsf{U}_i`$. A vector is read as the polynomial with these coefficients. The result holds the inner product at $`X^0`$ and junk at the other $`X^{16m}`$. Let $`\mathsf{Const}(y) = (\lfloor Qy/P^4 \rceil\mathbf{1}, 0)`$. For attempt $`k`$ of a block,

```math
\mathsf{ct}_v = X^{-32k}\mathsf{heads} - \mathsf{Dot}(c, \mathsf{U}^u_k) - \mathsf{Dot}(\mathsf{ac}(c), \mathsf{U}^\Gamma) + \mathsf{Const}(E_1),
```

```math
\mathsf{ct}_\delta = \mathsf{ct}_v + \mathsf{Const}(-v' \bmod P^4), \qquad \mathsf{ct}_b = \mathsf{Dot}(X^{32k}\mathrm{refused}(v'), \mathsf{U}^{\mathrm{hot}}), \qquad \mathsf{ct}_z = c \cdot (\text{signing-key row}).
```

### 9.3 The product by a lock secret

$`\mathsf{Switch}_j`$ multiplies a phase by $`\mathbf{g}_j`$ (a GSW product with two digits).

```
Switch(j, ct):
  for h in {0, 1}, g in {0, 1}:
    d[h][g] = ct[h] mod q[3g]*q[3g+1]*q[3g+2], centred, coefficient by coefficient
  for each half s in {0, 1}:
    y      = sum over h, g of d[h][g] * lock[4j + 2h + g][s]     in R2 mod Q*Q'
    out[s] = (y - (y mod Q', centred)) / Q'  mod Q
  return out
```

### 9.4 The lock

With $`T'`$ signers, a coordinate of the lock carries $`n_b = 4`$, 3 or 2 bits for $`T' \le 8`$, 32 or 128. Each signer owns $`n_c = \lceil 256/n_b \rceil`$ coordinates, in the order of signers, and the lock has $`n_cT'`$ coordinates. $`\mathsf{Encode}_i(\mathsf{uk})`$ cuts the string into $`n_b`$-bit symbols, low bit first and filled with zero bits, multiplies them by $`2^{11 - n_b}`$ and puts them in $`i`$'s coordinates, with 0 elsewhere. $`\mathsf{Decode}`$ maps a sum $`y`$ to $`\lfloor ((y + 2^{10 - n_b}) \bmod 2^{11})/2^{11 - n_b} \rfloor`$ and keeps the first 256 bits of each signer.

```
LockShare(i, ct_delta, ct_b, B[0..4]):
  ct[j] = Switch(j, ct_delta) for j < 4;   ct[4] = Switch(4, ct_b)
  for j < 5:
    y      = coefficients X^0..X^15 of each component of Share_i(ct[j])     # 960 values, component by component
    col[t] = the polynomial with coefficients y[240t .. 240t + 239], t < 4
    f[j]   = lines l = 0, 1, ... joined, line l being  sum over t of B[j][l][t] * col[t]  in R mod Q
  return the first n_c*T' values of  f[0] + P*f[1] + P^2*f[2] + P^3*f[3] + f[4]
```

Each $`\mathbf{B}_j`$ has $`\lceil n_cT'/256 \rceil`$ lines of four polynomials with coefficients in $`[-384, 384]`$. The shares sum to $`Q\Lambda`$ for $`\Lambda = \sum_{j \lt 4}P^j(\mathbf{B}_j\mathbf{g}_j)\delta/P^4 + (\mathbf{B}_4\mathbf{g}_4)(1 - b')/P`$. Here $`\mathbf{B}_j`$ acts on the 960 values of $`\mathbf{g}_j`$ as $`\mathsf{LockShare}`$ applies it to a share. Junk times $`\mathbf{g}_j`$ lies on $`X^{16}, \dots, X^{255}`$ and is not read.

## 10. Samplers

$`\mathsf{Gauss}`$ draws from the discrete Gaussian of deviation $`13.2`$ by a table. Let $`\mathsf{mass}_k = \lfloor 2^{128}g_k/(1 + 2\sum_{i=1}^{155}g_i) \rfloor`$ with $`g_k = e^{-25k^2/8712}`$, and $`\mathsf{tail}_k = \sum_{i \gt k}^{155}\mathsf{mass}_i`$ for $`k \lt 155`$. A draw reads 16 bytes as an integer $`x`$. Its size is the number of $`k`$ with $`\mathsf{tail}_k \gt \lfloor x/2 \rfloor`$, and it is negative if $`x`$ is odd. An implementation scans the whole table. As a check, $`\mathsf{tail}_0`$ is 0x7C21A7F063B9B5BC14E134EC1D3F5A7E and $`\mathsf{tail}_{154} = 11774187`$.

$`\mathsf{Noisy}`$ turns a share mod $`Q`$ into an integer mod $`M`$ with Gaussian noise around $`My/Q`$. It sums 20 draws with the weights $`1, 6, 41, \dots`$ ($`w_{i+1} = 7w_i - w_{i-1}`$, 19 weights) and a last weight from Table 8.

```
Noisy(stream, y, M):             # y in [0, Q), one value after another; w, k by the Draw's purpose
  centre = floor(y * M * 2^k / Q)
  noise  = sum over i < 20 of w[i] * Gauss(stream), drawn from i = 0 up
  return floor((centre + noise + 2^(k-1)) / 2^k) mod M
```

An implementation may take any integer centre within 2 of $`2^kMy/Q`$ mod $`2^kM`$ that does not depend on the stream. Its output then differs with chance under $`2^{-41}`$ per value.

**Table 8.** The four uses.<sup>[computed](../code/calc/graupel/spec_numbers.py)</sup>

| Use | Last weight | $`k`$ | Deviation | $`M`$ |
|-|-|-|-|-|
| $`\mathbf{y}`$ | $`587 \cdot 2^{43}`$ | 43 | 7,887.62 | $`q`$ |
| $`\mathbf{y}'`$ | $`765 \cdot 2^{42}`$ | 45 | 1,315.04 | $`q`$ |
| $`v`$; $`\mathbf{z}`$ | $`611 \cdot 2^{43}`$ | 55 | 2.00172 | $`2^8P^4`$; $`2^8q`$ |
| lock | $`650 \cdot 2^{43}`$ | 54 | 4.250945 | $`2^{11}`$ |

## 11. The offset pick

Let $`\mathrm{rd}(x) = \lfloor (2^{15}x + q)/2q \rfloor \bmod 2^{14}`$ for $`x \in [0, q)`$, and let $`\tilde{\mathbf{w}}`$ be the opened sum of rounded shares. Offset $`k \lt 2^{13}`$ is $`\mathbf{o}_k = (X^{k \bmod 512}, X^{\lfloor k/512 \rfloor}, 0, 0, 0)`$. Let $`\mathbf{A}_0`$ and $`\mathbf{A}_1`$ be the first two columns of $`\mathbf{A}`$, by coefficient.

```
Pick(mu, w~):
  for k < 2^13:
    p[k]     = w~ + rd(X^(k mod 512) * A0 mod q) + rd(X^floor(k/512) * A1 mod q)  mod 2^14
    score[k] = sum over the 1536 values y of p[k] of max(0, 122 - 512 + |((y + 512) mod 1024) - 512|)^2
  for the 16 values k of least (score[k], k), in this order:
    w1 = floor(((p[k] + 512) mod 2^14) / 1024)
    c~ = H(mu || w1Encode(w1), 48);   c = SampleInBall(c~)
    if Filters(c): return (k, w1, c~, c)
  return none
```

Here ExpandA reads at most 336 candidates for an entry and leaves missing values zero (chance under $`2^{-256}`$). SampleInBall reads at most 256 bytes of its stream, and a run that ends early leaves $`c`$ with fewer than 49 nonzero coefficients. Going on is safe, since such a $`c`$ fails the filters and is never used. $`\mathsf{Filters}(c)`$ holds if $`c`$ has 49 nonzero coefficients, $`\sum_{0 \lt k \lt 128}(cc^\ast)_k^2 \le 1250`$, each $`\lvert(cc^\ast)_k\rvert \le 12`$ for $`0 \lt k \lt 128`$, and $`\lvert c\rvert^2 \le 392`$ at each root of $`X^{256} + 1`$. The last test is defined in integers. Let $`\mathsf{cos}_k`$ be the integer nearest to $`2^{24}\cos(k\pi_0/256)`$, where $`\pi_0`$ is the circle constant. For each $`j \lt 128`$, with $`m_i = (2j+1)i \bmod 512`$, it asks $`(\sum_ic_i\mathsf{cos}_{m_i})^2 + (\sum_ic_i\mathsf{cos}_{m_i + 384 \bmod 512})^2 \le 392 \cdot 2^{48}`$.

## 12. The protocol

### 12.1 Keys, commitments and pads

The *group key* is the string $`\mathit{handle} \Vert T \Vert N \Vert \mathsf{pk} \Vert \mathit{tablehash}`$ of $`64 + 1 + 1 + 1952 + 64`$ bytes, and $`\mathit{kid} = \mathsf{Hash}(\texttt{key}; \text{group key})`$. The handle names this sharing and enters each view through $`\mathit{kid}`$. For a dealt key it is the table's hash, which is fresh with the key.

**The record.** Party $`i`$ stores, in this order, the group key, its number (one byte), its share $`\mathsf{ok}^{(i)}`$ by coefficient (322,560 bytes), $`N`$ pair keys $`k_{ij} = k_{ji}`$ with zero bytes at its own place, and a *coin key* $`\mathsf{ck}_i`$ of 32 bytes that it alone knows. For [resharing and the key file](graupel-keygen.md) the record continues with the committee's order number (8 bytes), its hash (64) and the handle of the sharing that it came from (64). A mark of one byte, 0 or 1, ends the encoding. The record keeps this byte as it was first written, under the checksum below. A host stores any later mark separately, so that writing it never rewrites the share. A loader refuses sizes outside $`2 \le T \le N \le 128`$, a number outside 1 to $`N`$, and a record whose committee hash, coin key or pair key toward another party is zero, as an interrupted write or erasure leaves them.

**The stored mark** is $`\mathit{kid}`$, the committee's hash, the party's number in one byte and $`\mathsf{PRF}_{\mathsf{ck}_i}(\texttt{mark}; \mathit{kid}, \text{committee's hash}, i)[32]`$, joined in this order. It serves no other record.

**The checksum.** At rest each record ends with the first 32 bytes of $`\mathsf{Hash}(\texttt{stored}; \text{record})`$, which a loader tests first. The checksum detects damage, not a deliberate writer: a writer who sees whether a load passes reads the store byte by byte, even under a tag,<sup>[measured](../code/experiments/attacks-graupel/tests/store.rs)</sup> so nobody else may write the store.

**Places.** A host keeps record and mark under their *place*, one party of one committee. A record with no committee stands under $`\mathit{kid}`$ and its number alone (section 13). The handle and the number alone would not suffice, since the dealer of another key can repeat both.

A dealer writes order 0, zero bytes for the origin and the mark 1. Its committee has order 0 and is written once, at the dealing. With no committee the field holds the hash of $`T`$, size 0, order 0 and no keys, which names no place, and such a share takes part in no resharing or erasure.

**The fresh string.** A party draws one fresh secret string $`\mathit{fresh}`$ of 48 bytes at the start of a batch, and takes all its coins in that batch from $`\mathsf{Draw}(\mathit{purpose}, j, \mathit{view}, \mathit{src}) = \mathsf{PRF}_{\mathsf{ck}_i}(\texttt{draw}; i, \mathit{fresh}, \mathit{purpose}, j, \mathit{view}, \mathit{src})`$. Noise and pads therefore repeat only together with the values under them. The nonce share $`\mathbf{y}`$ is the exception: it repeats with $`\mathit{bid}`$ and can then meet a new challenge.

A second honest signer whose string serves one process, which is never copied, answers each attempt once, so the pads on its pair keys hide all other answers. One repeat of $`\mathit{fresh}`$, beside $`T - 1`$ corrupt signers, gives the key.<sup>[measured](../code/experiments/resets/tests/graupel.rs "forgery from two signatures; the engine in the clear stands for the evaluation")</sup> Since the string and the party's keys also regenerate each erased value, the party erases the batch, $`\mathit{fresh}`$ included, once no attempt is unused and no session is open.

A commitment $`\mathit{cm}`$ is the first 64 bytes of $`G`$ on a label, a context and a 48-byte opener. An opener *opens* a listed commitment if this query gives it. Lists follow the order of the signer set $`S`$, which rises strictly. A pad is

```math
\mathsf{Pad}_i(\mathit{label}, \mathit{view}, j, \mathit{src}, M, n) = \sum_{i' \in S \setminus i}\pm\mathsf{Uniform}\bigl(\mathsf{PRF}_{k_{ii'}}(\mathit{label}; \mathit{lo}, \mathit{hi}, \mathit{view}, j, \mathit{src}), M, n\bigr) \bmod M,
```

with $`+`$ for $`i \lt i'`$, where $`\mathit{lo} \lt \mathit{hi}`$ are the two party numbers. Where no ciphertext goes with a draw or a pad, $`\mathit{src}`$ is 64 zero bytes, written none. Three hashes name ciphertexts. $`\mathsf{CtHash}(\mathsf{ct}) = \mathsf{Hash}(\texttt{ciphertext}; \mathsf{ct}_0, \mathsf{ct}_1)`$, by coefficient unless stated otherwise. $`\mathsf{LockHash} = \mathsf{Hash}(\texttt{lock-ciphertexts}; \mathsf{CtHash}(\mathsf{ct}_v), h_0, \dots, h_4)`$, where $`h_j = \mathsf{Hash}(\texttt{ciphertext-half}; \cdot)`$ on the second half of ct[j] in $`\mathsf{LockShare}`$ (section 9.4), written as a share is. $`\mathsf{BlockHash}`$ is $`\mathsf{Hash}(\texttt{ciphertexts}; \cdot)`$ on two parts. The first is one string of 137 such digests: the eight ciphertexts of $`\mathbf{x}`$ by coefficient, then in evaluation form the strands of $`\mathbf{u}`$ by attempt, the one-hot strands and the heads. The second is the block's 98 bounds, attempt after attempt in the order of section 8, each as its bit pattern in eight bytes.

Steps run in order: P1, P2, P3 and End once for a batch, then R1, R2 and R3 once for each session. A batch has one open session at a time, so a request for R1 is out of order while one is open. Each session needs all signers of the batch. A party may abandon a session between rounds. Its attempts are erased and stay used. The host drops a message out of order, by a framing of its own that names step, batch and session (section 13), and it then changes nothing. A wrong length or form counts as a failed check. A request for R1 that fails a check changes nothing. At any other failed check the party erases the whole batch and sends nothing more on it.

### 12.2 Preprocessing, for party $`i`$

```
P1(task = kid || blocks || S):                       # one byte for blocks and for each signer
  C0  the loaded table has the hash in the group key (at each step that reads the table)
  C1  kid is the party's own; 1 <= blocks <= 8; S rises strictly in 1..N, has T or more entries and holds i
  tid = Hash(task; task);   fresh = 48 random bytes;   op = Draw("coin", 0, tid, none)[48]
  cm  = G(commit-coin; tid, i, op)[64]
  send cm

P2(list of all cm):
  C2  the list holds cm at i's place
  send op

P3(list of all op):
  C3  the list holds op at i's place, and each opener opens its commitment
  piece[i'] = G(coin-piece; tid, i', op of i')[64]
  coin = G(coin; tid, S, list of cm, all pieces joined)[64]
  for b < blocks:  block[b] = Eval(G(block; coin, b)[48])
  C4  each block passes
  sid = Hash(session; tid, S, list of cm, coin)
  bid = Hash(batch; sid, BlockHash(block[0]), BlockHash(block[1]), ...)
  C5  this step, like P1, P2 and End, runs once for the batch; it covers all attempts
  for each attempt j = 7b + k:
    X    = ReadOut of Share_i on ct_x of block[b], attempt k          # 2816 values mod Q
    y    = Noisy(Draw("y", j, bid, none), X[0..1279], q)
    y'   = Noisy(Draw("y-prime", j, bid, none), X[1280..2815], q)
    w    = A*y + y' + Pad_i(pad-w, bid, j, none, q, 1536)  mod q
    op_j = Draw("opener", j, bid, none)[48];   cm_j = G(commit-w; bid, j, i, op_j)[64]
    body_j = rd(w) + Uniform(G(hide-w; bid, j, i, op_j), 2^14, 1536)  mod 2^14
    keep y, op_j and the attempt's ciphertexts; erase X, y' and w
  send bid, then all cm_j, then all body_j

End(reply = all cm_j of each signer in turn, then the sum of bodies for each attempt):
  C6  the reply holds the party's own commitments at its place
  view0 = Hash(view-bodies; bid, S, reply)
```

### 12.3 Signing, for party $`i`$

A request is $`\mathit{bid}`$ and then a strictly rising list $`J`$ of attempts, one byte each. $`M'`$ is the message $`\mathit{msg}`$ formatted with its context $`\mathit{ctx}`$ as in FIPS 204, Algorithm 2, and $`\mu = H(H(\mathsf{pk}, 64) \Vert M', 64)`$. So $`M'`$ starts with the byte 0. [Key generation](graupel-keygen.md) adds a second kind of request, for its key file, with no context and no message. There the party forms $`M'`$ from its own stored data, as the byte 255 and a hash, which no pair $`(\mathit{ctx}, \mathit{msg})`$ can give, and a check on its stored mark stands in place of C7.

```
R1(request = bid' || J, ctx, msg):
  C7  ctx has at most 255 bytes, and the party's application approves (kid, S, ctx, msg)
  C8  bid' = bid; J is not empty, rises strictly, and names unused attempts below 7*blocks;
      the same act marks them used, and they stay used when they are erased
  view1 = Hash(opening-view; view0, J, mu)
  e[i'][l] = PRF_k(i,i')(view-key; lo, hi, view1, l)[32]   for i' in S \ i, l in {i, i'}
  vkey     = xor over i' of e[i'][i]
  send op_j xor G(view-mask; view1, i, vkey, j)[48] for j in J, then e[i'][i'] for each i'

R2(list of all openers, signer after signer):
  C9  the list holds the party's own openers, and each opener opens its commitment under bid
  view2 = Hash(view-openers; view1, J, S, list)
  for j in J:
    w~ = sum of bodies - sum over i' in S of Uniform(G(hide-w; bid, j, i', op of i'), 2^14, 1536)  mod 2^14
    (k, w1, c~, c) = Pick(mu, w~); if none, erase attempt j and go on
    send Noisy(Draw("v", j, view2, CtHash(ct_v)), value 0 of Share_i(ct_v), 2^8 P^4)
           + Pad_i(pad-v, view2, j, CtHash(ct_v), 2^8 P^4, 1)  mod 2^8 P^4

R3(list of v', five bytes for each live attempt):
  C10 each v' is below P^4
  view3 = Hash(view-values; view2, live attempts, list)
  for each live attempt j:
    uk = Draw("unlock", j, view3, LockHash)[32]
    B[n] = Uniform(G(lock; bid, j, c~, n, digit 3 - n of v' in base P), P, .) - 384   for n < 4
    B[4] = Uniform(G(lock; bid, j, c~, 4), P, .) - 384        # all five: line by line, column by column
    send Noisy(Draw("lock", j, view3, LockHash), LockShare(i, ct_delta, ct_b, B), 2^11)
           + Encode_i(uk) + Pad_i(pad-lock, view3, j, LockHash, 2^11, n_c*|S|)  mod 2^11
    send 2^8*y + Noisy(Draw("z", j, view3, CtHash(ct_z)), values 0..1279 of Share_i(ct_z), 2^8 q)
           + Pad_i(pad-z, view3, j, CtHash(ct_z), 2^8 q, 1280)
           + Uniform(G(mask-z; bid, j, i, uk), 2^8 q, 1280)  mod 2^8 q
    erase all values of attempt j
```

In R2 and R3, section 9.2 is read for the block $`b`$ and the attempt $`k`$ to which P3 gave the number $`j`$; the $`k`$ that $`\mathsf{Pick}`$ returns numbers the offset alone. Values of a share are listed component after component, and digit 0 is the lowest. Each sent value or list of values is a vector of its own, in the order of $`J`$, and in R3 the lock comes before $`\mathbf{z}`$ for each attempt. All go in one message per round. With no live attempt, R2 and R3 send empty messages.

The mask in R1 keeps a party's openers hidden until each other honest signer has sent on the same view. The proof for adaptive corruption needs it.

Among exact builds, the view, the table and $`\mathsf{ct}_v`$ fix all five outputs of $`\mathsf{Switch}`$. $`\mathsf{LockHash}`$ still names their second halves, since two honest builds that round $`\mathsf{Switch}`$ differently would otherwise each sign alone, and together give $`\mathsf{ok}`$ away beside $`T - 1`$ corrupt shares: in 21 attempts of 17 signers at 16 of 17, and in 254 of two signers at 2 of 3, where the numbers of the parties give one of the two a weight of $`-1/3`$ (an integer weight showed nothing).<sup>[measured](../code/calc/security/attacks-graupel-switch.py)</sup> At 2 of 3, if one build adds 1 to one of these halves, a coordinator with the third share reads 128 equations modulo 3 from each attempt that opens with small noise.<sup>[Lean](../lean/Graupel/Witness/Builds/Claims.lean#L309 "Graupel.Builds.claims")</sup> A difference in a first half adds only a public value.

### 12.4 The coordinator

The coordinator needs the group key and no table, and for the key file also [the report of the sharing](graupel-keygen.md#9-the-key-file-and-old-shares). No security claim rests on its steps. It relays the lists of P1 and P2 and adds the bodies of P3 mod $`2^{14}`$. It takes $`\mathit{bid}`$ from P3, stops if signers differ on it, and forms $`\mathit{view}_1`$ as they do. It xors the values addressed to each signer into that signer's $`\mathit{vkey}`$, unmasks the openers and returns their list. It opens $`\tilde{\mathbf{w}}`$ and runs $`\mathsf{Pick}`$ as the parties do. In the code it also ends its batch, and sends no list, if an opener of P2 or R1 does not open its commitment. After R2 it returns $`v' = \lfloor (\text{sum} + 2^7)/2^8 \rfloor \bmod P^4`$, for the sum mod $`2^8P^4`$.

```
Finish(j):                                            # after R3
  uk[i] = Decode(sum of lock shares mod 2^11), for each i in S
  d     = sum of z shares - sum over S of Uniform(G(mask-z; bid, j, i, uk[i]), 2^8 q, 1280)  mod 2^8 q
  z     = floor((d + 2^7) / 2^8) + o_k  mod q, centred
  h     = [HighBits(A*z - c*t1*2^13) != w1], coefficient by coefficient
  if h has more than 55 ones, or z leaves (-2^19, 2^19]: return none
  sig   = sigEncode(c~, z, h);  return sig if Verify_internal(pk, M', sig), else none
```

The code also tests that $`\mathsf{UseHint}`$ leads back to $`\mathbf{w}_1`$. This differs from the lines above only at a collision of $`H`$ on 48 bytes. If no attempt gives a signature, the coordinator starts a new session on unused attempts, or a new batch.

## 13. Duties that no check enforces

The bound of the proof holds for at most $`2^{64}`$ blocks and $`2^{60}`$ attempts on one key. A block counts once at each party's P1, and an attempt at its first R1. So above 112 signers the cap on blocks binds first, at $`2^{59.8}`$ attempts for 128 signers. Nothing in the protocol counts them.

The proof also takes each duty below as given. No check of the protocol enforces it, and each row gives what a breach can do.

| Duty | What a breach can do |
|-|-|
| The table is the one that key generation made, with rows as in section 7. | A false lock, conjugate or gamma row opens the lock on rejected attempts, unseen: a run reads 25 of 25, 11 of 20 and 20 of 20 rejected responses, and 0 of 20 on a true table.<sup>[measured](../code/calc/security/attacks-graupel-false-table.py)</sup> Their responses reveal the key in $`2^{25}`$ to $`2^{28}`$ attempts, depending on which responses open and on whether $`\mathbf{t}`$ is known in full.<sup>[measured, scaled](../code/calc/security/attacks-graupel-rejected.py)</sup> |
| A party forms shares only of ciphertexts that it computed itself, from the very table bytes that it hashed itself for check C0. It takes no block, derived key, strand or bound from the coordinator, another process or a disk. | Shares of chosen ciphertexts reveal $`\mathsf{ok}`$, in at most 732 answers of R2.<sup>[proof](../proofs/under-encryption.md#1-a-chosen-ciphertext-reads-the-key)</sup> Signers that take a block from elsewhere give $`\mathsf{ok}`$ away in six attempts, or $`\mathbf{s}_1`$ in two, with nobody corrupt.<sup>[measured](../code/calc/security/attacks-graupel-block.py)</sup> |
| $`\mathit{fresh}`$ never repeats under one coin key, also after a restart, a restored disk or a cloned machine. | The other signers replay their openers, the batch repeats with all attempts unused, and two challenges on one nonce reveal the key: a forgery from two signatures on the crate,<sup>[measured](../code/experiments/resets/tests/graupel.rs)</sup> and from two batches on one approved message in the model.<sup>[measured](../code/calc/security/attacks-graupel-steps.py)</sup> |
| A batch lives in one process's memory and is never copied, restored or written to disk. A party keeps at most one batch for each $`\mathit{bid}`$. | Two challenges on one nonce reveal the key.<sup>[measured](../code/experiments/resets/tests/graupel.rs "forgery from two signatures on the crate")</sup> Copies of the last round give [a lock secret](../proofs/graupel-variants.md#the-lock-fails-open) in four runs beside $`T - 1`$ cheaters.<sup>[measured](../code/calc/security/randomness-graupel-last-round.py)</sup> |
| The whole stored record is authentic at rest, and a host loads it only if the checksum of section 12.1 holds. | Whoever can write it swaps the table and its hash, and responses then leave that the true test rejects,<sup>[measured](../code/calc/security/attacks-graupel-record.py)</sup> or zeroes residues of the share, and later messages then reveal the key. In a resharing a page of zeros serves with no corrupt party: 40 exact equations a run, and 30 runs gave its 1,171 residues.<sup>[measured](../code/calc/security/attacks-graupel-reshare-lists.py)</sup> In signing the known move needs zeros over five of the six primes, and the pad must come off: beside $`T - 1`$ corrupt signers, with the hole at each signer, or with a hole that ends inside a pair key at $`T = 2`$. One attempt then gives one equation, so about 15,360 attempts give $`\mathsf{ok}`$ (scaled from 1,540 and 2,564 on rings of 6 and 10 components).<sup>[measured, scaled](../code/calc/security/attacks-graupel-record.py)</sup> One hole with whole pair keys and nobody corrupt, or one page, showed no exact equation in signing (0 of 7).<sup>[measured](../code/calc/security/attacks-graupel-record.py)</sup> |
| The share, the pair keys and the coin key stay secret, and noise follows section 10. | Known or narrow noise on the lock reveals a lock secret: beside $`T - 1`$ cheaters at 17 signers one rejected attempt gives $`\mathbf{g}_4`$, and later rejected responses open.<sup>[measured](../code/calc/security/randomness-graupel-lock-noise.py)</sup> Known noise on $`\mathbf{z}`$ at two honest signers reveals $`\mathbf{s}_1`$ through their roundings, in about 80 responses on a ring cut to degree 256.<sup>[measured](../code/calc/security/randomness-graupel-known-draws.py)</sup> |
| A key serves one form and one version of this file. No byte of $`\mathit{kid}`$, a task, a report or a request to reshare names either, so operators fix both with the committee. | Two forms or versions on one share act as unequal builds, and no proof covers them. |
| The application approves by its own rule, and the party forms $`\mu`$ itself. | The coordinator picks the message, and gets a signature on a message that nobody approved.<sup>[measured](../code/calc/security/attacks-graupel-steps.py)</sup> |
| A host holds one record for each $`\mathit{kid}`$ and number, tests this in one step with each write, and keeps approvals, batches and runs of a resharing under their record, as it keeps marks under their place. Such a run reads this record alone and ends in the act that removes it. An approval comes with the number and the hash of the committee, or, with none, with the dealer and list, and the host files it only with a record that has these. Approvals and batches end with their record too, and each write ends all that a lost record has left under this $`\mathit{kid}`$ and number or at this place, and nothing under a record that still loads. A link of a dealer names committee and number when it opens, opens only while the host holds this place, and its key, with each secret that forms it, also ends in the act that erases this place. It takes a record from a dealer only with the table's hash as handle, order 0 and a zero origin. | A group key is public. So a second, corrupt dealer can hand the host a record with the same $`\mathit{kid}`$, also that of a generated or moved key, and an approval given there serves a batch on the true record.<sup>[measured](../code/calc/variants/second_graupel_sized.py "played for a dealt and for a moved key")</sup> A false order keeps a record from being retired. |
| A step runs whole and once. No byte leaves before its message is complete. A party that sends a message again sends the same bytes, and a step that is cut short erases the batch. | Two values under one pad reveal their difference. A second R3 on an erased $`\mathbf{y}`$ reveals $`\mathbf{y}`$: the two messages differ by $`\mathbf{y}`$, and one signature then gives $`\mathbf{s}_1`$.<sup>[measured](../code/calc/security/attacks-graupel-steps.py)</sup> |
| The host passes on only the list or reply that is due for this batch and session, since none names its round. | A stray one can erase the batch or spend the attempts of the open session: a list of P2 in place of the reply to R1 erases the batch, and an old list of $`v'`$ spends the attempts.<sup>[measured](../code/calc/security/attacks-graupel-steps.py)</sup> Only progress rests on this row, since the coordinator may send any bytes as the due reply. |
| The host ends a batch by a rule of its own, such as its age, open sessions included. | A coordinator that stops leaves $`\mathit{fresh}`$, the keys and the share of the batch in memory, and the batch fills the host's cap. |
| The input of a pad, stream or draw determines the value under it. | Otherwise a difference of secrets shows. For the pad of the lock, with $`v'`$ in neither $`\mathit{view}_3`$ nor $`\mathsf{LockHash}`$, split replies give $`\mathbf{g}_0`$ in 23 attempts at 2 of 5 beside one corrupt signer, and a false top digit then opens rejected attempts under all rules.<sup>[measured](../code/calc/security/attacks-graupel-split-values.py)</sup> |
| All signers derive equal public values: $`\mathbf{A}`$, $`c`$, $`\mathbf{o}_k`$, the Lagrange weights, $`\mathbf{B}_j`$, and the read-out weights. | Each pad of R2 and R3 hashes $`\mathsf{ct}_v`$ or $`\mathsf{ct}_z`$, which change with $`c`$, and $`c`$ changes with $`\mathbf{o}_k`$. No pad hashes the other values, so unequal builds cancel pads over unequal maps of the shares. Two honest builds that read $`\mathbf{B}_j`$ in another order can show equations on the errors of the five switched ciphertexts. Take them as signers 1 and 4, beside $`T - 1`$ corrupt signers. The pads cancel, the sum is off by a public map of the weighted share of signer 4, and this share is $`-\mathsf{ok}/3`$ plus a known term. So an accepted attempt shows one linear equation modulo 3 at each coordinate of the lock. The move needs 80 coordinates of the lock for each component, 4,800 on the specified ring. On rings of 6 and 10 components, with 9 and 10 signers, 3,063 and 3,140 attempts gave a forgery, and the specified ring takes this count with 38 or more signers, two of them honest.<sup>[measured, scaled](../code/calc/security/attacks-graupel-matrices.py)</sup> A wrong Lagrange weight at one signer gives the same in 3,099 attempts.<sup>[measured](../code/calc/security/attacks-graupel-weight.py)</sup> The test vectors catch such a build, and a deployment can hash these values into $`\mathit{bid}`$ and the views, which chain. |
| Each attempt has its own unlock string. | The lock of a passed attempt would unmask a rejected one. With a draw that names the attempt neither by its number nor by $`\mathsf{LockHash}`$, 8 of 8 rejected responses are read,<sup>[measured](../code/calc/security/attacks-graupel-steps.py)</sup> and about $`2^{26}`$ attempts give the key.<sup>[measured, scaled](../code/calc/security/attacks-graupel-rejected.py)</sup> |
| A party reads $`\mathsf{ct}_x`$ only through $`\mathsf{ReadOut}`$, and other phases only at the listed coefficients. | The unread parts hold each mask's cell, and junk depends on the nonce and the key. Opened junk gives the key: at most 3,360 attempts with all 16 powers of $`X^{16}`$ of $`\mathsf{ct}_v`$ sent, with $`t`$ in full.<sup>[measured](../code/calc/security/attacks-graupel-junk.py)</sup> |
| The evaluator reads no secret and mixes no tables or block identifiers, its bounds are true, and it derives keys, strands and heads by the steps of section 8. | An understated bound voids the smudging. On a model in which the error of the heads reads one row's error and stands about $`2^{80}`$ above its bound, the low bits of $`v`$ give that row's key, in about 1.7 million attempts for a row under $`\mathsf{sk}`$.<sup>[measured, scaled](../code/calc/security/attacks-graupel-bounds.py "run on rings of degree 256 and 1,536, with a zero row in place of a row under sk")</sup> |
| No branch, index or time depends on a share, a draw or a value not yet opened. The count of reads that $`\mathsf{Uniform}`$ drops may show, and so may the count of draws that a dealer refuses (Appendix B). | Side channels are outside the model. |
| No value that a party holds for a batch changes in memory: the loaded table, the share and its weighted form, the keys, the nonce share, $`c`$ between R2 and R3, and each decryption share after its ciphertext is hashed. C0 compares the hash formed at the load, and no test finds such a change. | A fault costs the corruption of its party. At 3 of 4 with two corrupt signers, faults that the adversary picks, in the decryption share of one of two honest signers, give the key from 9 responses.<sup>[measured](../code/calc/security/randomness-graupel-faults.py)</sup> [A loader](../security/randomness-faults.md#confining-a-fault-to-its-batch), which this file does not specify, confines faults at one signer of a batch if it refuses sets of under $`T + 1`$.<sup>sketch; [measured](../code/calc/security/randomness-graupel-faults.py) at 3 of 4</sup> |
| The host shows the network that a call failed, and not why. | The model has no such output. We know no harm. |
| At most $`2^{64}`$ blocks and $`2^{60}`$ attempts, counted as above, are run on one key. | The bound of the proof ends there. |

In Lean a party also refuses a batch whose $`\mathit{bid}`$ it has made before, dropped batches included. A host need not keep that list. The party's own fresh commitment enters $`\mathit{bid}`$, so the written proof meets a repeat only on a collision. The classical bound, at each of the counts below, also holds in Lean with no such list, in a game where each process holds one batch, none is copied, and no party starts twice on one string and task.<sup>[Lean](../lean/Graupel/Resets/Once/Main.lean "Graupel.Resets.Once.unrepeated")</sup> The quantum bounds and the bounds on the code keep the list.

**A count against a bad source.** A host can keep the duty on $`\mathit{fresh}`$ against its source alone. It forms $`\mathit{fresh}`$ from a count of 8 bytes and 40 bytes of the source. The count lies under $`\mathit{kid}`$ and number and is durable before the first byte of the record. It is set up once, and no write or removal of a record ends or lowers it. Report, tags and mark ask that it loads. One act, which overlaps no other start on this record, reads the count, writes the next value durably, whole or not at all, and gives this value to one batch, before the message of P1 leaves. The count never wraps. While its last value is missing or fails no batch starts, no older value serves in its place, and no word sets it back, so a count that fails for good costs the place. A loss of the count that the host cannot see counts as a restored disk. With no copied process and no restored disk, no start then repeats, so each honest signer is good in the sense of [the proof on resets](../proofs/resets-graupel.md#2-the-game). Its Theorem 1, on a dealt key under static corruption, then holds for a source of this string that is stuck, known or chosen, also beside $`T - 1`$ corrupt signers.<sup>proof; [Lean](../lean/Graupel/Resets/Once/Main.lean "Graupel.Resets.Once.under_count") for classical queries, with no disk in the game</sup> All other draws of the host still take a sound source. After a restored disk the 40 bytes guard alone, and two among $`2^{64}`$ strings of a sound source meet with chance $`2^{-193}`$ in place of $`2^{-257}`$. The count does nothing against a copied process. It is an option, and changes no message, record or code, since the caller gives the string.

The proof counts a message as signed in one of two ways. It is *opened* once all honest signers of a session have sent R1 on one view. It is *released* once all honest signers have sent R3 on the same inputs of the pads for an attempt with $`v' = v`$ that the test accepts, which the stronger theorem counts. [Lean](../proofs/graupel.md#10-what-does-lean-cover) has both counts in a coarser form, and one between them, at R3 whether or not the attempt passed. For a generated key [the count at the release](../proofs/graupel-release.md#2-the-theorems) is proved on paper, read on the key that the table holds. A party never learns the verdict, so an application counts a message as signed once it has sent R1, and records this durably before the message leaves. An approval bounds neither attempts nor signatures, since one request may open 56 attempts.

### The dealer

A dealt key adds the following duties for the dealer and for the hosts that receive its records.

| Duty | Consequence |
|-|-|
| A dealer writes the committee into all records or none. | Records that take a committee later move a key that was dealt to stay, and no key file retires the other shares. |
| Each party finds its own ML-KEM key at its number, if the record names a committee, and reports the hashes of its stored record and table on the dealer's own link, which is private and authentic, since the record is secret. Once all reports match, the dealer erases and then publishes $`\mathsf{pk}`$, with the form, the group key and the committee's hash, or with none the list of holders. It stores the string that it will publish, already authenticated, in the write that erases (rule N5 below), or a crash between the two loses a key that all hold. After a set time it erases, as N5 allows, and gives the key up. The dealer stores which holder has which number before it sends, a retry keeps this map, and a new holder takes a new dealing. All that it stores for a deal (this map, and any seed, record, table or key of a link) ends with one checksum as in section 12.1, which it tests first at each read, and nobody else writes there. After a report that does not match, a failure of this checksum while no mark *ending* stands (N5), or a string on a wrong link, the dealer sends and publishes nothing more of this deal, erases it, and draws anew all that it deals: the values of Table 4, the signing key among them, the polynomials that share them, and each further secret of its form (the reference dealer: on a fresh 64-byte seed), on a new committee if the record names one. A cheater that withholds or falsifies its report chooses among deals, so the bound for the key in use is that of the proof times the number of deals, which the application caps. The link that carries a record keeps past traffic secret, or else the dealer erases its keys of these links, and a host's key of the link serves this record alone and is erased with the share. All forms with a dealer keep this rule. | A false record that comes first bars the true one: the host refuses the true record,<sup>[measured](../code/calc/variants/second_graupel_sized.py)</sup> and $`N - T + 1`$ such hosts end a key in use. Under all rules the deal is then void (4 of 4 plays); without the tests on reports the key is published and lost (2 of 2 and 4 of 4).<sup>[measured](../code/calc/variants/graupel_deals_inputs.py)</sup> Signing rests on pair keys that come with the record. One silent party keeps the dealer's secrets alive. A deal that is read back with a hole of zeros can meet all reports, and a seed of zeros, a sharing of lower degree or a share with a hole then gives the key. Without the checksum, zeros over the seed of the polynomial give the key in 4 of 4 plays.<sup>[measured](../code/calc/variants/graupel_deals_inputs.py)</sup> |

The code leaves the steps around a deal to its caller. [Table A of the proof](../proofs/graupel.md#13-the-dealer-its-reports-and-new-deals) lists their inputs at the dealer, at hosts and at users, beside [a table for hosts with several records](../proofs/second-committees.md#5-graupel) and [tables for places and operators](../proofs/graupel-keygen.md#13-hosts-operators-and-readers). Where these tables ask more than this file, they bind, and those for hosts, places and operators bind on a generated or moved key too. The main rule that they add narrows the retry: the dealer sends each number one record, marked durably before it leaves, so a lost record takes a new deal, unless its sealed bytes can leave again under a key that serves this record alone. Otherwise a network that holds strings back could hide a record that went to a cheater on a wrong link. Operators remove the records of a deal that was given up only on the word *void* of rule N4.

Two rules bind the dealer's store and this word, beside [rule N0](graupel-keygen.md#9-the-key-file-and-old-shares) and [the rule on erasure](definitions.md#erasure). The *string* is the one that the dealer publishes, and *end* is the act that stores it.

| Rule | Text | What it stops |
|-|-|-|
| N4 | Deal and string are filed under the name of the deal. The dealer says *void* only if the name is listed among the voids and neither a deal nor a string of this name stands, whole or failing. It says so under a fresh key of this deal that lies apart, outlasts a void, enters no backup, and is erased in the act *end* before the string is written. Its public half reaches the operators with that for the links. Each enters it once, with the holders of its link, and takes *void* for a record under this half alone. | A dealer that is read later, or an honest one after failed loads and a crash, says *void* on a key in use, and operators remove its records. |
| N5 | A deal is one record of [the rule on records](../proofs/erasure-hosts.md#8-records). Before the deal, its name is also written to a record beside it, which holds no secret and takes a new name only while the record of the deal serves with no deal and no string. A void of a deal that fails takes the name from there. Each later version, the end and the void are writes. The version of the end holds name and public string, and that of a void holds the name alone and is written after the entry in the list of voids. A version that holds a string is never voided. A deal that fails is dropped only while no string can stand there. For this the dealer writes a mark *ending* beside the name. Each *end* first makes the mark durable. It goes only with a new name, and counts as standing unless the record of the name serves without it. While it stands, a deal that fails is neither dropped nor listed. The key of N4 is a record of its own, at a position that is fixed with those of deal and name, written after the name and before the deal, and its erasure ends before the end is written. Else the key goes on a word of the dealer's operator, once the record of the deal serves with no deal and no string, and the record of the name takes a new name only once it has gone. The string, the states *published* and *void*, and a backup of strings are words of rule 7 there. | A cut write leaves bytes of the deal behind, and one read after the end gives the key. |

Under both rules a dealer that is read once its string has left shows no secret of the deal, on the terms of the rule on records, and nobody says *void* on this deal short of a forgery under the key of N4.<sup>[proof](../proofs/graupel-erasure.md#3-proof); [computed](../code/calc/security/erasure-graupel-dealer.py) for one deal</sup>

## 14. Message sizes

**Table 9.** Bytes for a batch of $`a`$ attempts and a session of one attempt, with $`T'`$ signers.<sup>[computed](../code/calc/graupel/spec_numbers.py)</sup>

| Round | A party sends | A party receives |
|-|-|-|
| P1 | 64 | $`65 + T'`$ before; $`64T'`$ after |
| P2 | 48 | $`48T'`$ |
| P3 | $`64 + 2752a`$ | $`(64T' + 2688)a`$ |
| R1 | $`48 + 32(T' - 1)`$ | 65, $`\mathit{ctx}`$ and $`\mathit{msg}`$ before; $`48T'`$ after |
| R2 | 6 | 5 |
| R3 | $`\lceil 11n_cT'/8 \rceil + 4960`$ | |

The lock takes 176, 264, 616, 2,011, 11,792 and 22,528 bytes at $`T' = 2`$, 3, 7, 17, 67 and 128. The framing that carries $`\mathit{ctx}`$ and $`\mathit{msg}`$ and names the batch of a reply is outside this file. No approval gates a batch or a request for the key file, so a deployment caps its live batches, and a party may refuse that request once it holds a valid key file for its sharing.

## 15. Test vectors

| File | What it pins |
|-|-|
| [core/vectors/parts.txt](../code/graupel/core/vectors/parts.txt) | encodings, hashes, draws, pads, samplers, the key test, $`\Gamma`$, the offset pick, the window, the table's form, the last weights and the constant of $`\mathsf{Round}`$ in Appendix B, and $`\mathsf{BlockHash}`$ on stand-ins |
| [core/vectors/run.txt](../code/graupel/core/vectors/run.txt) | a whole run at 2 of 3, on a stand-in that encrypts section 5's plaintexts afresh, with no read-out weights and no strands |
| [core/vectors/table.txt](../code/graupel/core/vectors/table.txt) | the whole table of one deal by Appendix B, kind by kind, and its hash |
| [fhe/vectors/parts.txt](../code/graupel/fhe/vectors/parts.txt) | ring arithmetic, rows, the product by a lock secret, the lock's mask and the block in the clear |
| [fhe/vectors/readouts.txt](../code/graupel/fhe/vectors/readouts.txt) | the weights, $`\mathsf{ReadOut}`$, $`\mathsf{ct}_v`$ without its constant $`E_1`$, $`\mathsf{ct}_b`$ and the order within the ciphertexts of $`\mathbf{x}`$ and within the others, on uniform ciphertexts |
| [fhe/vectors/block.txt](../code/graupel/fhe/vectors/block.txt) | digests of one homomorphic evaluation |

The README beside each file gives its inputs, and fhe/tests/block.rs gives those of the last. [A separate Python program](../code/graupel/core/reference) reproduces each line of the first five files but one. That line, certificate steps, pins floating-point output of the code and is no part of this specification. The program does not run the homomorphic evaluation, so Tables 5 and 6, the first three rows of Table 7 and the weights of strands and heads in Appendix A rest on the code and the proof.

## Appendix A. Read-out weights and conjugate factors

A phase under $`\mathsf{sk}`$ or $`\mathsf{ok}`$ is $`y/\pi^4 \bmod Q`$ for a short $`y`$ that is congruent to a known unit $`F`$ times the plaintext. Over $`Q`$ this is $`-Q^{-1}y\bar\pi^4/P^4`$ plus noise, mod 1. Evaluating $`\zeta_5, \zeta_7, \zeta_{11}`$ at a slot row is linear in the 240 components, which gives weights mod $`P^4`$. They matter only modulo $`\pi^4`$, so they are reduced to size under $`2^{20}`$. Elements of $`\mathbb{Z}[\zeta_5]`$ have the four coordinates of section 4, and pairs are elements of $`\mathbb{G}_4`$.

```
Z[e]  = psi0^(512 e), e mod 385                # psi0 = (7 + sqrt7)^(3 P^6)
PI4   = pi^4     = [-529061, -806786, -529061, -806786]
BAR4  = pibar^4  = [-806786, -529061, -806786, -529061]
D     = 340837298064                           # sqrt(-7) = D*sqrt7 at each slot
C     = 1335847                                # the value of pibar^4 at each slot
F     = 16 / (q6 q7 q8 q10 q11 q12^2 q13^2) mod P^4 = 117630092161
Exp(r, m) = (77*2^(1 + 2*floor(m/10) + a), 55*3^b, 35*2^(m mod 10 + c)) mod 385,  r = 60a + 10b + c
near(y)   = floor((2y + P^4) / (2 P^4))
T(t, x)[a] = sum over i of x[i] * (coordinate i of t * zeta5^(2^a))      # transposed product

Weights(k, j):
  (w, m) = Place(k, j);  part = w mod 2;  K = K1 if j < 5 else K2
  x[r] = Z[sum of Exp(r, m)][part] * (-Q * K / (C * F * D^part))  mod P^4,  r < 240
  for each t < 60, on the four values x[60a + t]:  x = x - T(PI4, near(T(BAR4, x)))
  return x

ConjFactor(i, j):                              # an element of R1 with X^0 alone
  (w, m) = Place(i if i < 3 else 6, j);  part = w mod 2
  if i >= 3 and floor(w/2) != i - 3: return 0
  val = Q * q7 * 40 * (1 if j < 5 else 6) / (C * F * 385 * (7 D)^part)  mod P^4
  x[r] = first coordinate of  val * sqrt7^part * product over e in Exp(r, m) of (Z[-e] - 1)
  for each t < 60, on the four values x[60a + t]:  x = x - PI4 * near(BAR4 * x)
  return x
```

$`\mathsf{ReadOut}`$ does not depend on the slot rows with $`z \ne 0`$ or on the free rows. The conjugate factors are chosen as follows. Let $`y \equiv F \cdot \text{plaintext}`$ for a ciphertext of $`\mathbf{x}`$, and $`y' \equiv \sum_j\mathsf{ConjFactor}(i, j)\mathbf{s}[j]^\ast/q_7`$, both mod $`\pi^4`$. Then the 240 components of the phase $`yy'/\pi^4`$ sum to $`40Q\mathbf{u}/P^4 \bmod Q`$, up to noise. The circuit multiplies at level 7 and then drops $`q_6`$. Conjugate rows 0 to 2 serve attempts 0 to 2 on the first ciphertext of $`\mathbf{x}`$ and attempts 3 to 5 on the second. For attempt 6, row 3 meets the first ciphertext and row 4 the second, and the two products are added.

The strands use weights of the same form. They are all 1 for $`\mathbf{u}`$, and 1 at component 0 for $`\Gamma`$. For a one-hot vector they read the second ciphertext of $`\mathbf{x}`$ before its switch to $`\mathsf{ok}`$, at its free row, where the exponent for $`\zeta_7`$ is $`55 \cdot 3^{2z + b}`$. They take the second coordinate, the $`F`$ above and $`K = 259^{-1} \bmod P = 481`$. The dropped primes leave the unit $`259F(P/\pi)^3 \bmod \pi`$ on these vectors, so the row holds $`259P^3X^{\mathsf{cell}_k}`$.

A head stays in slots. Its plaintext has the unit 1 at level 7 and 256 times each weighted term at one slot, since $`X^0`$ of a slot row is the mean of its 256 slots. The term of mask bit $`i`$ is the product of its two signs times minus half the bit's weight. The weights sum over three kinds of row $`(0, m)`$: the rows of $`t(i)`$, the row of the mask bits, and the row of $`s(0)`$, where both squares stand at $`a = 0`$. Each row counts once, also for attempts 0 to 2, whose mask bits lie in a row of $`t(i)`$. They take the first coordinate, $`K = 1`$ and $`F = 1/q_6`$.

## Appendix B. The reference dealer's draws

A dealer's samplers must give each value a chance within a stated ratio of Table 4's distributions (over all values together, and jointly with all that the dealer shows and with any remainders), or of such a draw at a centre moved by a uniform remainder of at most 1/2, as those below do, since the bound pays for ratios and not for distances. Theorem 1 of the proof takes exact draws. [A further proof](../proofs/graupel-dealer.md#2-the-theorems) covers such samplers on uniform bytes of their own, under the correct-evaluation assumption for all tables with short errors and the rules on a deal that it names. For those below the ratio is under $`\exp(2^{-37})`$ outside a chance of $`2^{-160}`$, where the ideal errors and seed values take the widths of the chain. At a moved centre it assumes ring-LWE under $`\mathsf{ok}`$ at errors $`D_{3.2}`$ in place of $`D_{4.53}`$, and the dealer's widths stay those of Table 4. The vectors under core/vectors use the draws below. A fresh 64-byte seed, which serves one dealing only, gives the streams $`G(\texttt{dealer}; \mathit{seed}, \mathit{purpose}, n)`$, and a draw that fails its bound is followed by the next draw from the same stream. Each Gaussian value comes from the chain of section 10 and reads 320 bytes. The last weights give the deviations nearest to 4.53, 284.3 and 2. The tests of the bounds are in integers. Those of norms are exact, and those at embeddings pass no value outside Table 4's bounds and each value inside $`1 - 2^{-20}`$ times them. The count of refused draws may show in the dealer's time. It is independent of the draws that are kept, but for $`\Gamma`$, where the chance of a refusal depends on the centre and is under $`2^{-160}`$ for all 128 values.<sup>[proof](../proofs/graupel-dealer.md#4-the-reference-dealer-is-near)</sup> Errors and seed values keep their bounds on all bytes. A form with no key test does not run the test on its key, since the verdict would show.

| Value | Purpose; $`n`$ | One draw |
|-|-|-|
| seed of KeyGen_internal | signing key; 0 | 32 bytes |
| $`\mathsf{sk}`$ | main key; 0 | one byte $`x`$ per value: 1 if $`x \bmod 32 = 0`$, $`-1`$ if it is 1, else 0 |
| $`\mathsf{ok}`$; all five $`\mathbf{g}_j`$ in one draw | opening key; 0 and lock keys; 0 | one byte per value: bit 0 less bit 1 |
| $`\mathbf{e}_b`$; a row's error | seed row; $`b`$ and error, a space and the name of Table 3 (as in error lock); the row's number within its kind | $`\mathsf{Chain}(5982116710048146, 48, 0)`$; $`\mathsf{Chain}(6103532831424678, 54, 0)`$, by coefficient |
| $`\Gamma`$ | gamma; 0 | $`\mathsf{Round}`$, below |
| table's seed; coin key | table; 0 and coin key; $`i`$ | 32 bytes each |
| pair key of $`i \lt j`$ | pair key; $`256i + j`$ | 32 bytes |
| coefficient of degree $`d \ge 1`$ of the sharing | sharing; $`d`$ | the reads of $`\mathsf{Uniform}`$ with no cap on dropped reads, below each prime of $`Q`$ in turn, 15,360 values each, by coefficient |

```
Chain(w, k, f):   # last weight w, grid 2^-k, centre f / 2^64 with 0 <= f < 2^64
           noise = sum over i < 20 of w[i] * Gauss(stream), with w[19] = w
           return floor((floor((floor(f / 2^(63-k)) + 1) / 2) + noise + 2^(k-1)) / 2^k)
Round(k):  centre = 78047541269218047953 * (49 a_0 if k = 0 else 2 a_k)         # floor(2^64 gamma_0)
           repeat x = Chain(5369639298353418, 55, centre mod 2^64) until -26 <= x <= 27
           return floor(centre / 2^64) + x
```
