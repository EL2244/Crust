# Rime under two counts: specification

This file gives the integer definitions of [Rime under two counts](../ideas/test-split/rime-capped.md), in which all $`T`$ parties of a fixed set sign and their signatures pass an unmodified ML-DSA-65 verifier. Its scope is the parameter rows, the samplers, the admission test, key generation with its key check, the counts and the session steps. The theorem for this form is in [proofs/rime-capped.md](../proofs/rime-capped.md); [a Python reference](reference/rime-capped) runs this text as a test build, apart from storage, (S1), constant time and erasure. The specifications and proofs of Ogive ([specification](ogive.md), [proof](../proofs/ogive-integers.md)), Rime for any set ([specification](rime-capped-any.md), [proof](../proofs/rime-capped-any.md)), Rime with levers ([specification](rime-capped-levers.md), [proof](../proofs/rime-capped-levers.md)) and Rime with earned responses ([specification](rime-earned.md)) are built on these definitions.

## 1. Overview

Each party holds a short piece of the key and two counts, neither of which ever rolls back. A coordinator relays all messages. It is not trusted, and it holds no secret key material.

| Step | Coordinator to party | Party to coordinator |
|-|-|-|
| Key generation | Rime's four rounds and certification, with a sampled key check in round 3 | |
| 1, Commit | gid (73) | cm, cm', $`K`$ padded vectors (144 + $`K`$ lenA) |
| 2, Open | cm, all pairs (cm, cm'), $`K`$ sums (73 + 128 $`T`$ + $`K`$ lenA) | sd (64) |
| 3, Refine | cm, all sd, named bits, an offset for each named attempt (73 + 48 $`T`$ + $`\lceil K/8 \rceil`$ + 2 each) | keep bits, a padded vector for each kept attempt (16 + $`\lceil K/8 \rceil`$ + lenB each) |
| 4, Reveal | cm, live bits, a sum for each live attempt, length of ctx, ctx, msg (74 + $`\lceil K/8 \rceil`$ + lenB each, ctx, msg) | sd' (64) |
| 5, Sign | cm, all sd' (73 + 48 $`T`$) | flags (16 + $`\lceil K/8 \rceil`$) |
| 6, Respond | cm, a list of attempts (73 + 2 each) | a byte of fit bits, each response that fits (17 + 3,040 each) |

**Table 1.** Messages, with lengths in bytes. A request of a session begins with its step number, encoded as one byte, and a *cue* follows gid or cm: 8 public bytes that the coordinator draws. Replies of a session begin with an *echo* of 16 bytes (section 9). Steps 1 to 3 run before the message is known, and step 6 can run more than once.

Checks (V1) to (V11) are those of [Rime's specification](rime.md), checks (C1) to (C8) are those of the proof, and (C0) is new to this file. If (C4) fails, the party discards the one attempt under check. If any other check fails, the party *aborts*: it stops sending messages in that run or session, erases the state and closes its slots. Section 11 is a list of the main points where this file is narrower than the proof or more exact.

## 2. Conventions

Notation, le, pack, pack_q, party numbers, lists, framed, HK, F, pair, Sample and the standard functions are defined as in [Rime's section 2](rime.md#2-conventions) and [section 9](rime.md#9-the-accept-test-masks-and-the-sampler). The *host* is the machine or program, with its store and all processes on that store, that runs a party. A set of parties is encoded in $`\lceil T/8 \rceil`$ bytes. $`G = 2\gamma_2 = 523{,}776`$. A *place* is any of the 1,536 coefficients of $`\mathbf{w}`$; the places in *row* $`\rho \lt 6`$ are numbered $`256\rho + \iota`$. A condition in square brackets means 1 if it holds and 0 if not. Variables inside an algorithm are local to it. A string of $`K`$ bits travels as pack(bits, 1). quot(a, b) rounds toward zero, and ceil(a / b) rounds up.

```text
HR(tag, parts, size = 64) = framed("rime/capped-65/" || tag, parts, size)             Rime's H at this form; key generation and Load alone
H(tag, parts, size = 64)  = cSHAKE256(le(len(x), 8) || x for each part x, size bytes, empty name, "rime-capped/" || tag)
tags of H: token, seeds, low, high, view, order, draw, counts, matrices, echo, fresh
purposes of F, beside Rime's ID = 1 and PIECE = 7: TOKEN = 15, CHECK = 16
Bytes(tk, use, j, r, s, size) = H("draw", [tk, le(use, 1), le(j, 2), le(r, 2), le(s, 1)], size)
uses: FIRST = 1, COARSE = 2, FINE = 3, COIN = 4
```

**Digits.** Values modulo $`M \le 256`$ are read from a string by rejection, and travel in groups.

```text
most(M) = 256 // M * M;     room(M, n) = 256 n // most(M) + 8 isqrt(n) + 64
Digits(b, M, n) = x mod M for the first n bytes x of b with x < most(M);  fail if b, of room(M, n) bytes, holds fewer
bits(M, g) = the bit length of M^g - 1
group(M) = the least g with M^g <= 2^64 at which bits(M, g) / g is least
Enc(v, M): cut v into groups of group(M) entries, the last one shorter if need be; a group (v_0, ..., v_(g-1)) is the integer
           sum of v_i M^i in bits(M, g) bits; join the groups, first bit lowest, and fill the last byte with zeros
           the decoder refuses a group of M^g or more, and a set bit in the fill
EncA(v) = pack(v // L, 4) || Enc(v mod L, L), for 1,536 values below 16 L, in lenA bytes
EncB(v) = Enc(v, L''), for 6 m values below L'', in lenB bytes
```

## 3. Parameters

The suite byte is 20, and none of its option bits is set. Its form is capped-65. All values below are given by a row of Tables 2 to 4, and a party never reads them from a request.

| Integers of a row | Value in the proof |
|-|-|
| b1, bA, bB | $`V_1 = 2^{40}/\mathrm{b1}`$, $`V_A = 2^{40}/\mathrm{bA}`$, $`V_B = 2^{40}/\mathrm{bB}`$ |
| L, L', L'', m | the same; dA = G / L and dB = dA / L' |
| hA, hB; cA, cB | points on each side of a centre; $`1/N_A = \mathrm{cA}\sqrt{2\pi V_A}/2^{64}`$, and $`1/N_B = \mathrm{cB}\sqrt{2\pi V''}/2^{64}`$ at $`\eta' = 0`$ |
| X1, X2; nb1, nb2 | $`\sigma_b^2 = \mathrm{X}b/2^{20}`$; bounds on coefficients |
| f1, f2; lm | $`\upsilon_b = 1 - \mathrm{f}b/2^{10}`$; $`\ln M = \mathrm{lm}/2^{16}`$ |
| d0, cap, S0 | the score of $`b`$ is min(max($`\delta`$ − d0, 0)^3, cap) and its gain is $`\delta`$ = min($`b`$, L − $`b`$); the bound $`\mathsf{S}_0`$ |
| K, ns; Qa, Q | $`K`$, $`n_s`$; $`Q_a`$, $`Q`$ |
| B1, B2 | $`\Pi_1 = \upsilon_1^2\,\mathrm{b1}\,\mathrm{B1}/2^{48}`$, $`\Pi_2 = \upsilon_2^2\,\mathrm{B2}/2^{40}`$ |
| chi; a1, a2, nr; fm, fe | $`\chi`$; $`\vartheta_b\sigma_b^2 = \mathrm{a}b/2^{16}`$ and $`\sum\vartheta_b\mathsf{B}_b = \mathrm{nr}/2^{16}`$; $`\Omega_0 = \mathrm{nr}/2^{16} - \ln(\mathrm{fm}/2^{\mathrm{fe}})`$ |
| nc; lv, dl; counts | $`n_{\rm c}`$; levels $`\nu_z^2 = (\mathrm{lv} + z\,\mathrm{dl})/2^{24}`$; the bounds $`\mathsf{c}_z`$, of which the last is 0 |

All rows share $`J = 2^{16}`$, $`\mathsf{P} = 490`$ and $`\eta = 1/4`$. A slot reserves slot1 = 4 · 490 · 256 and slot2 = 4 · 490 · bB, and a response raises the bound of section 7 by rise = 490 · bB. The integer widths below rely on 50 Q < 2^31, 3 nc < 2^32, m ≤ 40, nb2 ≤ 15, dA² < 4 ln 2 · $`V_A`$ and hA L' + hB + 3 ≤ 2 L''. The program of section 12 tests the full list.

**Table 2.** Widths, grids and sessions. Rows 1, 3, 5 and 7 serve $`2^{20}`$ signatures, and rows 2, 4, 6 and 8 serve $`2^{24}`$.

```text
row  T   b1    bA    bB  L L' L''  m hA hB                   cA                  cB d0 cap     S0   K ns
1    7  553  5939 34207 24  4  56 34  7 11 11792798205797990400 7790598196101709824  6 139  31287   1  1
2    7  526  5939 30065 24  4  55 34  7 11 11792798205797990400 7411781251881762816  6 140  31336   3  2
3    9  644  8560 38655 31  4  66 28  8 13 10968064627597901824 6605600158443241472  9 152  30467   2  2
4    9  644  8560 34241 31  4  65 28  8 13 10968064627597901824 6334236216755945472  9 152  30467   6  4
5   13  930 11029 49459 33  4  74 34  7 12 11689014327728668672 7026056613090557952  8 394  91397   8  4
6   13  886  9899 44116 31  4  73 34  7 12 11787139460291362816 7070154564686970880  8 244  56316  36  4
7   17 1216 11682 64677 33  4  84 40  7 11 12024747997567057920 7824074831132295168  8 312  83235  52  4
8   17 1057 12944 51778 44  3  77 34  9 11  9504969658431832064 7317127842129379328 11 799 187235 337  4
```

**Table 3.** Pieces, the test and the counts.

```text
row         X1       X2 nb1 nb2  f1   f2    lm          Qa        Q           B1             B2
1   1613400000 10108000  18  15  10  290  6228     2412000  1185000  14944000000   573230000000
2     31681000  3343800  16  14 944  982 16041   133600000 19780000 248470000000  8899600000000
3    199950000  6345100  17  14 178  452  9389     5247000  1228000  15493000000   727150000000
4     31028000  3306500  16  14 962  992 18122   301500000 20280000 254760000000 11347000000000
5     89258000  4802900  16  14 316  658 14309    26980000  1269000  16025000000  1025400000000
6     30304000  3273900  16  14 985 1002 21359  2005000000 23190000 291290000000 16480000000000
7     55510000  4324800  16  14 526  752 18190   183500000  1321000  16679000000  1320600000000
8     30006000  3249700  16  14 995 1009 24235 18090000000 26060000 327320000000 23203000000000
```

**Table 4.** Admission and the key check.

```text
row    chi   a1   a2      nr    fm fe         nc    lv   dl counts
1   116000   27 2539 4173709 54736 28   10000000  8684  157 8670000 7790000 6670000 5380000 4070000 2860000 1870000 1120000 619000 321000 157000 71900 30600 11900 4530 1670 592 207 73 27 11 5 2 1 1 0
2    38400 1515 3007 6796434 50203 36   10000000 43720  564 8110000 6940000 5610000 4320000 3110000 2080000 1260000 706000 366000 177000 81400 37300 16300 6730 2720 1080 402 155 59 23 9 4 2 1 1 0
3    77100  836 3146 6207361 64436 34   10000000 19598  268 9030000 8250000 7070000 5710000 4330000 3060000 2060000 1250000 699000 362000 181000 85300 37900 16000 6400 2460 906 326 116 45 17 7 3 2 1 1 0
4    33800 1660 3321 7428182 61640 37   10000000 54734  650 7800000 6540000 5180000 3800000 2560000 1640000 965000 542000 283000 135000 62500 28600 12200 4620 1690 639 238 89 34 13 6 3 2 1 1 0
5    39800  876 3547 6912072 37887 41  100000000 42256  588 88200000 79900000 68800000 55600000 41700000 29000000 18600000 11600000 6430000 3280000 1550000 675000 274000 106000 39700 14300 5750 2270 845 279 93 32 12 5 2 1 1 0
6    25600 1771 3228 7485217 60188 39  100000000 72263  880 80200000 68500000 56000000 41500000 28300000 17500000 10300000 5710000 3020000 1530000 733000 306000 117000 45300 16700 5830 1950 627 201 65 22 8 4 2 1 1 0
7    22500 1116 2918 6081834 64523 34 1000000000 67250  940 741000000 616000000 473000000 343000000 230000000 145000000 82100000 44200000 22100000 10100000 4290000 1700000 626000 228000 78800 26000 8230 2520 751 223 68 22 8 3 2 1 1 0
8    20600 1718 3277 7574822 45246 38 1000000000 89884 1069 856000000 755000000 627000000 489000000 354000000 237000000 145000000 78600000 39700000 19400000 8940000 3860000 1570000 596000 221000 76700 25400 7500 2140 637 191 52 16 6 3 1 1 0
```

## 4. Samplers

**Fixed point.** A working value is an integer below $`2^{128}`$, and it stands for that integer over ONE = $`2^{127}`$. The tables of Rime's Sample, which First and a piece read, keep Rime's own mul and ONE. Exp(x, s, n) gives the pair $`e^{y}`$ and $`e^{-y}`$ for $`y = 2^s x`$. A caller must skip the half that it does not read, since that half can pass $`2^{128}`$.

```text
mul(a, b) = 2 a1 b1 + (a1 b0 >> 63) + (a0 b1 >> 63),   for a = 2^64 a1 + a0 and b = 2^64 b1 + b0
INV[k] = ONE // k!
Exp(x, s, n):
1  x2 = mul(x, x);   ev = INV[2n];   od = INV[2n + 1]
2  for k = n - 1 down to 0:  ev = INV[2k] + mul(ev, x2);   od = INV[2k + 1] + mul(od, x2)
3  od = mul(od, x);   p = ev + od;   m = ev - od
4  s times:  p = mul(p, p);   m = mul(m, m)
5  return (p, m)
```

**Rounding to a grid.** A grid has N points in each turn, a step D and a unit e. Its point $`k`$ lies at $`kD + e\lfloor k/N \rfloor`$, so one gap in each turn is longer than the others by e. A point at distance $`Y`$ from the centre has the weight $`c\,2^{-64}\exp(-\kappa Y^2)`$. Round picks one of the $`2h`$ points around a centre, each with the chance that its weight names, and it *fails* with the chance that is left. So one string of 12 bytes at each place serves both the draw and the chance to keep. The fine grid measures lengths in units of 1/bB, so that its centres are integers.

| | N | D | e | h, c | KAP, sh | $`\kappa`$ |
|-|-|-|-|-|-|-|
| coarse | 16 L | dA | 1 | hA, cA | bA · 2^113, 27 | bA / 2^41 |
| fine | 16 L L' | bB dB | bB | hB, cB | 2^141 // (bB − bA), 55 | 1 / (2^41 (bB − bA)) |

```text
scale(X) = X KAP >> sh                                    about kappa X ONE
gam = Exp(scale(D^2) >> 4, 5, 7)[1];   lam = Exp(scale(2 e D), 0, 7)[1];   c0 = mul(c 2^63, Exp(scale(D^2) >> 6, 4, 7)[1])
Signed(X, r, s, n) = Exp(scale(|X|) >> r, s, n), with the two values exchanged if X < 0

Round(grid, A, coin), for 0 <= A < N D + e and 12 bytes:
1  k0 = min(A // D, N - 1);   s = A - k0 D;   t = 2 s - D
2  (p, m) = Signed(D t, 5, 4, 5);   w = mul(c0, Exp(scale(t^2) >> 6, 4, 4)[1])
3  cu = min(N - 1 - k0, h);   cd = min(k0 + 1, h);   Y = D - s + cu D if cu < h, else s + cd D
4  (Tp, Tm) = Signed(e (2 Y + e), 0, 0, 3);   g1 = mul(gam, Tm);   g2 = mul(mul(gam, lam), Tp)
5  W = Side(mul(w, m), mul(mul(gam, m), m), cd) || Side(mul(w, p), mul(mul(gam, p), p), cu)
6  x = the number of i < 2 h with W[0] + ... + W[i] <= U, for the integer U of coin
7  fail if x = 2 h;   else return k0 - x if x < h, and k0 + 1 + x - h if not

Side(w, a, cx), the weights of h points in a row, of which point cx is the first beyond the long gap:
1  if cx = 0:  w = mul(w, Tm), a = mul(a, lam);    if cx = 1:  a = mul(a, Tm)
2  for i < h:  out[i] = w >> 31;   w = mul(w, a);   a = mul(a, g1 if cx = i + 2, g2 if cx = i + 1, else gam)
```

**The first part.** First(b) draws 1,280 values of variance $`2^{40}/\mathrm{b1}`$ on 20 lanes, with the ladder and the table of Rime's Sample. It reads b as 1,137 + 20 F1 words of 8 bytes, and bit $`i`$ of word $`x`$ is bit $`x`$ of string $`i`$. With string $`i`$ read as an integer X, lane $`p \lt 20`$ reads idx at bits $`p + 20r`$, the sign at bit $`160 + p`$, hi at bits $`180 + p + 20r`$, lo = ((X >> 900) xor (X >> 960 + p) xor (X >> 1039 + 2p)) mod $`2^{60}`$ and fair bit $`r`$ at bit $`1137 + p + 20r`$. It gives value $`64p + i`$, and four ties in a string fail the draw.

**Nonces.** On the integers, the points of the two grids are gA(k) = k dA + k // (16 L) and gB(k) = k dB + k // (16 L L').

```text
Nonce(tk, j):  for r = 0 to 1023:
1      y = First(Bytes(tk, FIRST, j, r, 0, its length));   take the next r if it fails;   u = A y mod q
2      for each row s:  b = Bytes(tk, COARSE, j, r, s, 3072);   k[p] = Round(coarse, u[p], b[12 i .. 12 i + 12]) at each place p = 256 s + i
                        take the next r if one fails
3      return y, k and n = gA(k) - u
   abort

Finer(tk, j, k, n, I):  b = Bytes(tk, FINE, j, 0, 0, 72 m);   for the places p of I in order, with number i:
1      u = gA(k[p]) - n[p];   A = bB u + bA n[p];   o = -1 if A < 0, 1 if A >= bB q, else 0
2      k' = Round(fine, A - o bB q, b[12 i .. 12 i + 12]) + 16 L L' o;   r[i] = k' - L' k[p];   n[p] = gB(k') - u
3  keep = no Round failed;   return keep, r and the new n
```

## 5. Challenges, admission and the test

**Filters.** auto(c) holds the coefficients 0 to 127 of $`c\,c^\ast`$. Spec and COS are those of [Whiteout's ledger](whiteout.md#4-the-ledger), so Spec(c)<sub><i>t</i></sub> bounds $`2^8\lvert c(\zeta^{2t+1})\rvert^2`$ from above. A challenge *passes* if the squares of auto(c)[1..127] sum to at most 2048 and Spec(c)<sub><i>t</i></sub> ≤ 2<sup>8</sup>·490 for each $`t \lt 128`$.

**A certified factor.** Factor takes a symmetric matrix with entries of size at most $`2^{60}`$, or $`2^{61}`$ where a diagonal entry is negative. If it returns, then $`A + n2^{30}\mathbf{I} \succeq LL^\top`$ for a triangular $`L`$ with the returned diagonal.

```text
Factor(A, n):  for i < n:
1      norm = 0;   for j < i:  L[i][j] = quot(A[i][j] - sum over l < j of L[i][l] L[j][l], L[j][j]);   norm = norm + L[i][j]^2
                               refuse if |L[i][j]| > 2^30 or norm > 2^60
2      refuse if A[i][i] - norm < 2^40;   L[i][i] = isqrt(A[i][i] - norm)
   return L[0][0], ..., L[n-1][n-1]
```

**Admission.** Admit tests $`\Omega(I, c) \le \Omega_0`$, and its roundings and its margin keep the product that it compares under the true value. A product is a pair (v, x) with $`2^{62} \le v \lt 2^{63}`$, standing for $`v\,2^x`$. It starts at (2^62, −62), and Times multiplies v by an integer, keeps the 63 leading bits and adds the shift to x.

```text
al_b = 2^48 + a_b 2^33;   be1 = ceil(chi f1^2 b1 X1 / 2^39);   beA = ceil(chi f2^2 bA X2 / 2^39);   beD = ceil(chi f2^2 (bB - bA) X2 / 2^39)
Admit(I, c), for c that passes and S = Spec(c):
1  for t < 128:  y1[t] = al_1 - be1 S[t];   y0[t] = al_2 - beA S[t];   refuse if one is not positive;   g[t] = ceil(2^24 beD S[t] / y0[t])
2  refuse if the g[t] sum to 2^31 or more;   kr[j] = 32 * sum over t of g[t] COS[j (2 t + 1) mod 512], for j < 256
3  for each row, with places i_0 < ... < i_(m-1):  dg = Factor(A, m) for A[a][b] = [a = b] (2^60 - m 2^36) - kr[|i_a - i_b|];   refuse if it refuses
4  P1, P0 = the products of y1[0..127] and of y0[0..127];   R = the product of v of P1 five times, v of P0 six times, and all dg, row by row
5  admit if v 2^(x + 5 x1 + 6 x0) >= fm 2^(48 * 1408 + 180 m - fe), for R = (v, x) and the exponents x1, x0 of P1, P0
```

**Shift and test.** A piece is kept as the integer vector $`\hat{\mathbf{x}} = 2^{10}\mathbf{x}`$. Let W = $`c\hat{\mathbf{x}}`$ over the integers, with parts W1 and W2, and let b[p] be bB on $`I`$ and bA at the other places. Then $`\nu(I, c)^2 = E/2^{80}`$ and $`\theta = -e/2^{81}`$ exactly.

```text
E = f1^2 b1 |W1|^2 + f2^2 * sum over p of b[p] W2[p]^2
e = 2^21 (f1 b1 <y, W1> + f2 * sum over p of b[p] n[p] W2[p]) + E + 2^65 lm
Accept(e, coin):  return true if e <= 0, and false if e >= 2^87;   else return U < max((Exp(2^35 e, 11, 7)[1] >> 31) - 2^24, 0), for the integer U of 12 bytes
```

## 6. Keys

**Description.** It is a version (1), the suite (20), $`T`$, $`N = T`$, the length of a name, the number of the row and the *way* of keeping counts (0 on disk, 1 by a clock), in one byte each. If the way is 1, a start date and an end date follow, in seconds since 1970 and 8 bytes each. Then come the name and the $`T`$ identity keys. Lengths alone separate the keys, so whoever forms a description refuses a key of another length or a [blank](definitions.md#blank-keys) key, under which no signature verifies, and a party's number is the place of its keys in the description and in no other list ([Rime](rime.md) gives the price).

**Key generation** is [Rime's](rime.md#5-key-generation) at $`N = T`$, with HR for H. Party $`i`$ deals and holds the one piece $`U_i`$, the set of all others, so each deal is empty. The list of images follows the sets, so it starts with party $`T`$. A run refuses fresh bytes that are zero or equal to its seed. These steps change.

```text
step 1    (V1) also: the suite is 20, N = T, the row is one of 1 to 8 and has this T, and the way is 0 or 1.
          If it is 1: start < end <= start + 2^32, and a clock that is never ahead has reached start and not passed end.
step 12   (V5) key = HR("piece/key", [seed_U, sid, U], 32).  For r = 0 to 63:
              x = Sample(key, PIECE, HR("piece", [sid, U, le(r, 1)]), X1, X2);   abort if it fails;   stop at the first r with KeyCheck(x, r)
          abort if there is none.  This x is the integer piece of section 5, which W reads as it is. The key part is s = x >> 10, and t_U is its image.
step 20   secret = root || kappa_il for all l other than i || seed_U || le(r, 1)
step 22   on disk: the counts at zero (section 7) are written before box and signature leave
Load      (V8) as in Rime, on the draw r < 64 that the secret names.  No key check runs, and (V9) is void.
Check     also tests the description as (V1) does, but for the own key and the clock
```

**Key check.** It counts the pairs whose challenge passes, admitted or not, and a sample whose bytes run out counts at each level.

```text
KeyCheck(x, r):
1  return false unless -2^nb_b <= each coefficient of part b < 2^nb_b, and a1 X2 |x_1|^2 + a2 X1 |x_2|^2 <= nr X1 X2
2  label = HR("check", [sid, U, le(r, 1)]);   hits[z] = 0 for each level z
3  for s < nc:  b = F(key, CHECK, 3 s, label) || F(key, CHECK, 3 s + 1, label) || F(key, CHECK, 3 s + 2, label)
4      c = lines 5 to 13 of SampleInBall on the signs b[0..8] and the bytes that follow
5      I = {};   for each row rho, from the next byte on:  D = {};  for i = 256 - m to 255:  read bytes until one, v, is at most i;   add i to D if v is in D, else add v;   at the end of the row add 256 rho + d to I for each d in D
6      if b runs out:  raise each hits[z];    else if c passes:  raise hits[z] wherever E > 2^56 (lv + z dl)
7  return hits[z] <= counts[z] for each z
```

The samples may be split among processor cores. The party then aborts unless all parts bear the label of this draw and, in rising order, cover each sample once. The strings b are independent of the piece, and steps may branch on them. The piece, E and the hits are secret, and only the results of lines 1 and 7 may show.

## 7. Counts

A party keeps att, res, 128 sums U, a bound top, a mark, *matrices* and a list of at most 64 *pending* pairs. The matrices are 128 integers Gs and, for each row $`\rho`$, a symmetric matrix Hs<sub>ρ</sub> of size 256. The open slots of each session are kept in memory alone, under cm, and open is their number. Id is the identity matrix, $`\mathbf{C}`$ is the matrix of the product by $`c`$, with rows C[i], and N(Gs) is the symmetric matrix with Gs[j] at distance $`j \lt 128`$ from the diagonal, 0 at distance 128 and −Gs[256 − j] beyond.

```text
Holds(x)     = U[t] + (open + x) slot1 <= B1 for each t, and top + (open + x) slot2 <= B2
Charge(I, c):  if 64 pairs are pending: Fold;   U[t] = U[t] + Spec(c)[t];   top = top + rise;   append (ctilde, I)
Fold:          for each pending pair:  Gs = Gs + auto(c);   Hs_rho = Hs_rho + sum over the places i of I in row rho of C[i]^T C[i];   empty the list
Under(mu):     for each row:  D = mu Id - bA N(Gs) - (bB - bA) Hs_rho;   let d be its largest entry in size;   false if d = 0
                              Factor(2^x D - 2^39 Id, 256) returns, for the largest x with 2^x d <= 2^60
Reset:         Fold;   lo = the largest diagonal entry of bA N(Gs) + (bB - bA) Hs_rho over all rows;   hi = top
               12 times, while hi > lo + 1:  mu = (lo + hi) // 2;   hi = mu if Under(mu), else lo = mu
               top = hi;   mark = res
```

**On disk.** The counts are kept in two strings, a head and the matrices. A write first stores the new matrices beside the old ones, and only after they have reached the disk under their name does it replace, atomically, the head of the same gid and party. The head names the matrices by a digest that reads gid and party beside them, so that no two parties or keys share a name. Since that name does not show gid and party, a host also files matrices under them. Among the matrices filed under its gid and party, a host removes only those that the head on disk does not name, addressing them by the names under which they are filed, since most writes bring no new matrices. It removes nothing unless that head has the bytes of its newest write or, if it has written nothing since its load, the bytes that passed the load, because a damaged or misread head can cost the true matrices and with them the key. The two tests and the removal form one act, which does not run while a write is under way or before the write of this head has landed; a read does not show whether it has. A host never opens for writing a string that already stands under its name. It writes to a new name and renames only once the string has reached the disk, since a second write of the same strings falls on the name that the head on disk may hold. The counts at zero take their name by one step that fails if the name already stands (S1). The step that gives a name is part of its write, so a write has reached the disk, or landed, only once that step has. A load takes the matrices that the head names.

```text
matrices = empty while no pair was folded, else Gs and the entries Hs_rho[a][b] with b <= a, by rho, a and b, in 4 bytes each (two's complement)
body = gid || le(i, 2) || att, res, mark, top, U[0..127] in 8 bytes each || H("matrices", [gid, i, matrices]) || le(number pending, 1) || the pairs
a pair = ctilde (48) || for each row pack(bits, 1), with bit i set for its place i;      head = body || H("counts", [body])
```

- (S1) Only the run that certifies gid makes counts at zero, and it writes them only if no earlier run of this party with the same entry of round 1 has written any. The test and the write are one act, and the record of entries of round 1 is kept permanently, also after head and matrices are erased. A run repeated on the same fresh bytes can reach the same sid, and hence the same piece, under the same gid or under another, since a corrupt party can change a value that enters gid but not sid. Without the record, counts at zero would give that piece a second life: a party would give its full count of responses under each of two runs on one key part, under one name or two.<sup>sketch</sup> Both strings are named by gid and the party, which are the first 66 bytes of a head, and counts at zero replace nothing, since otherwise a second run on the same description would write over the head of the key in use and end that key for all parties. A process that finds no head for gid and its party refuses steps 2 and 6 permanently.
- (S2) One process holds the counts and loads them once. It holds them under an exclusive lock on an object that no write replaces, taken before it reads the head and held until each of its writes and removals has landed or can no longer land. A lock that ends with its process does not serve on a store where a write can land after a crash. The counts in memory are never copied, including into a fork or a snapshot, since a copy can share the lock, loads nothing and writes its older counts over the newest head. A load tests lengths, gid, party, both digests, att ≤ Qa, res ≤ Q, mark ≤ res, Holds(0) and each pair (m places in each row, and a challenge that passes). With n = res less the number pending, it tests n ≥ 0, that the matrices are empty exactly when n = 0, that Gs[0] = 49 n and that no entry is larger in size. It leaves no slot open. The digests detect damage only, so whoever can write the two strings can set the counts. Nobody else therefore writes or removes them or the record of entries of (S1), and anyone who can counts as corrupting the party ([definitions](definitions.md)).
- (S3) Steps 2 and 6 change the counts and take the strings to write in one act. The reply leaves, and enters a store of replies, only after the write has reached the disk, and no further step 2 or 6 runs before that. The state returns under cm in one act with the stored reply, and a request for cm waits until then and looks for a stored reply again, in the act that takes the state. If the write fails or its outcome is not known, the process writes the same strings again or ends. No further step 2 or 6 runs until each earlier write and removal, too, has landed or can no longer land, since a head that lands after a newer one sets the counts back, and a late removal can take matrices that a newer write has put under the same name. After a second write with the same bytes, a read of the head does not show whether this holds, and a store that can neither show nor force it does not serve. An older head is never loaded. A Reset that ends in a refusal stays in memory, and the next write carries its matrices.

**By a clock.** Nothing is written. A process makes the counts of gid only after its Recover of gid has returned. They start at zero, with four amounts at zero standing for Qa, Q, B1 and B2, and keep *made*, the date *late* at that moment. The making is refused unless start ≤ made ≤ end. At steps 2 and 6 the process first reads *elapsed*, the seconds since it made these counts, on a monotone clock that does not run fast, and then *late*, a date that is never behind.

- (S4) If start ≤ late ≤ end, each amount rises to bound · min(elapsed, late − start, late − made) // (end − start), where bound is the row's value and a negative difference counts as zero. No amount is ever lowered. True readings have elapsed ≤ late − start. No step tests the origin or the unit of elapsed, and the last term bounds a false reading by the time that *late* shows since *made*, which is the time waited if both dates are true. If the date at the making is older, the bound is left to elapsed alone, and a clock that counts from the start of the machine or of the process, or in milliseconds, then gives new counts a share for time that they have not waited, up to all that has accrued since that date, and so can give the key further lives. The host therefore subtracts its own reading at the making of these counts, one for each key.
- (S5) A process makes its counts once, and only after each earlier process of this party has ended permanently; the test and the making are one act. The counts stay in that one process and are never copied, including into a fork or a snapshot of it. This excludes processes that take steps in turn under a lock for each step, since each would accrue over the whole time. The network sets no clock.

**In both ways,** a step 2 or 6 tests and changes the counts in one act, and no other step on these counts comes between its parts (S6).

## 8. Public values of a session

Each party and the coordinator compute these from public inputs. A0 and A1 are columns 0 and 1 of $`\mathbf{A}`$ in coefficient form, and rot is Rime's.

```text
Low(l, sd):    b = H("low", [gid, l, sd], 64 + room(L, 1536 K));   cm = b[0..64];   p = Digits(the rest, L, 1536 K)
High(l, sd'):  b = H("high", [gid, l, sd'], 64 + 768 K + room(L'', 6 m K));   cm' = b[0..64]
               p' = the next 768 K bytes as values of 4 bits, the low half of a byte first;   p'' = Digits(the rest, L'', 6 m K)
               p_j, p'_j and p''_j are the parts of attempt j
Offset(e):     u = (X^(e mod 512), X^(e // 512), 0, 0, 0);   o = (rot(A0, e mod 512) + rot(A1, e // 512)) mod q, in 0 to q - 1
Places(j, e):  b = (S_j - sum of p_(l,j) + (o + dA / 2) // dA) mod L;   (C4) none if the scores of b sum to more than S0
               key[p] = the integer at bytes 4 p to 4 p + 3 of H("order", [vw, sd_1 || ... || sd_T, le(j, 2)], 6144)
               in each row, rank the places by 2^32 gain(b[p]) - key[p], largest first;   none if ranks m and m + 1 tie
               I_j = the first m of each row, listed by increasing place; r, p''_j and S'_j follow this order
Challenge(j):  k = (S_j - sum of (p_(l,j) + L p'_(l,j))) mod (16 L);   r = (S'_j - sum of p''_(l,j) + L'' // 2) mod L'' - L'' // 2 on I_j, 0 elsewhere
               a = (dA k + dB r + o) mod (q - 1);   w1 = (a + G / 2 - 1) // G mod 16
               ctilde = SHAKE256(mu || w1Encode(w1)), 48 bytes;   c = SampleInBall(ctilde) on at most 256 bytes, and c does not pass if they run out
```

## 9. A session

A state lies in memory under cm, and names gid and its party. Each step after Commit takes the state that the step before it left, in one atomic act, and so uses it up whether or not a later check fails (V11). (C0) Each step tests that its request starts with the number of this step and names cm, all lengths, ranges and unused bits, and that the key and the counts in hand are those of the state's gid and party. Step 2 also tests that the counts list no slot under cm, which only a repeated cm can fail, and a refusal at step 2 closes no slot. From step 3 on each step tests that they list slots under cm. A failed Digits aborts the step. The arguments below leave out the number of the step and the cue.

```text
Commit:   0  refuse unless the request has 73 bytes and starts with le(1, 1) || gid
          1  tk = F(kappa_i, TOKEN, 0, H("token", [gid, i, 48 fresh bytes]))[0..64];   (y_j, k_j, n_j) = Nonce(tk, j) for j < K
          2  sd || sd' = H("seeds", [tk], 96);   run Low(i, sd) and High(i, sd') whole;   send cm, cm' and EncA((k_j + p_j + L p'_j) mod (16 L)) for each j

Open(cm, list, S):
          3  (C1) The list has (cm, cm') at place i.
          4  (C2) att + K <= Qa and Holds(ns). If att and U pass, the test on top fails and mark < res, run Reset and test again.
          5  att = att + K;   open the slots 0 to ns - 1 under cm;   vw = H("view", [gid, list, S as sent]);   send sd

Refine(cm, sd_l for all l, named, e_j for named j):
          6  (C3) Low(l, sd_l) gives cm_l, for each l.
          7  for each named j with I_j = Places(j, e_j):  (keep_j, r_j, n_j) = Finer(tk, j, k_j, n_j, I_j);   other attempts have keep_j = 0
          8  send the keep bits, and EncB((r_j + p''_j) mod L'') for each kept j

Reveal(cm, live, S'_j for live j, ctx, msg):
          9  (C5) Each live attempt was kept.   (C6) The application approves (gid, ctx, msg).
         10  mu as in Rime's step 9;   send sd'

Sign(cm, sd'_l for all l):
         11  (C7) High(l, sd'_l) gives cm'_l, for each l.
         12  flag_j = j is live, c of Challenge(j) passes, Admit(I_j, c) and Accept(e, Bytes(tk, COIN, j, 0, 0, 12));   send the flags

Respond(cm, j_1 < j_2 < ...):
         13  (C8) The list is not empty, each flag is set, the slots j mod ns differ and are open, and res plus the length is at most Q.
         14  in one act: raise res, Charge each (I_j, c_j), close these slots, take the responses and erase all attempts of these slots
         15  z_j = y_j + c_j s_1;   send le(fit bits, 1), with bit a for entry a of the list, then pack(z_j + 2^18, 19) wherever all entries lie in -2^18 to 2^18 - 1

Expire:   erase the state, and close its open slots

each reply starts with Echo(request) = H("echo", [request], 16)
```

No row has more than four slots, so a state gives at most four responses.

**The coordinator** sums the unpacked vectors modulo 16 L, and tests the openings as (C3) and (C7) do. For each attempt it names an offset that passes Places, best the one of least score. It calls live the attempts that all kept, and sums their vectors modulo L''. It asks for one attempt that all flagged, runs Rime's Combine on $`\mathbf{u} + \sum_l \mathbf{z}_l`$, and asks on another slot if that fails. It gives out a signature only after ML-DSA.Verify accepts it. Once both pads are open it knows the coarse point g of each party. An honest response has $`\mathbf{A}\mathbf{z}_l - c\mathbf{t}_l`$ within hA dA + 1 + 49 · 2^(nb2 − 10) of g at each place, with the difference centred modulo $`q`$. The coordinator draws the cue of a request after it has the replies that the request reads, apart for each party. Ours is H("fresh", [seed, le(n, 2), le(a, 2)], 8), where n counts the rounds of requests that the session has sent and a is the place of the party, both from 0. The seed has 32 fresh bytes, which may not all be zero. It stays secret and serves one session.

A reply that is empty, or whose echo is not the one of the last request to this party, names nobody. It may be late, repeated or meant for another party, and a lying party can send one as it can stay silent. Anyone can compute an echo, so the place of a reply comes from its authenticated link. This link carries the replies of a signer alone, since a party that relays bytes of others, as in key generation, could otherwise be convicted on them. Take a reply with a true echo that fails a length, an encoding, (C3) or (C7), sets a keep bit on an attempt with no offset or a flag on an attempt that is not live, or holds a response outside the bound above. It comes from a party that left this file, unless two different requests to it share an echo. Among $`n`$ requests this has a chance near $`n^2 2^{-129}`$, and a search takes about $`2^{128}/n`$ hashes, or $`2^{64}`$ if the seed is known.<sup>sketch</sup> The name is no proof for others. Key generation has no echo, so there a name follows only (V4), on a signed entry, and each other refusal names nobody. A party in a session names no other party, and a seed that fails (C3) or (C7) names the coordinator, which runs these tests before it relays.

## 10. What the caller must ensure

- The duties of [Rime's section 10](rime.md#10-what-the-caller-must-ensure) on seeds, fresh bytes, single use of states, stored replies and errors in a build hold here. Rime's rules on equal handles and hedged salts have no form here. A repeated string of fresh bytes repeats all nonces of a session, and two responses on one nonce give the key part away.
- Rime's test against passing faults is not defined for this suite, and responses go in the clear. One fault that skips a nonce therefore reveals the key part to the coordinator with no party corrupt,<sup>[measured](../code/calc/variants/capped_variants_inputs.py)</sup> and, since the key is the sum of the parts, one such fault at each party gives a forgery.<sup>sketch</sup> A run of key generation keeps no guard either. A fault in a value of the row that the key check reads, such as lv, nc or nr, can loosen or skip it. In a build that forms each value of Deal again at each use, a fault that sets role to zero while a run waits for the reply to round 2 passes all rounds and Recover and reveals the key part. During the wait for the reply to round 1 it gets the honest party named, and during that for round 3 it ends the run and names nobody. In a build that keeps coin and seed_U from round 1, such a fault before round 3 also passes and reveals root and op, by steps 2, 11 and 13 of [Rime's key generation](rime.md#5-key-generation).<sup>sketch</sup>
- A stored reply answers only a request with the same bytes, and the cue serves as the requester's name of a Commit. The host reads the step and gid or cm from a request, looks for a stored reply first, and otherwise runs Commit or hands the request only to a state that waits for this step, since a state that takes a request of another step is used up.
- A coordinator's host drops each reply that lacks the echo of its last request to this party and keeps waiting. It ends the session after a set time, since an empty reply has no echo either.

- One run of key generation that repeats its bytes, or is copied before it takes the reply to round 3, lets one corrupt party and a lying coordinator cut the party of that run out of the key. The twin opens its image on a side branch and is dropped before it writes, so (S1) does not see it. The corrupt party hides its own image less this one, all parties certify, and the honest parties recover, although the image listed for the corrupt party fits no piece. Sessions have no masks and no tags, so the coordinator plays the cut party with the key part zero, and the others sign without it. Each such run lowers the threshold by one, and if this befalls all honest runs, the corrupt parties hold the key alone ([measured](../security/randomness-local.md#rime)). A host that marks each round on disk, as in [(S8) of the form for any set](rime-capped-any.md#7-counts), stops a twin on the same disk while the marks are kept, since it drops the twin's or the original's message, but not one on a second or restored disk, where the cut passes.<sup>sketch</sup> By a clock, a repeated string can also give one piece the counts of two keys, and so twice its responses on one key part.<sup>sketch</sup>

- Counts never roll back: (S1) to (S6). No step tests the counts in memory, so a flipped bit there is written under a fresh digest. On disk, a seed and the recovery data restore a key part, but not the right to sign. By a clock, each process that recovers accrues, so a replacement must wait until the old process has ended. A date that has fallen back into the term of the key lets each new process accrue after the end date, while on true clocks nothing accrues after it. (V1) tests the end date only at the start of a run, on a clock that may be behind. So a key that is completed after the end date, or too near it, never signs, and a restart of one party after it, or too near it for the slots of a session, ends the key.

- Several runs on one description can give several keys, and Recover loads any of them. The group publishes the gid that it uses, and only after all $`T`$ parties have reported under this gid that Recover passed and, on disk, that their counts loaded, since one party that cannot sign ends the key. Each report comes from its party on the channel that the group trusts, never through the coordinator, and only after the party has stored the recovery data. No code sends or tests these reports. Each party notes the published gid for a description only if it equals the gid that Recover gave under this description. The host keeps the recovery data, drops runs that stall, and counts and bounds the runs on a description and their starts by the rules of [Rime's section 10](rime.md#10-what-the-caller-must-ensure), since the proof's $`Q_g`$ and $`Q_{\rm run}`$ count them.
- An approval is given for one description and takes gid from what the party noted for this description, never from the group ([section 7 of the proof for second committees](../proofs/second-committees-rime-nunatak.md#7-where-the-name-in-an-approval-comes-from)). It names gid, context and message, since steps 1 to 3 need none and a message approved for one key could otherwise be signed under another. A host that fills in gid from the signer or the request voids this part of (C6). Without an approval the host does not run step 4 and expires the state, since empty strings are a context and a message like any other. Each step and Expire take the counts of the state's gid, or its slots stay open in the true counts.

- Steps 1 to 3 need no approval, and step 2 spends a count and holds slots. The transport authenticates coordinators, each for the keys that it may name, and rations Commit and Open, and the host bounds the number of states and expires sessions that stand still. Anyone who knows cm can use a state up, so silence names nobody.
- A corrupt party or coordinator can spend both counts of the others, and so end the key. A party may set its flags and then reply that its response does not fit. This names nobody, since an honest party does so about once in $`10^5`$ responses at $`T = 7`$, where $`2^{18}`$ is 5.7 to 5.9 deviations of a nonce (by b1 of Table 2) in each of the 1,280 coefficients of a response, and less often above. The host may count such replies.

- These run in constant time: Sample, First, Round, Finer, the images, Digits on the values that it keeps, the sums with pads, E, e, Accept, the response, and line 1 and the hits of the key check. A failed draw of Commit may show, row by row, since its strings serve no other draw, and so may the bytes that Digits refuses. At Refine only the keep bit shows, and not the place that failed.
- sd, p and k mod L are secret until Open, sd', p', p'', the top bits and r until Reveal, and keep bits, flags and z until they are sent. tk, each string of a kept draw, y, n, the image, the coin of Accept, W, c s_1, E and e stay secret for ever, and are erased with their state at the latest. The coins of flagged attempts give the key part away.

- No step uses an approval up. One that the host keeps can serve several sessions, and each can give as many signatures as it has slots.

## 11. Beside the proof

Table 7 lists the main points at which this file is narrower or more exact than the proof, and why the theorem still holds at each.

| The proof | This file | Why the theorem holds |
|-|-|-|
| a chance to keep, then a draw at each place | one draw at each place, which may fail | the joint distribution of keep and values is the same, and section 12 bounds the divergence of a whole attempt by the $`2^{21} \cdot 2^{-80}`$ that $`\Lambda_{\rm s}`$ counts |
| the check counts admitted pairs | it counts all pairs that pass, and samples that run out | a larger count passes less often, so Lemma 3 holds; $`p_{\rm pass}`$ is that of this check |
| only the result of the check shows | the pairs may show in time too, and for a fixed set alone so may the result of line 1 | the pairs are independent of the draw, and the factor $`1/p_{\rm pass}`$ covers piece and pairs together; the draw that is kept passes line 1, and each other draw is dropped and has a label of its own |
| 30 levels | the levels that a row lists (26 to 28 in Table 4), up to and with the first count of 0 | that level bounds the hits at all higher ones by 0, so the bound reads 40 levels, and $`\varepsilon_{\rm key}`$ stays under $`2^{-124}`$ |
| keys of 16 bytes; equal keys drop | keys of 4 bytes; a tie at the edge of the set drops | the keys stay exchangeable |
| no names of stored strings | the name of the matrices reads gid and $`i`$ | no game of the proof reads it, and a load takes other matrices under it only at a collision of 64-byte digests, inside the $`Q_h^2 2^{-513}`$ of Game 1 |
| four rates in the description | the rates are bound / (end − start) | (V1)'s test on rates holds by construction, and amounts round down |
| (V1) tests that the start date has passed | also that the end date has not, and that it lies at most $`2^{32}`$ seconds after the start date; counts by a clock are made within the dates, and accrue no further than late − made | further refusals, on public values, and lower amounts |
| fresh bytes of a run are uniform | a run refuses zeros and its seed | an honest run meets this with a chance of $`2^{-255}`$ |
| requests and replies hold the values of a step | also a step byte, gid at Commit, a cue and an echo | only Echo and the search for a stored reply read the cue; Echo is a public function of values that the adversary holds, under a label of its own; the refusals read such values |
| the coordinator tests against the refined point | against the coarse point | the theorem does not read the coordinator |
| a response in 19 bits, or an empty string | a byte of fit bits, then the responses that fit | each form of the reply fixes the other |
| SampleInBall ends | it reads 256 bytes at most, and $`c`$ does not pass if they run out | passing still reads the value alone, and [the table stays balanced](../proofs/rime-earned-premises.md#departures-of-the-specifications) on streams that end |
| counts at zero replace nothing | also (S1), on a record of the entries of round 1 | a further refusal, which needs repeated fresh bytes or a cloned run |
| pairs are kept until a reset | a fold adds them to the matrices at 64 pairs | Reset folds first, so it tests the same sums |
| rows with $`\upsilon = 0`$ or stock pieces | not defined here | |

**Table 7.** Departures from the proof.

## 12. Errors, sizes and vectors

The program [rime_capped_integers.py](../code/calc/variants/rime_capped_integers.py) tests each row against the conditions of the theorem and of this section.

**Exp.** A product is low by less than four units of $`2^{-127}`$. The series therefore errs by its remainder and at most $`12n + 24`$ units, and each squaring doubles a relative error and adds four units. At each use in Round the relative error is below $`2^{-73}`$.

**Round.** Fix a centre. Let $`r_i`$ be the exact chance of point $`i`$ and $`p_i`$ that of Round, and put $`a = 2^{14}`$. A weight is a product of values of Exp: c0, the factor $`e^{-\kappa t^2/4}`$ of line 2, at most $`2h + 1`$ factors $`e^{\pm y}`$, $`h^2`$ factors gam, $`h`$ factors lam and $`2h + 1`$ factors of the gap. All further roundings are downward. Hence $`r_i(1 - \delta) - \alpha \le p_i \le r_i(1 + \delta)`$, where $`\delta`$ is the sum of these errors and $`\alpha = 2^{-96} + 16(h + 2)^2 2^{-127}`$. Points outside the window lie at least $`hD`$ away and have mass at most $`\mu`$. The exact chance to fail is at least $`\phi`$, which is one less the bound on the normaliser over $`N_A`$ or $`N_B`$, and Round moves it by at most $`\beta = \delta + 2h\alpha + \mu`$. The function $`g(\epsilon) = (1 + \epsilon)^a - 1 - a\epsilon`$ is at most $`a^2\epsilon^2e^{a\lvert\epsilon\rvert}/2`$, and its slope on $`[-1, 0]`$ is at most $`a`$ in absolute value. Summing $`r_i\,g(p_i/r_i - 1)`$ over all outcomes bounds the logarithm of the divergence of order $`a`$ by

```math
\frac{a}{a - 1}\Big(\tfrac{1}{2}a\delta^2e^{a\delta} + 2h\alpha + \mu + \frac{a\beta^2}{2\phi}e^{a\beta/\phi}\Big) .
```

This is below $`2^{-88.7}`$ on the coarse grids and $`2^{-86}`$ on the fine ones.<sup>proof; [computed](../code/calc/variants/rime_capped_integers.py)</sup>

**An attempt.** One value of First or of a piece contributes at most $`2^{-92.6}`$, by the count of [Rime's Appendix C](../proofs/rime.md#appendix-c-tests-samplers-and-tables) at these variances. A draw with four ties has chance [below](../code/calc/variants/earned_draws_bounds.py) $`2^{-125}`$ and only adds to the chance of a discarded draw, which is above $`2^{-21}`$, as each of 1,536 places fails with chance $`2^{-30.1}`$ or more. Hence 1,024 draws and one refinement sum to less than $`2^{-68}`$. The proof allows $`2^{-59}`$, of which the condition of no failure takes $`2^{-75}`$.<sup>[computed](../code/calc/variants/rime_capped_integers.py)</sup>

**Accept.** The argument is exact, the series errs by less than $`2^{-118}`$, and eleven squarings leave an error below $`2^{-107}`$. After $`2^{-72}`$ is subtracted, the chance lies below $`e^\theta`$ by at most $`2^{-71}`$. For $`e \ge 2^{87}`$ the exact chance is below $`2^{-92}`$. So $`d_0 = 2^{-57}`$ holds with room.

**Factor and Admit.** Each quotient leaves a remainder below $`L_{jj} \le 2^{30}`$, and each root rounds down. So $`LL^\top - A`$ has no positive diagonal entry and its other entries are below $`2^{30}`$ in absolute value, which gives the claim of section 5. In Admit, S bounds the spectrum from above and each slope is rounded up, so y1 and y0 are lower bounds, and the exact transform of g lies above the true kernel as a matrix. An entry of kr errs by less than $`2^{35}`$, since the g sum to less than $`2^{31}`$. The margin $`m2^{36}`$ covers $`m(2^{35} + 2^{30})`$, and Times rounds down. So the product never exceeds $`e^{\mathrm{nr}/2^{16} - \Omega}`$, and on 40 sampled pairs it lies 0.003 to 0.005 below it in the logarithm.<sup>[computed](../code/calc/variants/rime_capped_integers.py)</sup> In Under the matrix is exact and the margin $`2^{39}`$ covers $`256 \cdot 2^{30}`$, so top remains an upper bound.

**Short strings.** Digits runs out with chance below $`2^{-120}`$, and some sample of a key check with chance below $`2^{-60}`$.

| Row | $`T`$, cap | $`\sigma`$ | $`\upsilon`$ | $`\hat\sigma`$ | $`M`$ | $`\log_2 Q`$, $`Q_a`$ | $`p_{\rm pass}`$ | bits lost; flip | lenA, lenB |
|-|-|-|-|-|-|-|-|-|-|
| 1 | 7, $`2^{20}`$ | 39.23, 3.105 | 0.990, 0.717 | 5.83, 1.640 | 1.100 | 20.18, 21.20 | 0.93 | 1.0; 3.5 | 1,652; 149 |
| 2 | 7, $`2^{24}`$ | 5.50, 1.786 | 0.078, 0.041 | 5.28, 1.748 | 1.277 | 24.24, 26.99 | 0.84 | 1.5; 2.2 | 1,652; 148 |
| 3 | 9, $`2^{20}`$ | 13.81, 2.460 | 0.826, 0.559 | 5.83, 1.640 | 1.154 | 20.23, 22.32 | 0.92 | 1.0; 2.9 | 1,728; 129 |
| 4 | 9, $`2^{24}`$ | 5.44, 1.776 | 0.061, 0.031 | 5.28, 1.748 | 1.319 | 24.27, 28.17 | 0.80 | 1.5; 2.0 | 1,728; 129 |
| 5 | 13, $`2^{20}`$ | 9.23, 2.140 | 0.691, 0.357 | 5.19, 1.721 | 1.244 | 20.28, 24.69 | 0.90 | 1.0; 2.3 | 1,744; 159 |
| 6 | 13, $`2^{24}`$ | 5.38, 1.767 | 0.038, 0.021 | 5.28, 1.748 | 1.385 | 24.47, 30.90 | 0.80 | 1.5; 1.8 | 1,728; 159 |
| 7 | 17, $`2^{20}`$ | 7.28, 2.031 | 0.486, 0.266 | 5.28, 1.748 | 1.320 | 20.33, 27.45 | 0.77 | 1.5; 2.0 | 1,744; 192 |
| 8 | 17, $`2^{24}`$ | 5.35, 1.760 | 0.028, 0.015 | 5.28, 1.748 | 1.447 | 24.64, 34.07 | 0.88 | 1.5; 1.7 | 1,824; 161 |

**Table 5.** The rows in the terms of the proof.<sup>[computed](../code/calc/variants/rime_capped_integers.py)</sup> Each row has $`Jp_{\rm ok} \le 4`$, $`\epsilon_1 \lt 2^{-1700}`$, $`\epsilon_{\rm n} \lt 2^{-40}`$, $`\varepsilon_{\rm key} \lt 2^{-124}`$ and $`\Lambda_{\rm s} \lt 2^{-24}`$, and $`\hat\sigma`$ lies on the line of the proof's section 5. The bits lost are read at the listed value of $`p_{\rm pass}`$. Splitting on 300 vectors per row from fixed seeds, each read at all lengths, estimates it at 0.93, 0.86, 0.93, 0.81, 0.91, 0.83, 0.79 and 0.86 for rows 1 to 8, less one error and rounded down.<sup>[estimated](../code/calc/variants/rime_capped_pass.py)</sup> At the 0.86 of row 8 (0.865 with an error of 0.003) the row loses 1.53 bits, 0.03 over its target of 1.5, so there the widths lie on the line of section 5 only at the printed value. Plain sampling tests the curves down to $`10^{-5}`$ only, and the error covers the draw of vectors. An error in $`p_{\rm pass}`$ or in the simulated rates of hints changes the bits lost, not the theorem.

| Row | $`Jp_{\rm ok}`$ | $`\Omega_0`$ | mean $`\nu`$; $`\nu_Z`$ | $`a`$, $`R`$, $`\log_2(\Gamma_0/a)`$ | clipped mass at $`\nu_Z`$ | $`\log_2\Lambda_{\rm s}`$ |
|-|-|-|-|-|-|-|
| 1 | 3.993 | 72.2 | 0.0228; 0.0480 | 512; 8; −22.3 | 0.0005 | −37.8 |
| 2 | 3.999 | 117.8 | 0.0510; 0.0908 | 4,096; 8; −24.9 | 0.0001 | −32.0 |
| 3 | 3.994 | 107.2 | 0.0342; 0.0627 | 1,024; 16; −21.7 | 0.0003 | −36.7 |
| 4 | 3.994 | 128.0 | 0.0571; 0.0985 | 4,096; 8; −25.0 | 0.00009 | −30.8 |
| 5 | 3.997 | 123.3 | 0.0502; 0.0898 | 2,048; 8; −21.5 | 0.0003 | −34.3 |
| 6 | 3.995 | 130.2 | 0.0656; 0.1139 | 4,096; 8; −25.2 | 0.00009 | −28.1 |
| 7 | 3.997 | 105.3 | 0.0633; 0.1163 | 1,024; 32; −21.3 | 0.0004 | −31.5 |
| 8 | 3.999 | 131.2 | 0.0732; 0.1275 | 4,096; 8; −25.1 | 0.00009 | −24.9 |

**Table 6.** The constants at which the program reads $`\Lambda`$.<sup>[computed](../code/calc/variants/rime_capped_integers.py)</sup> Above the last level of Table 4 it places further levels with the count 0, up to $`Z = 40`$.

**Vectors.** [A Python reference](reference/rime-capped) follows this file and computes each line of [the vectors](reference/rime-capped/vectors) from their seeds and the coordinator's choices. It is the one program here that checks them. One file holds the weights of Round, First, a piece, the product of Admit, E and e on rows 1 to 8, thresholds of Accept, and a tie in Places. The other files hold whole runs on test rows, which the theorem does not cover. Only a test build accepts these rows, and (V1) and Check refuse them elsewhere. For the key check, the file of single functions pins the least nr, nb1 and nb2 that line 1 passes, and the least counts that line 7 passes on the first and on the last 200 samples, at lv lowered to 7 lv // 8, and on the first 200 also at dl = 0. [The same file](reference/rime-capped/vectors/parts.txt) pins the hits of one part of 70,000 samples, samples that run out, line 1 on both sides of both ends of the range at each coefficient, a key for which line 7 refuses a draw, and the amounts by a clock. Row $`128 + r`$ is row $`r`$ with nc = 1,024, and each count but the last is x + 3 isqrt(x) + 2 for x = count · 1,024 // nc of row $`r`$. Row 255 is row 2 with $`T = 3`$, shortened in the same way to 256 samples. Row 254 is row 255 with Qa = 60, Q = 6, B1 = 18 · 490 · 256 and B2 = 18 · 490 · bB. In a Reset of a whole run one of the six rows $`\rho`$ of places decides all answers of Under, so the vectors also pin six bounds of Reset, on matrices where each row $`\rho`$ in turn has the largest eigenvalue. Their inputs are in [heavy.py](reference/rime-capped/heavy.py), at terms = 49 for Gs[0], with bA = 8,560 and bB = 38,657, a pair that no row of Table 2 has.
