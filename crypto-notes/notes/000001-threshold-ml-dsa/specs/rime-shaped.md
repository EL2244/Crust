# Shaped Rime: specification

Shaped Rime is a variant of [Rime](rime.md) that binds sessions and makes nonces slightly wider along the multiples of the signer's share. Keys, messages and the coordinator are as in Rime; sessions need fewer attempts, most of all with three or more signers. [The page on cheaper local rejection](../ideas/test-split/rime-shorter.md#further-optimisations) gives the idea. It is a conjecture that Rime's proof still holds for this nonce. Shaped Rime has implementations in the [Python reference](../code/rime/reference/shaped.py) and in the Rust crate [code/rime](../code/rime) (rime::shaped), which passes its [vectors](../code/rime/vectors/shaped.jsonl).

## 1. Suites and rows

Suites 15 and 17 have the forms shaped-65 and shaped-87, with two rounds after the message. Suites 18 and 19 have the forms shaped-flags-65 and shaped-flags-87, and send accept bits first. Pieces, shares and steps are those of suites 1 to 4 with bound sessions, except for KeyCheck, step 2 of Commit and Accept. Check and (V1) refuse a suite byte without the option bit 128. The bits 32 and 64 follow the rules of suites 1 to 4: bit 32 is allowed in all four suites, and bit 64 in suites 15 and 17 alone, for $`T \ge 3`$. F takes two further purposes, SHAPE = 13 and DITHER = 14. At $`T = 2`$ [the schedule for two signers](rime-variants.md#7-two-signers-save-a-round) serves these suites, and its rules for the joint request bind.

A row has no lnMZ, tilt or off. It gives lnM, the logarithm of the rejection constant, the order of the moment that KeyCheck bounds, its two budgets mean and worst, and the variance b2 of the multiplier of section 3. The columns lnM, mean and worst are in units of $`2^{-30}`$, and nom is close to the mean of gram[0]. With $`L`$ and $`Z`$ as in the main specification, put $`\mathit{up} = 63 - (\text{the bit length of } Z)`$ and $`Z' = Z 2^{\mathit{up}}`$. ROOT, the square root of twice the filter bound, is 64 at ML-DSA-65 and 78 at ML-DSA-87. The rows come from [shaped_rows.py](../code/calc/rime/shaped_rows.py).

```text
suites 15, 18:  T N K(15) K(18) V hid lnM nom order b2 mean worst nb
2 2 11 5 222700000 21367 459600000 336300 239 38 3543348019 21861383536 5
2 3 13 6 225400000 21493 517200000 1682000 215 34 4617089843 23429046599 6
2 4 15 6 228100000 21619 567400000 2018000 198 31 5357971701 24438363914 7
2 5 16 7 230800000 21743 612000000 2354000 184 25 5927054868 26124138577 7
3 3 26 10 157400000 22112 551800000 336300 201 32 3607772528 22054657064 5
3 4 40 15 163100000 22496 677700000 2018000 167 27 5315022028 24255827804 7
3 5 59 22 166800000 22741 803300000 25560000 142 23 6023691632 24910810316 9
4 4 65 24 125100000 22864 625300000 336300 179 24 3908420239 23837068492 5
4 5 150 55 133800000 23612 821300000 2354000 140 19 5927054868 26328149524 7
5 5 171 63 104800000 23493 690100000 336300 164 22 4015794421 24492051005 5

suites 17, 19:  T N K(17) K(19) V hid lnM nom order b2 mean worst nb
2 2 8 4 194300000 19994 340100000 134700 319 52 2759516487 21152713932 4
2 3 9 4 194300000 19994 384900000 673300 285 47 3661459619 22022444810 5
2 4 10 5 196800000 20119 421400000 808000 262 43 4198330531 22473416376 6
2 5 11 5 199300000 20243 454900000 942600 244 40 4735201443 23192823398 6
3 3 16 7 136100000 20617 410200000 134700 267 44 2942052597 20433306910 4
3 4 22 9 141300000 20992 502100000 808000 222 36 4348654387 22494891212 6
3 5 30 12 146600000 21367 590700000 10240000 191 31 5164698173 23686744637 8
4 4 33 13 108600000 21372 463000000 134700 259 43 3532610600 22129818992 4
4 5 61 23 113900000 21862 611600000 942600 185 30 4681514352 23085449216 6
5 5 68 25 91100000 21987 508900000 134700 237 39 3511135764 22484153794 4
```

## 2. Constants of a share

For the integer share shat of $`i`$ in $`S`$, with parts shat1 and shat2, gram is the whole polynomial of line 2 of the main KeyCheck. Sym(x) keeps coefficients 0 to 127 of x, sets coefficient 128 to zero and coefficient $`256 - j`$ to $`-x[j]`$. On polynomials, // and >> act on each coefficient, <x, y> is the inner product of coefficients, and mul(x, y) = Sym(x y >> 40).

```text
KeyCheck(shat):
 1  if a coefficient lies outside [-2^nb, 2^nb), or 64 b2 (sum of |gram[j]|) > Z: return false
 2  depth = (1024 + 1023 order) 2 b2 nom;   total = 1024 Z + depth;   gamma = depth 2^40 // total
 3  slope = order (order + 1) 32769 nom Z 2^45 // (total depth) + 1;   linear = (order + 1) 2 b2 nom 2^40 // Z - gamma
 4  x = gram 2^40 // nom - 2^40;   y = Sym(x gamma >> 40);   y2 = mul(y, y);   inv = Sym(-4 y // 9) + 2^43 // 9
 5  three times:  sq = mul(inv, inv);  inv = 2 inv - sq - mul(sq, y);  return false if some |inv[j]| >= 2^42
 6  form = (-slope inv >> 50) + (slope >> 10)
 7  base = (linear x[0] >> 40) + y2[0] // 2 - (<y, y2> >> 40) // 3 + <y2, y2> // (4 (2^40 - gamma))
 8  base = (base >> 3) + tau form[0];   bound = LogMGF(form[1..127]);   room = worst - base
 9  return bound did not fail, and base + bound <= mean, and room > 0, and 2 ROOT^2 (sum of form[j]^2 over j = 1..127) < room^2

HalfLogDet(gram):
 1  s_1 = Sym(gram 2 b2 2^100 // Z);   s_(j+1) = Sym(s_j s_1 >> 100), for j = 1 to 6
 2  c_1 = s_1[0];   c_j = <s_(j // 2), s_(j - j // 2)> >> 100, for j = 2 to 14
 3  return 128 (sum of (-1)^(j+1) c_j // j) - 2^30
```

A scalar added to a polynomial is added to its constant term. (V9) runs this KeyCheck for each signer set, and the constant kappa = HalfLogDet(gram) is computed once for each share that passed.

## 3. The nonce and the test

Shape adds to an ordinary nonce the share times a short polynomial a, the *multiplier*, which Short draws. The digits d in base $`L`$ round the division by $`L`$ at random. Shape also returns ahead, the part of the exponent of the test that does not depend on the challenge.

```text
Short(key, label):   for p < 256:  v = the 14-byte integer at offset 14 (p mod 9) of F(key, SHAPE, p // 9, label);  idx = v mod 2^8
                     a[p] = (idx if v >> 16 < thr[idx], else alias[idx]) (1 - 2 (bit 8 of v)), with Table(b2, 1)
Digits(key, label):  all zero if L = 1.  Else for m = 0, 1, ...:  v = the integer of F(key, DITHER, m, label)
                     320 times:  append v L >> 1088;  v = v L mod 2^1088.     Keep one digit for each coefficient of a nonce.

Shape(ybar0, a, d):
 1  ybar = ybar0 + (a (shat1, shat2 / 4) + d) // L
 2  g = sum of p* y over the polynomials of the first parts, plus 8 times the sum over the second parts, for p in shat and y in ybar
 3  m = g 2 L b2 2^20 // Z;   m = m - gram m 2 b2 // Z;   n = 2^20 a - m
 4  exact = L^2 (E(ybar) - E(ybar0)) b2 2^41 + 2 b2 <n, gram n> + Z (<m, m> - 2^21 <a, m>),   for E(x, x') = |x|^2 + 32 |x'|^2
 5  ahead = -(-exact 2^up // (b2 2^41)) - ((kappa - lnM 2^70) Z' >> 100)

Commit, step 2:   label = H("nonce", [tk, j]);   (ybar_j, ahead_j) = Shape(Sample(kappa_i, NONCE, label, 32 V, V),
                  Short(kappa_i, label), Digits(kappa_i, label)), for the share of i in the S of the request, after (V12);
                  abort if a draw of Sample fails

Accept(c, shat, ybar, ahead, coins):
 1  W = c shat;   e = (2 L (<y, W1> + 8 <y', W2>) + |W1|^2 + 2 |W2|^2) 2^up + ahead
 2  return e <= 0, or both e < 2^70 and coins[m] < P[m] for every set bit m of e
```

The table P has 70 entries and takes $`Z'`$ in place of $`Z`$, and step 14 of Sign draws 70 coins. The state keeps ahead_j beside each nonce.

## 4. What the caller must ensure

[Section 10 of the main specification](rime.md#10-what-the-caller-must-ensure) holds, and these duties are added.

- Short, Digits, Shape, KeyCheck and HalfLogDet run in constant time, and a, d, ahead, gram and kappa are secret. This covers the divisions of secret values by public constants and the lookups of Short. At 5 of 5 in suite 15, the nonces of 18 states with their values ahead give four corrupt parties the key, and so do the multipliers of about $`2^{20}`$ released responses.<sup>[measured](../code/calc/security/attacks-rime-shaped-leaks.py), the second on a model</sup>
- No step may open a nonce or its seed, and a state that is dropped unanswered is erased like any other, since its nonces depend on the share.
- No value may wrap. On a share that passed KeyCheck, m and n lie under $`2^{32}`$ in size, e and ahead under $`2^{85}`$, exact times $`2^{\mathit{up}}`$ under $`2^{133}`$ and the products of HalfLogDet under $`2^{191}`$. At 4 of 5 in suite 15, e reaches $`2^{63}`$ in 134 of 20,000 attempts, and an e that wraps in 64 bits accepts.<sup>[measured](../code/calc/security/attacks-rime-shaped-leaks.py)</sup>
- An error in ahead does not show in the output, so an implementation must meet the [vectors](../code/rime/vectors/shaped.jsonl).
- A refusal shows neither its reason nor its time: [the theorem on the order of tests](../proofs/order-of-tests.md#2-the-rule-and-the-theorem) covers suites 1 to 8, 11 and 12 alone.
- [Table D](../proofs/rime.md#9-inputs-under-copies-and-at-the-host) and its claims on the test against passing faults do not cover these suites. The test does not read ahead: with the test on, one changed value ahead released a refused attempt in 2 of 2 plays in suite 15.<sup>[measured](../code/calc/variants/rime_pair_fault_inputs.py)</sup>
