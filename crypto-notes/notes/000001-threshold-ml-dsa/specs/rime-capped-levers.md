# Two counts with a centred row: specification

This specification pins down, in integers, the bytes and steps of [two counts with a centred row](../ideas/test-split/rime-capped-levers.md), in which row 0 of the commitment is centred, one coefficient of the challenge is fixed and the challenge is picked among candidates. It is framed as changes to two other specifications. Within it are the integers, steps, checks and parameter rows that [proofs/rime-capped-levers.md](../proofs/rime-capped-levers.md) and [specs/rime-earned.md](rime-earned.md) read. The signatures pass an off-the-shelf ML-DSA-65 verifier. The parameter rows are for 9 of 9 and 13 of 13, and for 3 of 5, 5 of 9 and 7 of 10. The theorem is Theorem 1 of [proofs/rime-capped-levers.md](../proofs/rime-capped-levers.md).

## 1. Overview

The two files changed are [the specification for a fixed set](rime-capped.md), the *first file*, and [the one for any set](rime-capped-any.md), the *second file*. The first file is changed by rows 33 to 36, the second by rows 41 to 49. Parts that this file does not name are inherited as written from the file it amends, as is the hash H defined there. A public *file* of 619,072 bytes, which anyone can make from the public key and which the key does not fix, is named at Open. It centres row 0 of the commitment, to make room for wider noise in that row.

| Step | Coordinator to party | Party to coordinator |
|-|-|-|
| 1, Commit | gid (73) | cm, cm', $`K`$ padded vectors (144 + $`K`$ lenA) |
| 2, Open | cm, fd, [$`S`$], the pairs (cm, cm'), $`K`$ sums (137 + [8] + 128 $`T`$ + $`K`$ lenA) | sd (64) |
| 3, Refine | cm, all sd, named bits, an index for each named attempt (73 + 48 $`T`$ + $`\lceil K/8 \rceil`$ + 2 each) | keep bits, a padded vector for each kept attempt (16 + $`\lceil K/8 \rceil`$ + lenB each) |
| 4, Reveal | cm, live bits, a sum for each live attempt, length of ctx, ctx, msg (74 + $`\lceil K/8 \rceil`$ + lenB each, ctx, msg) | sd', [tags] (64 + [32 ($`T`$ − 1)]) |
| 5, Sign | cm, all sd', [tags] (73 + 48 $`T`$ + [32 ($`T`$ − 1)]) | flags (16 + $`\lceil K/8 \rceil`$) |
| 6, Respond | cm, a list of attempts (73 + 2 each) | as in each file (17 + 3,040 for each response that fits; in the second file 16 + 3,200 each) |

**Table 1.** Messages, with lengths in bytes. Parts in square brackets belong to the second file alone. As in each file, a request starts with the number of its step in one byte and holds a *cue* of 8 bytes after gid or cm, and a reply starts with an *echo* of 16 bytes (section 8).

Checks are numbered as before. (C1′) and (C11) are added, and (V1), (C4), (C6), (C8), (S2), (S4) and (S6) are amended in the parts that this file names. The remaining checks are changed only indirectly, via the functions that this file alters. Section 10 catalogues the points at which this file diverges from the proof. The third stage and the form that draws nonces on a basis are ideas, told in [the page](../ideas/test-split/rime-capped-levers.md).

## 2. Conventions

Rows and places are those of the first file. *Row 0* is the centred row, and the *scored rows* are 1 to 5. A vector over all places is read modulo 16 L0 on row 0 and modulo 16 L on the scored rows, and *mod 16 L\** says so. In the same way L\* is L0 on row 0 and L elsewhere, and d\* is dW on row 0 and dA elsewhere. $`X^e a`$ is the product in $`\mathbb{Z}[X]/(X^{256} + 1)`$, for $`0 \le e \lt 512`$. Further tags of H are file, pick and rate, and AGAIN = 19 is a further purpose of F.

```text
EncA(v) = pack(v // L*, 4) || Enc(v mod L0 on row 0, L0) || Enc(v mod L on the scored rows, L), in lenA bytes
EncB(v) = Enc(v, L''), for 5 m values below L'', in lenB bytes
```

## 3. Parameters

A description names a row by its number, as in each file. (V1) and Check take the rows of this file alone, 33 to 36 or 41 to 49, and those files have no such numbers. The integers of the two files keep their meaning, and six are new.

| Integers of a row | Value in the proof |
|-|-|
| bW, L0 | $`V_W = 2^{40}/\mathrm{bW}`$, and $`L_0`$; dW = G / L0 |
| hW, cW | points on each side of a centre on row 0; $`1/N_W = \mathrm{cW}\sqrt{2\pi V_W}/2^{64}`$ |
| ng, nk | $`\mathsf{g}`$ and $`\mathsf{k}`$ |

All rows have $`V_1^\circ = V_1`$, $`c^\circ = 1`$, $`n_{\rm f} = 8`$ and a list of 256 candidates (the proof's $`\mathsf{G}`$). In this file G is always $`2\gamma_2`$. The theorem asks that L0 divides $`2\gamma_2`$, that bW ≤ bA, that 1 ≤ nk ≤ ng ≤ nk $`M`$, that nk $`(M - 1) \gt 1`$ if nk < ng, that both chances to keep a nonce are 0.06 or more on the two grids together, and that the share $`p_{\rm fit}`$ of fit challenges is $`2^{-11}`$ or more, or that the row meets (F0) of [Theorem F2](../proofs/rime-earned-premises.md#the-share-of-fit-challenges), as all 13 rows do at $`2^{19}`$ draws. The widths of integers need the conditions of each file, with 16 nc < 2^32 in place of 3 nc < 2^32, and also dW² < 4 ln 2 · $`V_W`$ and ng ≤ 16. In the second file the digest of a row joins the number of the row, the integers that this digest has there, in their order, and then bW, L0, hW, cW, ng and nk. [A program](../code/calc/variants/rime_levers_integers.py) tests these conditions at each row, and $`p_{\rm fit}`$, which all rows share, on one sample.


**Table 2.** Pieces and sharings. Rows 33 and 35 serve $`2^{20}`$ signatures and rows 34 and 36 serve $`2^{24}`$. Rows 41 to 49 serve $`2^{20}`$, $`2^{24}`$ and $`2^{30}`$ in turn, and their last column is read as in the second file.

```text
row  T         X1       X2 nb1 nb2
33   9 1092500000 12357000  18  15
34   9   31266000  3363900  16  14
35  13  107750000  6906500  16  14
36  13   30613000  3315700  16  14
```

```text
row T  N  gam        X1      X2        R1       R2 nb1 nb2 sizes
41  3  5  932 514650000 8389100 772706453 12595574  18  15 2: 1059, 1392 521
42  3  5  932  31037000 3339700  46599612  5014297  16  14 2: 1059, 1392 521
43  3  5  932  29183000 3204700  43815977  4811605  16  14 2: 1059, 1392 521
44  5  9 1486  46265000 4319700  85724669  8003996  16  15 2: 5678, 376 131; 3: 10699, 163 27 34; 4: 9309, 166 10 10 18
45  5  9 1486  29878000 3259100  55361108  6038804  16  14 2: 5678, 376 131; 3: 10699, 163 27 34; 4: 9309, 166 10 10 18
46  5  9 1486  28296000 3107300  52429812  5757533  16  14 2: 5678, 376 131; 3: 10699, 163 27 34; 4: 9309, 166 10 10 18
47  7 10 1286  43823000 4224000  81308171  7837111  16  15 1: 5141, 556; 2: 3872, 492 123; 3: 4996, 321 20 26
48  7 10 1286  29820000 3257200  55327332  6043333  16  14 1: 5141, 556; 2: 3872, 492 123; 3: 4996, 321 20 26
49  7 10 1286  28296000 3107300  52499738  5765212  16  14 1: 5141, 556; 2: 3872, 492 123; 3: 4996, 321 20 26
```

**Table 3.** Widths and grids.

```text
row  b1   bW   bA    bB L0  L L' L''  m hW hA hB                   cW                   cA                  cB
33  761 2342 6185 27412 16 24  4  57 34  8  7 12 11114667304062091264 12030563480259133440 7204445758145167360
34  644 2342 6185 24739 16 24  4  59 30  8  7 12 11114667304062091264 12030563480259133440 6954526662967623680
35  930 3970 8103 32412 22 31  4  80 34  8  8 14 10526689050854948864 10672436395162140672 6162771441548394496
36  872 3970 8103 32412 22 31  4  80 34  8  8 14 10526689050854948864 10672436395162140672 6162771441548394496
41  273  673 2545 11414  8 16  4  35 34  7  7 12 11907590406766723072 11582319320848269312 6961390699417698304
42  263  673 2545 11414  8 16  4  35 30  7  7 12 11907590406766723072 11582319320848269312 6961390699417698304
43  263  673 2545 11414  8 16  3  27 30  7  7  9 11907590406766723072 11582319320848269312 9281778914678276096
44  395 1527 3807 15229 12 22  3  37 30  7  8 11 11956779440389488640 10308773733724389376 7936531316596736000
45  382 1527 3807 13744 12 22  3  38 30  7  8 11 11956779440389488640 10308773733724389376 7679211622228361216
46  382 1527 2715 13744 12 16  4  44 40  7  7 11 11956779440389488640 11957500907054432256 7516930971708162048
47  517 2138 4810 19241 16 22  4  54 30  8  7 12 10621663113533980672 11580366494474960896 6690710101706276864
48  501 2138 4810 19241 16 22  4  54 30  8  7 12 10621663113533980672 11580366494474960896 6690710101706276864
49  485 2138 4810 17453 16 22  3  40 30  8  7 10 10621663113533980672 11580366494474960896 8645219295933759488
```

**Table 4.** Scores, the pick, sessions, the test and the counts of one party.

```text
row d0 cap     S0 ng nk  K ns   f1   f2    lm          Qa          Q           B1             B2
33   4 300  80714  1  1  1  1   27  258  5509     2530000    1140000  14085000000   496340000000
34   4 300  80714  6  5  4  4  956  976 15229   190100000   19280000 237270000000  7749800000000
35   6 500 123712  8  7  3  2  269  461  9822    10140000    1231000  15214000000   675220000000
36   6 500 123712  9  7 16  4  976  990 18277   922300000   20040000 246620000000 10919000000000
41   3  80  18834  1  1  1  1   56  379  5700     1462000    1090000  13469000000   196270000000
42   3  80  18834  8  7  1  1  963  983 12676    32370000   17540000 215850000000  3022500000000
43   3  80  18834  6  5  1  1 1024 1024 15402  2354000000 1121000000            0              0
44   4 200  51549  6  5  1  1  646  760 13517     3266000    1123000  13876000000   279420000000
45   4 200  51549  9  7  2  2 1000 1007 18145    85060000   18230000 224340000000  4357300000000
46   3  80  18834  8  6  2  2 1024 1024 20483  6630000000 1221000000            0              0
47   4 200  51549  6  5  2  2  682  777 15708     7149000    1185000  14648000000   373030000000
48   4 200  51549  8  6  4  4 1002 1008 20796   208800000   18980000 233580000000  5933400000000
49   4 200  51549 10  7  6  4 1024 1024 23920 19640000000 1249000000            0              0
```

**Table 5.** Admission and the key check.

```text
row    chi   a1   a2      nr    fm fe        nc    lv  dl counts
33  176000  278 2974 5263105 34732 36  10000000  7484 123 6580000 5150000 3770000 2520000 1550000 875000 466000 226000 103000 44100 17800 6760 2440 835 278 87 26 8 2 1 0
34   46400 2222 2846 7498249 49441 36  10000000 40712 473 6350000 4890000 3520000 2310000 1390000 769000 401000 190000 84400 33600 12900 4770 1600 504 151 43 12 3 1 0
35   74700 1409 2883 6567080 37436 33 100000000 22120 279 61900000 47200000 33300000 21600000 12900000 7050000 3580000 1710000 752000 309000 117000 42800 14900 4870 1480 446 127 34 9 2 1 0
36   35000 2316 2991 7822005 45253 39 100000000 56295 656 64300000 49700000 35600000 23400000 14300000 7970000 4080000 1930000 845000 349000 131000 45900 15800 4980 1490 420 116 31 8 2 1 0
41  181000  312 2739 5177192 52502 33   1000000  7157 118 634000 488000 347000 229000 140000 78700 40900 19800 8950 3840 1550 595 220 78 27 9 3 1 1 0
42   70400 2082 2751 7464108 37109 36   1000000 26688 326 684000 544000 403000 276000 173000 102000 54900 27900 13100 5650 2330 917 341 121 41 14 5 2 1 0
43   67000 2107 2726 7471767 55854 36   1000000 28070 343 714000 572000 427000 293000 185000 109000 58700 29100 13600 5930 2470 959 350 123 42 14 5 2 1 0
44   52600 1934 2874 7660255 34628 35   1000000 36679 436 701000 564000 420000 290000 186000 110000 60400 30400 14600 6500 2700 1080 406 150 54 19 7 3 1 1 0
45   42400 2333 2971 8368648 60318 38   1000000 49749 561 737000 606000 462000 322000 209000 126000 69600 35900 17300 7820 3360 1390 546 206 75 27 10 4 2 1 0
46   45600 2492 2832 8386686 33493 39  10000000 46264 588 6860000 5370000 3890000 2580000 1560000 862000 438000 208000 91900 37200 14200 5150 1800 575 181 55 17 5 2 1 0
47   41400 2106 2943 8050637 37830 37   1000000 48987 574 680000 542000 400000 273000 173000 99800 53500 26800 12600 5430 2250 884 336 122 44 16 6 2 1 1 0
48   32200 2332 2971 8415570 61311 39  10000000 65835 766 6580000 5160000 3700000 2470000 1520000 863000 454000 221000 99900 42000 17200 6510 2360 814 278 91 29 9 3 1 1 0
49   33700 2341 2968 8423018 40774 37  50000000 63000 714 32500000 25400000 18200000 12200000 7400000 4200000 2210000 1080000 491000 213000 85800 32800 12200 4350 1490 486 156 49 15 5 2 1 0
```

## 4. Nonces

Round has a third grid, with N = 16 L0, D = dW, e = 1, h = hW, c = cW, KAP = bW · 2^113 and sh = 27. Line 2 of Nonce rounds row 0 on this grid, and line 3 reads gW(k) = k dW + k // (16 L0) there. Finer reads 60 m bytes, for the 5 m places of $`I`$, which all lie on scored rows.

## 5. Challenges, tests and the key check

**Fit challenges.** For a challenge $`c`$ with $`c_0 = 1`$ let $`c'`$ be $`c`$ with this coefficient set to 0. It has 48 terms. A value ctilde is *fit* if SampleInBall ends on 256 bytes, gives $`c_0 = 1`$, and $`c'`$ passes the two filters. From here on $`c'`$ stands for $`c`$ in Spec, auto, Admit, W, E, e, the ledger, the label of masks and the response. Only Combine reads $`c`$.

**Admission and test.** Let b[p] be bW on row 0, bB on $`I`$ and bA at the other places. E, e, Energy and e' read this b. Admit changes in four lines.

```text
beW = ceil(chi f2^2 bW X2 / 2^39)                                        R2 for X2 in the second file
1  also:  yW[t] = al_2 - beW S[t]
3  for each scored row
4  PW = the product of yW[0..127];   R = the product of v of P1 five times, v of P0 five times, v of PW, and all dg, row by row
5  admit if v 2^(x + 5 x1 + 5 x0 + xW) >= fm 2^(48 * 1408 + 150 m - fe), for the exponent xW of PW
```

**Key check.** A sample draws $`c'`$ until it passes the filters, and then sets on the scored rows. With key and label as in each file, these lines take the place of lines 3 to 6 of the first file's KeyCheck, and of lines 4 to 6 of the second's.

```text
Terms(b), for 136 bytes:  d = 255 zeros;   for i = 207 to 254:  read the next bytes, first from b[6], until one, x, is at most i;   fail if b runs out
                          d[i] = d[x];   d[x] = 1 - 2 (bit i - 207 of b[0..6], lowest first);      return c' with c'[0] = 0 and c'[1 + i] = d[i]
for s < nc:
a   c' = the first that does not fail and passes, among Terms(F(key, CHECK, 3 s, label)) and Terms(F(key, AGAIN, 16 s + r, label)) for r = 1 to 15
b   b = F(key, CHECK, 3 s + 1, label) || F(key, CHECK, 3 s + 2, label);   I as in line 5 of the first file, on the scored rows alone and on the bytes of b
c   if there is no c', or b runs out:  raise all hits;    else raise the hits by E (or Energy) on c' and I, as in each file
```

## 6. The file and the offset

The file has the length and the four parts of [Glaze's](glaze-centred.md#4-the-lattice-and-the-file), every string of this length decodes, and Centre is [Glaze's](glaze-centred.md#5-the-rule). A0 and A1 are columns 0 and 1 of $`\mathbf{A}`$, and (t1, t0) = Power2Round(t). In the first file t is the sum of the images in the recovery data, and in the second file t0 is that of the record. Nothing else gives t0.

```text
Install(file):   refuse unless it has 619,072 bytes;   fd = H("file", [gid, file]);   keep its tables under (gid, fd)
Off(file, e, beta), for e < 2^16 and 256 values beta below L0:
1  b = e // 512;   w = (dW beta + X^b A1[row 0] - 2^13 t1[row 0]) mod q, in 0 to q - 1
2  u_0 = Centre(w) + X^(e mod 512) v0 over the integers;   u = (u_0, X^b, 0, 0, 0)
3  o = (A u - 2^13 t1) mod q, in 0 to q - 1;   return u and o
```

A party computes fd from the bytes at each Install, with the gid of the key for which it installs, and may hold several files for a key. No step tests a file for security. [Glaze's maker](glaze-centred.md#6-making-testing-and-installing-the-file) makes a file from rho, independently of all signers. A poor file costs attempts and responses: on rows of earned responses, a file that passes Rate can cost [about a seventh of the responses](../code/experiments/attacks-earned/results/side-counts-poor-file.txt) ([the play](../code/experiments/attacks-earned/tests/side_counts_poor_file.rs)). An honest coordinator tests a file before it names it, on a seed that it draws once it holds the file. This test is not normative. Tri is defined in section 8.

```text
Hints0(beta, o):  the sum over row 0 of Tri(wR, G / 2 - |x|), for the centred place x of (dW beta + o) mod (q - 1)
                  and wR = isqrt(6 (T 2^40 // bW + 2^28))
Rate(file, seed), for a file under the key's gid and a seed of 32 bytes:
1  for r < 64:  b = H("rate", [fd, seed, le(r, 1)], 2 + room(L0, 256));   e = the integer of b[0..2];   beta = Digits(b[2..], L0, 256)
                (u, o) = Off(file, e, beta);   add Hints0(beta, o), and add the squares of u_0
2  pass if v0 is not zero and has no entry over 2^17 in size, no entry of a u_0 reaches 2^18 in size, no Hints0 is over 8 * 2^17,
   the first sum is at most 64 * 4 * 2^17 and the second at most 64 * 256 * 2^32;   no verdict if the seed is zero or Digits fails
```

## 7. Counts

The ledger keeps Gs and the five matrices Hs<sub>ρ</sub> of the scored rows, and Fold, Under and Reset run over these rows. A stored pair has 208 bytes, ctilde and a string of 256 bits for each scored row. In memory a party also keeps *made*, which in this file is the number of Commits that this process has run on these counts, mod 2^64; the date that the first file keeps under this name is late₀ below. (C8) refuses a value that is not fit.

Three rules change in these parts, and all else in them stays.

- (S2) Each stored pair has m places in each scored row and a fit ctilde. Gs[0] is 48 n, and no entry is larger in size.
- (S4) A process that counts by a clock reads the monotone clock, and after that late, when it makes its counts and again at steps 2 and 6. It refuses to make counts if late lies before start, and else keeps both readings as reading₀ and late₀. If late ≤ end, each amount rises to bound · min(reading − reading₀, late − late₀) // (end − start), where a negative difference counts as 0. So the monotone clock may start anywhere, and if it runs fast, a process gains only what the other clock gains too. The premise on counts still needs both first readings to be taken after Recover or Load, in seconds, on the clocks of the later readings, and late never to fall, also from one process to the next.
- (S6) Commit reads att and made and raises made in one act.

By a clock and on a row with a ledger, a new process cannot open a session until its share of B2 holds ns slots. This takes ns · 490 · bB · 4 (end − start) / B2, which is one to two hours of a year at the rows for $`2^{20}`$, so the caps need few restarts.

## 8. A session

Low gives pads for two moduli. High reads 5 m K for 6 m K. Places reads the file, and Pick takes the place of Challenge. The view vw\* is vw in the first file and vw'' in the second. In the hashes below each of list, sums, all sd_l and all sd'_l is one part, the joined bytes as sent.

```text
Low(l, sd):    b = H("low", [gid, l, sd], 64 + room(L0, 256 K) + room(L, 1280 K));   cm = b[0..64]
               the pads of row 0 are Digits(the next room(L0, 256 K) bytes, L0, 256 K), and the others Digits(the rest, L, 1280 K)
Places(j, e):  beta = (S_j - sum of p_(l,j)) mod L0 on row 0;   (u, o) = Off(file, e, beta)
               b, (C4), ranks and I_j as in the first file, on the scored rows alone
               key[p] = the integer at bytes 4 (p - 256) to 4 (p - 256) + 3 of H("order", [vw, all sd_l, le(j, 2)], 5120)
Tri(w, d):     s = min(max(w - d, 0), 2 w) (2^40 // w) >> 32;   return s^2 if s <= 256, else 2^17 - (512 - s)^2
Pick(j):
1  k = (S_j - sum of (p_(l,j) + L* p'_(l,j))) mod 16 L*;   r as in Challenge;   a = (d* k + dB r + o) mod (q - 1)
2  w1 = (a + G / 2 - 1) // G mod 16;   x = (a + G / 2 - 1) mod G - (G / 2 - 1), the centred place of a;   up[p] = 1 if x[p] > 0, else -1
3  near = the 8 places of I_j with the largest |2 x - 1|, from the largest on, the lower place first at a tie
4  for n = 0 to 255, until ng values are fit:  w1_n = w1 with up[p] added mod 16 at p = near[i] for each set bit i of n
       ctilde_n = SHAKE256(mu || w1Encode(w1_n)), 48 bytes
   there is no pick if fewer than ng are fit
5  for each fit n:  v = x + c'_n t0, less G up[p] at each moved place p;   score = sum over p of Tri(isqrt(6 T 2^40 // b[p]), G / 2 - |v[p]|)
6  order the fit n by score, then by n;   the pick is number U mod nk, from 0, for the integer U of H("pick", [vw*, all sd'_l, le(j, 2)])
Echo(request, x) = H("echo", [request, x], 16)
```

A state also keeps fd from Open on, and o for each kept attempt. Expire refuses the counts of another key or party. The steps change in these parts, and all else in them stays.

```text
Commit:    0  also refuse unless the counts in hand are those of gid and i
           1  tk = F(kappa_i, TOKEN, 0, H("token", [gid, i, 48 fresh bytes, st]))[0..64];   made = made + 1
              st = le(att, 8) || le(made, 8) || le(reading0, 8) || le(late0, 8), where both readings are 0 on disk
           2  send EncA((k_j + p_j + L* p'_j) mod 16 L*) for each j
Open:      3  also (C1') The file in hand is kept under gid and the fd of the request.
           5  vw = H("view", [gid, fd, list, sums as sent]), or H("view", [gid, fd, S, list, sums as sent]) in the second file
Refine:    6  also (C11) The file in hand is kept under the gid and fd of the state.
Reveal:    9  (C6) The approval that the step takes names gid, ctx and msg, and in both files its test comes after (C5).
Sign:     12  flag_j = j is live, Pick(j) exists, Admit(I_j, c') and Accept(e, Bytes(tk, COIN, j, 0, 0, 12)), on the c' of the pick
Respond:  14, 15  on ctilde and c' of the pick
Refine to Respond:  in the first file too, the state keeps the set of all parties with a second copy, and tests both as in the second file
each reply starts with Echo(request, x):  x is empty, but at Respond it joins ctilde_j and c'_j (256 bytes, 255 for -1) for each j of the list
```

**The coordinator** names a file that it has installed, and searches the $`2^{16}`$ indices as 128 runs of Centre with 512 turns each. It names no index whose u_0 has an entry of $`2^{18}`$ or more in size, or whose Hints0 passes $`8 \cdot 2^{17}`$. It runs Pick as a party does, and Combine on $`\mathbf{u} + \sum_l \mathbf{z}_l`$ with $`c`$ and w1 of the pick. In the second file it adds $`\mathbf{u}`$ mod $`2^{20}`$ before it centres the sum. It draws the cue of a request after it has the replies that the request reads, apart for each signer. Ours is H("fresh", [seed, le(n, 2), le(a, 2)], 8), where n counts the rounds of requests that the session has sent and a is the signer's position in the set that the coordinator has chosen, both from 0. The seed has 32 fresh bytes, which are not all zero, stays secret and serves one session.

A reply that is empty, or whose echo is not the one of the last request to this signer, names nobody. It may be late, repeated or meant for another signer, its sender may have reached another pick, and a lying signer can send one as it can stay silent. In the first file an honest response has $`\mathbf{A}\mathbf{z}_l - c'\mathbf{t}_l`$ within h\* d\* + 1 + 48 · 2^(nb2 − 10) of the coarse point at each place (the difference centred modulo $`q`$), where h\* is hW on row 0 and hA elsewhere. Anyone can compute an echo, so the place of a reply comes from its authenticated link. This link carries the replies of a signer alone, since a party that relays bytes of others, as in key generation, could otherwise be convicted on them. A reply with a true echo that fails this test, a length, an encoding, (C3) or (C7), or that sets a keep bit on an attempt with no index or a flag on an attempt that is not live, then comes from a party that left this file, unless two different requests to it share an echo. Among $`n`$ requests this has a chance near $`n^2 2^{-129}`$, and a search takes about $`2^{128}/n`$ hashes, or $`2^{64}`$ if the seed is known, as in the first file.<sup>sketch</sup> The name is no proof for others. Key generation has no echo. There a name follows only a signed value that fails: (V4) in the first file, and a coin or an opening in the second. This name is no evidence for others either. A party in a session names no other party, and a seed that fails (C3) or (C7) names the coordinator.

## 9. What the caller must ensure

The duties of [the first file's section 10](rime-capped.md#10-what-the-caller-must-ensure) and of [the second file's section 9](rime-capped-any.md#9-what-the-caller-must-ensure) hold, where $`S`$ starts at byte 137 of Open. The echo does not show who sent a reply. These duties join them.

- The host reads the step and gid or cm from a request, which has 73 bytes or more. It looks for a stored reply, filed as in Rime by requester, gid, party, step and bytes. If there is none, it runs Commit or hands the request only to a state that waits for this step. A state that takes a request of another step is used up. The host drops all states of a process with its counts, those after Commit too.
- The host files store, head and matrices by gid and party. It never opens a string that is present under its name for writing; it writes to a new name and renames only once the string has reached the disk. The store and the counts at zero take their name by a step that fails if the name is present (S1). It removes matrices only under the lock of the first file's (S2), while no write waits, and only among those of this gid and party that the head on disk does not name, by the names under which they are present. It removes none unless this head has the bytes of its newest write, or those that passed its load if it has written nothing since, and none before the write of this head has landed, which a read does not show.
- Anyone may make a file. The host keeps files by gid and fd, installs from the bytes after each start, and keeps no name that another process or key computed. It takes a file from a coordinator that it admits, bounds the files for each coordinator, and drops one only when no session waits for Refine on it. So a file that came first bars no other. A file counts once for each coordinator that handed it, so that new files from one of them do not drop it for another. A party that lacks the named file refuses Open and spends no count, while the other signers of that session spend their attempts. No message of Table 1 carries a file, and an empty reply gives no reason. So an honest coordinator keeps the bytes, hands them to each signer before it first names the file to that signer, and hands them again to each signer from which Open draws an empty reply or none.
- An approval is filed ahead by whoever approves, with gid, ctx and msg. A host that fills in gid from the signer or the request voids this part of (C6). An approval may serve several sessions, and each can give as many signatures as it has slots. The party's 48 fresh bytes never follow from a request.

- A verifier or a relying party needs no file. It takes the key as in each file, from a description that it trusts, and compares gid.

- All signers must run Centre, Off, Places and Pick bit for bit alike, so a twin of the build, under the same compiler and flags, meets test vectors for them before it signs (section 11). The theorem does not cover a wrong build. A difference alone draws no response on an untested $`c'`$, since each party tests, charges and answers one $`c'`$, and masks hash it.<sup>sketch</sup> Masks do not hash the set $`I`$.
- A lying coordinator may name a poor file in each session. Like other lies, this spends both counts. An honest coordinator draws a fresh seed for each run of Rate once it holds the file, and drops a file that fails. Each file that a maker hands in is one more try at each coordinator. So an honest coordinator takes files only from makers that it admits, and bounds the files that it tests from each, over restarts too, where a file that comes again counts again. Each trial makes the test of section 8 on size and on row 0, and the coordinator of section 8 names no index that fails it. So a file whose offsets fail this test in a share $`p`$ of the trials passes a run with chance at most $`(1 - p)^{64}`$: one run in 4 at 2%, one in 27 at 5% and one in $`10^5`$ at a sixth. A maker that knew the seed ahead could make these tries alone, by changing fd. The other bounds are loose. They admit 4 hints on row 0 in the mean, where Glaze's stored file predicts 1.2 to 1.5 in [the vectors of earned responses](../code/rime-earned/vectors/parts.txt), and near three times the squares of that file, with entries up to $`2^{18}`$ that push $`\mathbf{z}`$ over its bound. So a file can pass Rate on 994 to 1,000 seeds of 1,000 and waste about a seventh of the responses and a tenth to a sixth of the attempts, or more, on rows 1, 5 and 10 of earned responses, which take this file and this test (15 ± 1, 16 ± 2 and 13 ± 2% of the responses; 9 ± 3, 17 ± 4 and 13 ± 5% of the attempts).<sup>[measured](../code/experiments/attacks-earned/results/side-counts-poor-file.txt)</sup> [The play](../code/experiments/attacks-earned/tests/side_counts_poor_file.rs) runs one maker, so it bounds no other file. Qa and Q lie about 2% over what the cap needs at the attempts per signature that [the program](../code/calc/variants/rime_levers_integers.py) computes, and on the eight rows with a ledger and a pick, with Tri as the score, the ledger ends a key 0.5 to 0.9% before Q at the median key and at most 1.1% before it, so the margin in responses is about 1 to 1.5% there.<sup>[measured](../code/calc/variants/rime_levers_ledger_spread.out)</sup> So such a file ends the key 8 to 15% before its cap, up to about a point more on those rows, or earlier.<sup>estimated</sup>
- On disk, each state that passes Open raises att above the value that its token read, and st, and so tk, carries att. So fresh bytes that repeat after a restart meet a new att and repeat no nonce that was opened.<sup>sketch</sup> By a clock the same holds if the new process reads another second, since st then carries a new reading.<sup>sketch</sup> A copied process, a restored disk or a second load in one process has no such guard, and there a repeat gives the key part away as before. The attack runs in three steps. A load of the older head, a clock set back or a state held over a second load brings back the att, made and readings of a state that was already opened, and where the fresh bytes repeat too, Commit forms the same tk and so the same nonce. The coordinator answers this attempt with a c' other than the first. In the first file two responses on one nonce to different c' differ by the difference of the two c' times the key part, and this gives the coordinator the part, as in Rime. The key is the sum of the parts, so a forgery follows beside $`T - 1`$ corrupt parties, or with one such repeat at each honest party. In the second file corrupt co-signers take their masks off both responses and get the answering share in the same way, and with it a forgery.<sup>sketch</sup>
- Rows 33 to 36 have no guard in key generation, so a fault in these rows, such as a flipped bit in lv, nc or nr, can loosen or skip the key check, and a fault that turns role to zero while a run waits can reveal the key part, as [the first file's section 10](rime-capped.md#10-what-the-caller-must-ensure) describes.

- Round on row 0, the pads of row 0 and the terms of E and e on row 0 run in constant time. The file, Off, Places and Pick read public values alone.

## 10. Beside the proof

The tables of [the first file](rime-capped.md#11-beside-the-proof) and of [the second](rime-capped-any.md#10-beside-the-proof) apply here too, except that the check has 20 to 23 levels. The following lines are added to them.

| The proof | This file | Why the theorem holds |
|-|-|-|
| a program Off, total and deterministic | section 6 | each string of the length decodes, sums wrap, and the steps are fixed in number |
| the state keeps the file | it keeps fd, tests the file again at Refine and then keeps o | a name fixes its bytes but for a collision, which Game 1 counts |
| six matrices in the ledger, with $`V_W`$ on row 0 | five | bW ≤ bA and each Hs is positive, so the matrix of row 0 lies under each other one, and top bounds it too |
| the check draws challenges and rejects those that are not fit | it draws $`c'`$ on 255 places and rejects on the filters | a uniform challenge with $`c_0 = 1`$ has a uniform $`c'`$, and the number of bytes that a try reads does not depend on its value |
| the score reads the public key | it reads t0 of the recovery data or the record | gid fixes it before the first Commit, and the adversary knows it |
| a move is upward at a tie | no tie arises | G is even |
| a product of two bounds with one margin | a margin at each place of each grid | the margins multiply to over $`1 + 2^{-20}`$ |
| a value is fit by its challenge | also only if SampleInBall ends on 256 bytes | fitness still reads the value alone, and the bytes that are read do not depend on the challenge; [the balance of the table on streams that end](../proofs/rime-earned-premises.md#departures-of-the-specifications) holds inside $`2^{-540}`$ |
| the label of a token holds gid, $`i`$ and fresh bytes | also att, made and two readings | equal labels need equal fresh bytes |
| no echo; Commit reads no counts | the echo reads the request, as in both files, and at Respond also ctilde and $`c'`$ of each listed pick; Commit needs the counts in hand | the echo stays a public function of values that the adversary holds; the refusal reads such values |
| amounts accrue from the moment of taking up | and not beyond late − late₀ | the amounts are lower |
| no test of a state | the steps after Open test its set as in the second file, where a fixed set must hold all parties | further refusals, which need a fault, since Open wrote both copies |
| masks hash the value of the pick | also $`c'`$ | the value fixes $`c'`$ |
| (C8) and Expire as in the first file | (C8) also refuses a value that is not fit, and Expire refuses counts of another key or party | both refusals read public values |
| the coordinator picks the offset of least score if it meets (C4), and in the second file it centres the sum before it adds $`\mathbf{u}`$ | it names an index that passes Places and the bounds of section 8 on u_0 and Hints0, and in the second file it adds $`\mathbf{u}`$ mod $`2^{20}`$ before it centres the sum | the theorem does not read the coordinator |

## 11. Errors, sizes and vectors

The program [rime_levers_integers.py](../code/calc/variants/rime_levers_integers.py) tests each row against the conditions of the theorem and of section 3. The bounds of [the first file's section 12](rime-capped.md#12-errors-sizes-and-vectors) on Accept, Factor and Admit, and its formulas for Exp and Round, are proved for any grid in range. Its figures for Exp, Round and an attempt are computed at its own rows, and the program computes them again on the three grids. In Admit, yW is a lower bound as y0 is. In the second file the shift of the levels is $`\nu_\delta`$ with

```math
2^{82}\nu_\delta^2 = 490 \cdot 1280 \mathrm{f1}^2 \mathrm{b1} + \mathrm{f2}^2\big(490(1280 \mathrm{bA} + 256 \mathrm{bW}) + \min(490 \cdot 1280, 48^2 \cdot 5m)(\mathrm{bB} - \mathrm{bA})\big) .
```

**At these rows.** One value of Round errs by under $`2^{-87.2}`$ on the coarse grids and $`2^{-86.2}`$ on the fine ones, one value of First, of a piece or of a noise by at most $`2^{-92.7}`$, and an attempt by under $`2^{-66.9}`$, where the proof allows $`2^{-59}`$. On sampled pairs the product in Admit lies 0.003 to 0.007 under its value, in the logarithm. Digits runs out with chance under $`2^{-200}`$. The exponent of the test stays under $`2^{126}`$ in size, and a score under $`2^{28}`$.<sup>proof; [computed](../code/calc/variants/rime_levers_integers.py)</sup> Of 200,000 values of $`c'`$, 534 missed a filter. So $`p_{\rm fit}`$ is about 0.095, and 256 candidates hold fewer than ng fit ones with chance near 0.0002 or less. At this rate of misses some sample of a key check runs out of tries or bytes with chance under $`2^{-37}`$, which moves the chance to pass alone.<sup>[measured](../code/calc/variants/rime_levers_integers.py)</sup>

| Row | $`T`$ of $`N`$, cap | $`\sigma`$ | $`\upsilon`$ | $`\hat\sigma`$ | $`M`$; nk of ng | $`a`$, $`R`$, $`\log_2(\Gamma_0/a)`$ | mean $`\nu`$; $`\nu_Z`$ | pass | bits lost; flip |
|-|-|-|-|-|-|-|-|-|-|
| 33 | 9 of 9, $`2^{20}`$ | 32.28, 3.433 | 0.974, 0.748 | 5.19, 1.721 | 1.088; none | 1,024, 4, −21.6 | 0.0207; 0.0406 | 0.94 | 1.0; 3.6 |
| 34 | 9 of 9, $`2^{24}`$ | 5.46, 1.791 | 0.066, 0.047 | 5.28, 1.748 | 1.262; 5 of 6 | 4,096, 8, −24.8 | 0.0487; 0.0843 | 0.85 | 1.5; 2.3 |
| 35 | 13 of 13, $`2^{20}`$ | 10.14, 2.566 | 0.737, 0.550 | 5.19, 1.721 | 1.162; 7 of 8 | 2,048, 4, −21.5 | 0.0357; 0.0645 | 0.91 | 1.0; 3.1 |
| 36 | 13 of 13, $`2^{24}`$ | 5.40, 1.778 | 0.047, 0.033 | 5.28, 1.748 | 1.322; 7 of 9 | 8,192, 8, −24.8 | 0.0574; 0.0984 | 0.83 | 1.5; 2.0 |
| 41 | 3 of 5, $`2^{20}`$ | 22.15, 2.829 | 0.945, 0.630 | 5.19, 1.721 | 1.091; none | 1,024, 4, −23.3 | 0.0197; 0.0400 | 0.95 | 1.0; 3.6 |
| 42 | 3 of 5, $`2^{24}`$ | 5.44, 1.785 | 0.060, 0.040 | 5.28, 1.748 | 1.213; 7 of 8 | 4,096, 8, −26.4 | 0.0386; 0.0687 | 0.89 | 1.5; 2.5 |
| 43 | 3 of 5, $`2^{30}`$ | 5.28, 1.748 | 0 | 5.28, 1.748 | 1.265; 5 of 6 | 8,192, 8, −33.1 | 0.0396; 0.0708 | 0.93 | 1.5; 2.3 |
| 44 | 5 of 9, $`2^{20}`$ | 6.64, 2.030 | 0.369, 0.258 | 5.28, 1.748 | 1.229; 5 of 6 | 2,048, 8, −23.0 | 0.0447; 0.0799 | 0.92 | 1.5; 3.0 |
| 45 | 5 of 9, $`2^{24}`$ | 5.34, 1.763 | 0.023, 0.017 | 5.28, 1.748 | 1.319; 7 of 9 | 4,096, 8, −27.2 | 0.0521; 0.0911 | 0.94 | 1.5; 2.0 |
| 46 | 5 of 9, $`2^{30}`$ | 5.19, 1.721 | 0 | 5.19, 1.721 | 1.367; 6 of 8 | 16,384, 16, −34.1 | 0.0502; 0.0885 | 0.94 | 1.0; 1.9 |
| 47 | 7 of 10, $`2^{20}`$ | 6.46, 2.007 | 0.334, 0.241 | 5.28, 1.748 | 1.271; 5 of 6 | 2,048, 8, −22.8 | 0.0516; 0.0911 | 0.94 | 1.5; 2.2 |
| 48 | 7 of 10, $`2^{24}`$ | 5.33, 1.762 | 0.021, 0.016 | 5.28, 1.748 | 1.373; 6 of 8 | 8,192, 8, −26.7 | 0.0598; 0.1048 | 0.91 | 1.5; 1.9 |
| 49 | 7 of 10, $`2^{30}`$ | 5.19, 1.721 | 0 | 5.19, 1.721 | 1.440; 7 of 10 | 16,384, 16, −33.5 | 0.0585; 0.1030 | 0.91 | 1.0; 1.7 |

**Table 6.** The rows in the terms of the proof.<sup>[computed](../code/calc/variants/rime_levers_integers.py)</sup> Each row has $`Jp_{\rm ok} \le 4`$, $`\epsilon_1 \lt 2^{-1800}`$, $`\epsilon_{\rm n} \lt 2^{-40}`$, terms of the key check under $`2^{-124}`$ at $`Z = 40`$ and $`\Lambda_{\rm s} \lt 2^{-20}`$, and $`\hat\sigma`$ is, at the digits printed, one of the pairs that [the published estimator rates](../security/margins.md#variants). The flip is the further cost in bits of the released win. Bits lost and flip sum to at most 4.7, and SelfTargetMSIS has 7.7 bits of room in gates and 5.3 in core-SVP.<sup>computed; [estimated](../security/margins.md#five-cost-models)</sup> *Pass* is the value at which the bits lost are read. Splitting on vectors from fixed seeds (300 per row for a fixed set, 920 for any set) estimates the share of draws that pass the check in the first file, or by a union bound the chance that all rests pass in the second, at 0.94, 0.84, 0.92 and 0.83 for rows 33 to 36 and 0.95, 0.90, 0.93, 0.92, 0.94, 0.94, 0.94, 0.91 and 0.91 for rows 41 to 49, less one error and rounded down.<sup>[estimated](../code/calc/variants/rime_levers_pass.py)</sup> At the 0.84 of row 34 (0.847 with an error of 0.005) the row loses 1.515 bits, 0.015 over its target of 1.5, which it meets only at the share printed in the table. Plain sampling tests the curves down to $`10^{-5}`$ only, and the error covers the draw of vectors. An error in *pass* moves the bits lost, and not the theorem.

**Lengths.** The pairs (lenA, lenB) in bytes are (1,632, 124), (1,632, 111), (1,711, 135) and (1,711, 135) at rows 33 to 36. At rows 41 to 49 lenA is 1,504, 1,504, 1,504, 1,597, 1,597, 1,523, 1,610, 1,610 and 1,610, and lenB is 110, 97, 90, 98, 99, 138, 109, 109 and 100.<sup>[computed](../code/calc/variants/rime_levers_integers.py)</sup>

**Vectors.** [levers.py](../code/rime-earned/reference/levers.py) gives in Python the functions of sections 2 to 6 and 8 that earned responses take from this file. [The vectors of earned responses](../code/rime-earned/vectors/parts.txt) pin Centre, Off, Rate, Places and Pick at the rows of [that specification](rime-earned.md#12-errors-sizes-and-vectors).

**Rows for tests.** Whole runs take rows for tests, which the theorem does not cover. Only a build for tests takes them, and (V1) refuses them elsewhere. Row $`128 + r`$ is row $`r`$ with nc = 1,024, and each count but the last is x + 3 isqrt(x) + 2 for x = count · 1,024 // nc of row $`r`$. Row $`176 + r`$ is the same, and its key generation puts 32 bytes of value 1 in place of rho as soon as the coins give it, so that [Glaze's file *reduced*](glaze-centred.md#9-test-vectors) fits its keys. Rows 253 to 255 do so too, are shortened in the same way to 256 samples, and have K = 3 and ns = 2. Row 255 is row 34 with $`T = 3`$ in the first file and row 42 in the second. Row 254 is row 255 with Qa = 60, Q = 6, B1 = 18 · 490 · 256 and B2 = 18 · 490 · bB. Row 253 is row 43 with Qa = 60 and Q = 6. Rows for tests of the two files bear these numbers too, and a build holds one form. In a Reset of a whole run one scored row decides all answers of Under, so a test of Reset takes matrices where each scored row in turn has the largest eigenvalue. Inputs for five such bounds stand in [heavy.py](reference/rime-capped/heavy.py), at terms = 48 for Gs[0], with values of bA and bB that no row of Table 3 has.
