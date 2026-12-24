# Rime under two counts for any signer set: specification

The integers, key generation, Load, counts and session steps of [Rime under two counts for any signer set](../ideas/test-split/rime-capped-any.md) are specified here. In this design any $`T`$ of the $`N`$ parties can sign, producing signatures that an unmodified ML-DSA-65 verifier accepts. At most $`T - 1`$ of the parties may be corrupt. Each party keeps two counts that never roll back. The rows cover 2 of 3, 3 of 5, 5 of 9 and 7 of 10. These definitions underlie the theorem in [proofs/rime-capped-any.md](../proofs/rime-capped-any.md) as well as the specifications [rime-capped-levers.md](rime-capped-levers.md) and [rime-earned.md](rime-earned.md). [A Python reference](reference/rime-capped-any) runs this specification, apart from storage, the guard of a run, the second copy of the signer set, constant time and erasure.

## 1. Overview

This file states only its changes to two other files. For samplers, filters, counts and the structure of a session, it defers to [the specification for a fixed set](rime-capped.md), referred to below as *the first file*. Key generation reuses the procedure of [the ramp's specification](rime-wider.md#6-key-generation). The key is a sum of short pieces, one per *holder set* of $`g = N - T + 1`$ parties. The *hidden piece* is the one that $`T - 1`$ corrupt parties lack. A signer tests its *rest*, which is a short combination of its pieces with *estimates* subtracted. An estimate is a noisy sum of pieces; all parties in a *group* derive the same one. The signer responds, under pairwise masks, with its *answering share*, a sum of whole pieces. All messages are routed through a coordinator, which is untrusted and holds none of the key's secrets.

| Step | Coordinator to party | Party to coordinator |
|-|-|-|
| Key generation | the ramp's eight rounds, with a sampled key check in round 8 | |
| 1, Commit | nothing | cm, cm', $`K`$ padded vectors (128 + $`K`$ lenA) |
| 2, Open | $`S`$, the pairs (cm, cm') of $`S`$, $`K`$ sums (8 + 128 $`T`$ + $`K`$ lenA) | sd (48) |
| 3, Refine | all sd, named bits, an offset for each named attempt (48 $`T`$ + $`\lceil K/8 \rceil`$ + 2 each) | keep bits, a padded vector for each kept attempt ($`\lceil K/8 \rceil`$ + lenB each) |
| 4, Reveal | live bits, a sum for each live attempt, length of ctx, ctx, msg (1 + $`\lceil K/8 \rceil`$ + lenB each, ctx, msg) | sd', a tag for each other signer (48 + 32 ($`T`$ − 1)) |
| 5, Sign | all sd', a tag from each other signer (48 $`T`$ + 32 ($`T`$ − 1)) | flags ($`\lceil K/8 \rceil`$) |
| 6, Respond | a list of attempts (2 each) | a masked response for each (3,200) |

**Table 1.** Messages and their lengths in bytes. Each request in a session begins with a *head* of 73 bytes. The head holds the step number (1), then gid at Commit and cm at the later steps (64), then a *cue* (8) that the coordinator draws. Each reply begins with an *echo* of 16 bytes. Head and echo are not in the table, which lists what comes after them. Steps 1 to 3 take place before the message is known, and step 1 is the only step that runs before the signer set is known. Step 6 may be repeated.

A failure of (C4) abandons one attempt. A message that fails (V2) is not accepted, as on the ramp. Any other failed check makes the party *abort*, meaning that it sends no further messages in that run or session, erases the state and closes its slots. Checks (V1) through (V5) and (V7) come from the ramp, while the first file defines (V11), (C0) through (C8) and (S1) through (S6). New here are checks (V8) through (V10), (C9), (S7) and (S8). This file modifies checks (V1), (V5), (V7), (C1), (S1) and (S2). In the other files, some of the new numbers refer to different tests. Section 10 lists each point at which this file departs from the proof.

## 2. Conventions

We use the conventions of [the first file's section 2](rime-capped.md#2-conventions). Each function that we take from that file calls the H given below where it would call its own. HW means the H defined in [the ramp's section 2](rime-wider.md#2-conventions), and "Sample on a stream" is taken from that section as well. A set of parties is encoded as 8 bytes, with bit $`i - 1`$ set for party $`i`$. A list for a set runs over its parties in ascending order.

```text
H(tag, parts, size = 64) = cSHAKE256(le(len(x), 8) || x for each part x, size bytes, empty name, "rime-capped-any/" || tag)
tags of H: those of the first file, and view2, view3, tag, mask, own, pair, check, row, mark, guard, mac, box, drawn
purposes of F: TOKEN = 15, CHECK = 16, TAGS = 17, MASKS = 18
```

## 3. Parameters

A row of Tables 2 to 5 supplies all values, and a party obtains none of them from a request. Integers defined in the first file mean the same here. The table lists the integers that are new or changed.

| Integers of a row | Value in the proof |
|-|-|
| X1, X2 | $`\sigma_b^2 = \mathrm{X}b/2^{20}`$ on *grid pieces*; both are 0 on *stock pieces*, where $`\sigma_b^2 = 20/3`$ and $`\gamma = 1`$ |
| gam; for each size k of groups, vk and w(k, 1), w(k, 2), ... | $`\gamma = \mathrm{gam}/2^8`$; $`v_k = \mathrm{vk}/2^8`$ and $`\mathsf{a}(k, k') = \mathrm{w}(k, k')/2^{12}`$, for $`1 \le k' \le \min(k, T)`$ |
| R1, R2 | $`\lceil 2^{20}m_0\sigma_b^2 \rceil`$, the variances of a rest, rounded up |
| a1, a2 | $`\vartheta_bm_0\sigma_b^2 = \mathrm{a}b/2^{16}`$ |
| lv, dl | levels $`\nu_z = \sqrt{(\mathrm{lv} + z\,\mathrm{dl})/2^{24}} + \nu_\delta`$, with $`\nu_\delta`$ from section 11 |
| odd, den | odd is the odd part of $`\mathrm{lcm}(1, \dots, \min(T, g))`$, and den = $`2^{12}`$ odd |

A row with f1 = f2 = 1,024 sets $`\upsilon = 0`$ and $`\eta = 0`$ and *keeps no ledger*. Any other rows have $`\eta = 1/4`$. A row that uses stock pieces has no groups and keeps no ledger, and its a1, a2 and nr are 0. The widths of integers require the first file's conditions, in which 50 Q < 2^31 constrains only rows with a ledger, and bB − bA > 2^13. The program of section 11 tests the full list. Rows 1 to 15 serve $`2^{20}`$, $`2^{24}`$ and $`2^{30}`$ signatures in turn, and rows 16 to 19 serve a short-life form, sized for $`2^{44}`$ attempts by each party.

**Table 2.** Sharings and pieces. The last column lists each group size k, followed by its vk and its weights w(k, 1), w(k, 2), ... A row with gam = 0 uses stock pieces.

```text
row T  N  gam        X1      X2        R1       R2 nb1 nb2 sizes
1   3  5  932 356990000 5859800 535992377  8798029  17  14 2: 1059, 1392 521
2   3  5  932  30939000 3298400  46452473  4952288  16  14 2: 1059, 1392 521
3   3  5  932  29183000 3204700  43815977  4811605  16  14 2: 1059, 1392 521
4   5  9 1486  44648000 3895900  82728521  7218735  16  14 2: 5678, 376 131; 3: 10699, 163 27 34; 4: 9309, 166 10 10 18
5   5  9 1486  29851000 3238400  55311079  6000449  16  14 2: 5678, 376 131; 3: 10699, 163 27 34; 4: 9309, 166 10 10 18
6   5  9 1486  28296000 3107300  52429812  5757533  16  14 2: 5678, 376 131; 3: 10699, 163 27 34; 4: 9309, 166 10 10 18
7   7 10 1286  43275000 3814400  80291425  7077149  16  14 1: 5141, 556; 2: 3872, 492 123; 3: 4996, 321 20 26
8   7 10 1286  29765000 3234900  55225286  6001958  16  14 1: 5141, 556; 2: 3872, 492 123; 3: 4996, 321 20 26
9   7 10 1286  28296000 3107300  52499738  5765212  16  14 1: 5141, 556; 2: 3872, 492 123; 3: 4996, 321 20 26
10  2  3    0         0       0   8738134  8738134  13  13
11  2  3    0         0       0   8738134  8738134  13  13
12  2  3    0         0       0   8738134  8738134  13  13
13  3  5    0         0       0  14757737 14757737  14  14
14  3  5    0         0       0  14757737 14757737  14  14
15  3  5    0         0       0  14757737 14757737  14  14
16  3  5  932  28296000 3107300  42484217  4665367  16  14 2: 1059, 1392 521
17  3  5    0         0       0  14757737 14757737  14  14
18  5  9 1486  28296000 3107300  52429812  5757533  16  14 2: 5678, 376 131; 3: 10699, 163 27 34; 4: 9309, 166 10 10 18
19  7 10 1286  28296000 3107300  52499738  5765212  16  14 1: 5141, 556; 2: 3872, 492 123; 3: 4996, 321 20 26
```

**Table 3.** Widths, grids and sessions.

```text
row  b1   bA    bB  L L' L''  m hA hB                   cA                  cB d0 cap    S0  K ns
1   263 2545 16829 16  4  38 40  7 10 11582319320848269312 8087724201479634944  4  37  8735  1  1
2   263 2545 16829 16  4  38 40  7 10 11582319320848269312 8087724201479634944  4  37  8735  1  1
3   249 2545 16829 16  4  38 40  7 10 11582319320848269312 8087770382018084864  4  37  8735  1  1
4   395 4756 24434 22  4  48 28  7 12 11515873024023920640 7276068512535805952  6  78 15942  2  2
5   375 4756 24434 22  4  48 28  7 12 11515873024023920640 7276068512535805952  6  78 15942  2  2
6   375 4756 21475 22  4  47 28  7 12 11515873024023920640 6937784691781992448  6  78 15942  3  2
7   501 5939 30065 24  4  55 34  7 11 11792798205797990400 7411781251881762816  6 140 31336  4  4
8   501 5939 26632 24  4  54 34  7 12 11792798205797990400 7089183970232958976  6 140 31336  6  4
9   477 5939 26632 24  4  54 34  7 12 11792798205797990400 7089184613665865728  6 140 31336 10  4
10  196 2443 13012 16  4  31 28  8 12 11350088501115420672 7269802236741025792  5  13  2410  1  1
11  196 2443 13012 16  4  31 28  8 12 11350088501115420672 7269802236741025792  5  13  2410  1  1
12  196 2443 13012 16  4  31 28  8 12 11350088501115420672 7269802236741025792  5  13  2410  1  1
13  263 2545 14660 16  4  37 40  7 11 11582319320848269312 7650111119828779008  4  37  8735  1  1
14  263 2545 14660 16  4  37 40  7 11 11582319320848269312 7650111119828779008  4  37  8735  1  1
15  263 2545 14660 16  4  37 34  7 11 11582319320848269312 7650111119828779008  4  38  8808  2  2
16  249 2545 16829 16  4  38 40  7 10 11582319320848269312 8087770382018084864  4  37  8735  1  1
17  263 2545 14660 16  4  37 34  7 11 11582319320848269312 7650111119828779008  4  38  8808  2  2
18  375 4756 21475 22  4  47 28  7 12 11515873024023920640 6937784691781992448  6  78 15942  4  4
19  477 5939 26632 24  4  54 34  7 12 11792798205797990400 7089184613665865728  6 140 31336 18  4
```

**Table 4.** The test and the counts of one party.

```text
row   f1   f2    lm             Qa             Q           B1            B2
1     93  564  8653        1752000       1129000  14240000000  269270000000
2    966  995 15070       37620000      18060000 226870000000 4245700000000
3   1024 1024 18100     2769000000    1160000000            0             0
4    671  843 16859        5064000       1183000  14927000000  408620000000
5   1001 1013 21688      113100000      19070000 239560000000 6483500000000
6   1024 1024 24559     9704000000    1252000000            0             0
7    692  861 19843       12520000       1238000  15635000000  567400000000
8   1004 1014 24472      340500000      20620000 259030000000 8815600000000
9   1024 1024 28339    34410000000    1343000000            0             0
10  1024 1024 13977        1756000       1102000            0             0
11  1024 1024 15885       29780000      17630000            0             0
12  1024 1024 18248     2049000000    1128000000            0             0
13  1024 1024 21708        3226000       1147000            0             0
14  1024 1024 24668       59100000      18350000            0             0
15  1024 1024 27265     5051000000    1214000000            0             0
16  1024 1024 23386 17592186044416 5844000000000            0             0
17  1024 1024 34854 17592186044416 3141000000000            0             0
18  1024 1024 29974 17592186044416 1510000000000            0             0
19  1024 1024 33997 17592186044416  371800000000            0             0
```

**Table 5.** Admission and the key check.

```text
row   chi   a1   a2      nr    fm  fe        nc    lv   dl counts
1   78200  253 2777 5058246 63344  33   1000000 16158  296 686000 546000 403000 274000 172000 99400 52700 25900 11800 4960 1960 732 263 95 34 13 5 3 1 1 0
2   48800 1478 3036 7111618 35083  40   1000000 36571  528 680000 541000 401000 274000 172000 98800 52100 25500 11600 4740 1860 684 245 84 29 11 5 2 1 1 0
3   47800 1453 3060 7118709 45429  41   1000000 37370  542 685000 546000 403000 276000 174000 100000 53400 26100 11900 5050 2000 747 262 90 32 12 5 2 1 1 0
4   33700 1317 3172 7341441 41970  37   1000000 54743  744 684000 543000 401000 272000 170000 98400 52100 25500 11600 4860 1950 747 273 95 34 13 5 3 1 1 0
5   26900 1485 3039 7309439 54621  35   1000000 68322  899 687000 547000 403000 273000 171000 98600 51900 25300 11300 4730 1870 711 258 90 31 12 5 2 1 1 0
6   31100 1703 3284 8044211 54658  38  10000000 65092  811 6830000 5460000 4020000 2740000 1710000 979000 512000 247000 111000 45600 17400 6250 2110 686 213 66 22 8 3 2 1 1 0
7   25100 1284 3198 7356393 60112  39   1000000 73637 1010 683000 545000 401000 273000 171000 98600 52100 25400 11400 4780 1870 683 239 84 29 11 4 2 1 1 0
8   21000 1556 2991 7336321 56533  34  10000000 87888 1102 7180000 5770000 4300000 2990000 1940000 1170000 648000 337000 166000 75200 31400 12900 4900 1780 617 206 70 25 9 4 2 1 1 0
9   23800 1660 3320 8063392 47811  40  30000000 85240 1077 21000000 16800000 12500000 8570000 5440000 3190000 1720000 860000 399000 172000 69300 26200 9310 3140 1010 316 99 33 12 5 2 1 1 0
10  32700    0    0       0 54293 142   1000000 37617  645 716000 575000 432000 300000 194000 118000 65900 34500 16900 7740 3360 1450 577 223 85 33 14 6 3 2 1 1 0
11  32700    0    0       0 54293 142   1000000 37617  645 716000 575000 432000 300000 194000 118000 65900 34500 16900 7740 3360 1450 577 223 85 33 14 6 3 2 1 1 0
12  32700    0    0       0 54293 142  10000000 37422  642 7140000 5740000 4310000 2990000 1930000 1170000 653000 340000 166000 75500 32500 13800 5340 1980 703 248 89 33 13 5 3 1 1 0
13  15700    0    0       0 50426 145   1000000 80819 1436 714000 574000 430000 301000 194000 116000 63400 32500 15500 7160 3190 1340 526 195 74 28 12 5 3 1 1 0
14  15700    0    0       0 50426 145   1000000 81455 1447 681000 542000 402000 273000 171000 98400 52700 25900 11800 4920 1960 727 262 93 33 12 5 2 1 1 0
15  16700    0    0       0 43007 144  10000000 75878 1343 7140000 5750000 4270000 2960000 1910000 1140000 627000 331000 162000 72100 31000 12400 4620 1640 581 205 73 27 11 5 2 1 1 0
16  49300 1453 3060 7140083 45151  41  10000000 36343  528 7140000 5750000 4290000 2970000 1910000 1140000 623000 319000 155000 71200 30700 12200 4620 1670 580 201 69 25 10 4 2 1 1 0
17  16700    0    0       0 43007 144 100000000 76900 1361 68200000 54400000 40100000 27300000 17000000 9740000 5120000 2490000 1110000 463000 179000 65100 22600 7320 2200 655 190 57 18 6 3 1 1 0
18  33900 1856 3580 8768586 65441  44  30000000 65092  811 21000000 16800000 12500000 8590000 5500000 3220000 1760000 876000 402000 172000 67400 24800 8760 2950 954 295 89 28 10 4 2 1 1 0
19  26000 1814 3627 8809696 61700  45  30000000 85240 1077 21000000 16800000 12500000 8570000 5440000 3190000 1720000 860000 399000 172000 69300 26200 9310 3140 1010 316 99 33 12 5 2 1 1 0
```

## 4. Pieces, rests and keys

The holder sets are all sets of $`g`$ parties. Each is written as a list of its parties from smallest to largest, and the holder sets are ordered lexicographically by these lists. (In the proof, a piece is indexed by the $`T - 1`$ parties outside its holder set.) Groups are all sets of k parties, ordered the same way, for each size k of the row. The sizes are taken from smallest to largest, and their lists are concatenated. The *place* of a holder set is its index in the order of holder sets, and the place of a group is its index in this combined list, counting from 0. Pieces and noises are integer vectors of 5 + 6 polynomials, each value equal to $`2^{10}`$ times its value in the proof.

```text
Piece(seed, salt, m), on the stream x = HW("piece", [seed, salt, le(m, 8)]):
      on grid pieces, Sample(gam X1 / 2^8, gam X2 / 2^8) on x;   on stock pieces, 2^10 (4 - Digits(the first room(9, 2816) bytes of x, 9, 2816))
Common(G)   = the seeds of the pieces whose holder sets contain G, joined in the order of their places
Noise(G, m) = Sample(vk X1 / 2^8, vk X2 / 2^8) on HW("noise", [HW("group-key", [G, Common(G)], 32), salt, le(m, 8)]), for G of size k at place m
kappa_i  = H("own", [gid, i, Common({i})], 32);      kappa_il = H("pair", [gid, min(i, l), max(i, l), Common({i, l})], 32)
Whole(p) = (p + 512) >> 10
```

Let p_U be the piece of the holder set U. The estimate of a group G is est_G = Noise(G, m) plus the sum of p_U over the holder sets containing G. For a set $`S`$ of $`T`$ parties and $`i \in S`$, Rest outputs exactly $`2^{10}`$ den times the rest, and Answer outputs the first part of the answering share.

```text
Rest(i, S)   = sum over U with i in U of (den / |U ∩ S|) p_U  -  odd * sum over G with i in G of w(|G|, |G ∩ S|) est_G
Answer(i, S) = sum of the first parts of Whole(p_U), over U whose least party in S is i
```

## 5. The test and the key check

We take Filters, Factor, Admit and Accept from [the first file's section 5](rime-capped.md#5-challenges-admission-and-the-test). Admit uses R1 and R2 wherever that section has X1 and X2. Let W be $`c`$ Rest(i, S) over the integers, with parts W1 and W2, and let b[p] equal bB on $`I`$ and bA at the remaining places. With these definitions the equation $`\theta = -e'/(2^{81}\mathrm{den}^2)`$ is exact.

```text
Energy(W) = f1^2 b1 |W1|^2 + f2^2 * sum over p of b[p] W2[p]^2
e' = 2^21 den (f1 b1 <y, W1> + f2 * sum over p of b[p] n[p] W2[p]) + Energy(W) + 2^65 lm den^2
e  = ceil(e' / den^2), which Accept reads
```

The key check treats all rests of a party together, with one sample for all of them. In line 2 the norm test uses the exact rests, whereas the bounds of that line and the sample use the rests rounded to the grid.

```text
KeyCheck(i):
1  for each S of T parties with i in S:   xh_S = Rest(i, S);   xt_S = (xh_S + den / 2) // den;   hits[S][z] = 0 for each level z
2  good = for each S,  -2^nb_b <= each coefficient of part b of xt_S < 2^nb_b,
                       and a1 (R2 - 1) |xh_S,1|^2 + a2 (R1 - 1) |xh_S,2|^2 <= nr (R1 - 1) (R2 - 1) den^2
3  label = H("check", [gid, i])
4  for s < nc:  b = F(kappa_i, CHECK, 3 s, label) || F(kappa_i, CHECK, 3 s + 1, label) || F(kappa_i, CHECK, 3 s + 2, label)
5      c and I from b, as in lines 4 and 5 of the first file's KeyCheck
6      if b runs out:  raise all hits;    else if c passes:  raise hits[S][z] wherever Energy(c xt_S) > 2^56 (lv + z dl)
7  return good, and hits[S][z] <= counts[z] for each S and z
```

The samples may be divided among cores. If they are, the party aborts unless all parts are marked with the label of this check and the parts, in rising order, cover each sample exactly once. The strings b may be observed, and steps may branch on them. Rests, good, energies and hits are secret, and only the result of line 7 may be observed.

## 6. Key generation and Load

**Description.** Enrolments are made as on the ramp, from a seed of 64 bytes. The *name* is a string of five bytes: the form (4, a value that no description of the ramp's crate has, although enrolments and the labels of key generation are shared with it), $`T`$, $`N`$, the row number and the *way* of keeping counts (0 for counts on disk, 1 for a clock). The digest of a row is H("row", [x]), where x is the concatenation of le(v mod $`2^{64}`$, 8) for v the row number, followed by the same encoding of each integer on the row's line after the column row, going through Tables 2 to 5 in order. So each size of group puts k, vk and its weights into x, in this order. A description is the name, the row's digest, a start date and an end date when the way is 1 (each 8 bytes, counted in seconds since 1970), and the $`N`$ enrolments. The enrolments are delimited by their lengths and by nothing more: whoever forms a description refuses one of another length or with a [blank](definitions.md#blank-keys) key, and a party's number is given by the place of its keys in the description, not by their place in any other list ([Rime](rime.md) gives the price).

**Key generation** is reused from [the ramp](rime-wider.md#6-key-generation), together with its labels, entries, views and signatures, and with the Piece of section 4 and no fraction. H is HW within that key generation, but in the steps below H is the H of section 2. For this file, did = HW("description", [description]), the signature of round r is computed with rnd = Draw("sig", r, 32), contributions are sent without a pad, and the steps listed below are changed.

```text
step 1    (V1) The name has the form 4, a row of this file with this T and N, and the way 0 or 1, and the digest is that of the row.
          If the way is 1: start < end <= start + 2^32, and a clock that is never ahead reads at least start and at most end.
          The tests on enrolments are the ramp's, and i is the place of the own enrolment. The 32 fresh bytes of the run are not zero.
step 14   sigma = the sum of Whole(Piece(seed_U, salt, m)) over the pieces that i deals;   abort if a draw fails
step 15   img = the image of sigma, mod q
step 16   for each j other than i:  mk = HW("keygen-mask", [r_ij, salt], 15360), read as 1,536 values of 10 bytes;
          add them to img mod q if i < j, and subtract them if i > j
step 17   opening = pack_q(img) || Draw("commit-fresh", 0, 32);   body = HW("contribution", [did, view_4, i, opening])
step 19   (V2);   body = opening
step 20   (V2);   (V5) each opening has the digest that its party sent in round 5, and its image has entries below q
step 21   t = the sum of all img, mod q;   (t1, t0) = Power2Round(t)
step 22   record = name || digest of the row || pkEncode(rho, t1) || pack(4096 - t0, 13) || salt || did || HW("opening", [opening_j]) for each j
          gid and kid as in the ramp.  Draw all held pieces and the noises of all own groups;   abort if a draw fails
          (V7) KeyCheck(i)
step 23   mac = H("mac", [seed, i, did, gid, view_1, Common({i})]);   box = (Common({i}) xor H("box", [seed, mac], its length)) || mac
          drawn = H("drawn", [seed, i, gid, x]), where x joins le(v mod 2^32, 4) for the coefficients
          of all held pieces and then of all own noises, each list in the order of places
          Write the description, store = record || view_1 || box || drawn and, on disk, the counts at zero (section 7).
          Then send the entry, whose body is empty and whose signature certifies kid.  The run ends here.
each round r   (S8) Before the entry of round r leaves, and in round 8 before anything is written:  in one act, abort if
          H("mark", [the first 64 bytes of the own body of round 1, le(r, 1)]) stands on disk, and else write it there for good.
each round r   Once its entry is formed, and in round 8 before the draws of step 22, keep in memory guard = H("guard", [seed, i, r,
          the 64 bytes of (S8), did, the last view, view_1, view_4, salt, rho, the row, run, the holder sets, the places of the held pieces,
          the keys of pairs, the seeds], 32), in a layout of the build's own.
          Before a reply or the tallies of the key check are read, abort unless guard comes out again. This names nobody.
```

(V1) tests the end date only at the start of a run, on a clock that may be behind. A run can therefore pass (V1) and end after this date, or too near it for the slots of a session, and its key then never signs.

ExpandA may fail when its stream is capped, in which case the step aborts. The coordinator gathers the $`N`$ signatures of round 8 and distributes them to all parties. A reply that fails (V2) names nobody and leaves the run unchanged, as on the ramp. Like the ramp's coordinator, this one tests lengths, signatures and (V5), and it also tests (V4). An entry that fails the length test or the signature test names nobody and has no effect, since such an entry may be a late one from another round or run, and since (V3), (V7), a mark or a failed draw silences an honest party. A signed entry that fails (V4) or (V5) names its sender, or the lowest-numbered sender if several fail, and the name is no evidence for others. Since entries of round 1 are signed under did only, a late one from another run passes these tests and can stall the run. CheckRecord also comes from the ramp and is applied to the description, the record, view_1 and these signatures. Beyond the ramp's checks, it tests the record's length, that the record begins with the name and the digest of the row that the description holds, and the description in the way (V1) does, but without the parts about the party's own enrolment, the clock and the fresh bytes. A party takes up a key only through Load, and this applies equally to the process that ran key generation.

```text
Load(seed, description, store, signatures):
1  (V8) (V1) holds but for the clock and the fresh bytes, store has its length, and CheckRecord passes
2  (V9) With the last 64 bytes of box as mac, the seeds that box hides give this mac
3  draw all held pieces and the noises of all own groups, and abort if a draw fails
4  (V10) These draws give drawn.   Derive kappa_i and each kappa_il
```

Load runs no key check: only a run that passed (V7) produces a box, and (V10) holds each Load to the draws that (V7) examined. After its first Load, a party keeps the $`N`$ signatures next to its store.

## 7. Counts

Counts, slots, the ledger, both ways of keeping them and the rules (S1) to (S6) are defined in [the first file's section 7](rime-capped.md#7-counts), and they apply here with Load for Recover and the salt for sid. On a row that keeps no ledger, Holds is always true, and Charge, Fold and Reset do nothing. The layout of the head is unchanged. A load on such a row tests lengths, gid, party, both digests, att ≤ Qa and res ≤ Q. It further tests that the head's mark, top and sums U are 0, that no pair is pending and that the matrices are empty.

- (S7) A process loads a key once. After that Load has returned, it loads its counts once on disk, or makes them once by a clock. Step 23 only writes counts, and keeps none in memory.

- (S8) takes the place of the condition in (S1) during key generation and holds in both ways. A run repeated on the same fresh bytes, or a copy of a run, could reach the same pieces under the same gid or another one, or could let corrupt parties plant a key. (S8) stops it at the first round that its twin has passed on the same disk, so only one of the two goes on past each round. A copy made after a mark has been written holds the same entry, and in round 8 it holds the same store and counts under the same gid. The body of round 1 begins with a commitment that reads $`i`$, so different parties get different marks.

  (S8) cannot see three kinds of twin: a twin on another disk, a twin whose marks were lost, and a copy made after the mark of round 8, which could write counts at zero again once the true counts are lost. A run is therefore never copied or resumed. If all honest runs have such twins, made before they take the reply to round 5, a single corrupt party can plant a key: it reads the openings of the first runs in round 7, and in the twins it commits to a contribution that cancels them, so that all parties certify a key that it alone holds. One honest run with no twin stops this at the echo of round 6, as [on the ramp](rime-wider.md#9-limits).

## 8. A session

Low, High, Offset, Places, Challenge, Nonce and Finer are as defined in the first file, where S_j is a sum and not a set. All sums and lists over $`l`$ run over the signer set $`S`$. States, (V11) and (C0) are as in that file, so (C0) tests that the step given in the head names the one the state is waiting for. The argument lists below omit the number of the step and the cue.

```text
Tag(i, l, vw'') = F(kappa_il, TAGS, 0, H("tag", [vw'', i, l]))[0..32], from i to l
Mask(i, l, lb)  = the first 3,200 bytes of F(kappa_il, MASKS, 0, lb) || ... || F(kappa_il, MASKS, 23, lb), read as pack reads 1,280 values of 20 bits

Commit:   0 to 2  as in the first file

Open(cm, S, list, sums):
          3  (C1) S is the set that the caller names, it has T parties among 1 to N, i among them,
             and the list has (cm, cm') at the place of i.
          4  (C2) as in the first file
          5  att = att + K;   open the slots 0 to ns - 1 under cm;   vw = H("view", [gid, S, list, sums as sent]);   send sd

Refine(cm, sd_l for l in S, named, e_j for named j):
          6 to 8  as in the first file;   vw' = H("view2", [vw, all sd_l, named, all e_j]), each as sent

Reveal(cm, live, S'_j for live j, ctx, msg):
          9  (C5), (C6) as in the first file; the test on gid may come before (C0)
         10  mu as in the first file;   vw'' = H("view3", [vw', mu, live, all S'_j]), each as sent;   send sd' and Tag(i, l, vw'') for each other l in S

Sign(cm, sd'_l for l in S, tag_l for each other l in S):
         11  (C7) as in the first file.   (C9) tag_l = Tag(l, i, vw'') for each other l in S.
         12  flag_j = j is live, c of Challenge(j) passes, Admit(I_j, c) and Accept(e, Bytes(tk, COIN, j, 0, 0, 12)), for e on Rest(i, S);   send the flags

Respond(cm, j_1 < j_2 < ...):
         13, 14  (C8) and the one act, as in the first file
         15  lb_j = H("mask", [vw'', j, ctilde_j, c_j as 256 bytes with 255 for -1])
             z_j = y_j + c_j Answer(i, S) + sum of Mask(i, l, lb_j) over l > i in S - the same sum over l < i
             send pack(z_j, 20) for each entry of the list, if at each entry party i and the T - 1 parties whose masks were added
             make up both copies of S;   else abort with no response

Refine, Reveal, Sign, Respond:  after the tests of (C0) on key, party, step, cm and slots, and before those on lengths, S in the state
             equals a second copy, which Open forms, and has T parties among 1 to N, i among them

Expire:   erase the state, and close its open slots

each reply starts with H("echo", [request], 16)
```

In the three views, each of list, sums, all sd_l, all e_j and all S'_j is one part: the concatenated bytes as sent, or an empty part if there are none. No row has more than four slots, so a state gives at most four responses. Masks do not protect a party whose fresh bytes repeat: its co-signers know their masks, so two responses on one nonce give away its answering share.

**The coordinator** picks $`T`$ parties that have committed and, up to Reveal, acts as in the first file. It draws the cue of a request only once it has the replies that the request reads, separately for each party. Our cue is H("fresh", [seed, le(n, 2), le(a, 2)], 8), where n counts the rounds of requests that the session has sent and a is the place of the party among all $`N`$ at Commit and in $`S`$ afterwards, both counted from 0. The seed has 32 fresh bytes that are not all zero, is kept secret and serves one session. The coordinator hands each signer the tags meant for it. For an attempt that all signers have flagged, it sums the responses modulo $`2^{20}`$, takes $`2^{20}`$ off each sum of $`2^{19}`$ or more, adds $`\mathbf{u}`$ and runs [Rime's Combine](rime.md#7-from-commitments-to-a-challenge). It gives out a signature only after ML-DSA.Verify has accepted it, and asks on another slot if verification fails. It tests lengths, encodings, the openings of (C3) and (C7), and that bits are set only on attempts in play. So at a signer a seed that fails (C3) or (C7) names the coordinator and no other party. A reply whose echo is not that of the last request to this signer names nobody. Such a reply may be late, repeated or meant for another signer, and a lying signer can send one just as it can stay silent. Anyone can compute an echo, so the place of a reply comes from the authenticated link it arrives on, which carries the replies of this signer alone. If a reply carries a true echo but fails one of the tests, its sender has departed from this file, unless two different requests to that signer share an echo. Among $`n`$ requests the chance of this is near $`n^2 2^{-129}`$, and a search takes about $`2^{128}/n`$ hashes, or $`2^{64}`$ if the seed is known.<sup>sketch</sup> The name is no evidence for others. An empty reply names nobody, since an invalid tag, a spent count or a refused approval also stops an honest signer. The coordinator can test neither a tag nor a response, and the first file's test of a single response has no counterpart here.

## 9. What the caller must ensure

The caller is bound by the duties that [the first file's section 10](rime-capped.md#10-what-the-caller-must-ensure) sets out for fresh bytes, single use of states, stored replies, replies at the coordinator, approvals (which name gid), counts and clocks (with the origin and unit of elapsed in [(S4)](rime-capped.md#7-counts)), and by those that [the ramp's section 8](rime-wider.md#8-what-the-caller-must-ensure) sets out for descriptions, seeds and runs of key generation. This section adds the duties and limits particular to this file.

### Key generation and guard

- A host keeps a run that comes back from (V2). It drops each run that has not ended by a deadline that it set before the run, and that deadline must leave time for its own key check.
- The coordinator drops an entry that lacks its length or its signature, and waits on. In round 1 these tests do not tell runs apart, so the transport delivers to the coordinator only the entries of its own run.
- Each run whose coins open counts in the proof's $`Q_g`$, also a run that the coordinator drops, and each doubling of $`Q_g`$ costs a bit. The host counts the runs on a description, over all restarts, and bounds them.
- Several runs on one description can give several keys, and Load takes any of them. The group publishes the gid that it uses, and each party notes it for a description only if it equals the gid that Load gave under this description. An approval is given for one description and takes gid from this note, never from the group ([where the name in an approval comes from](../proofs/second-committees-rime-nunatak.md#7-where-the-name-in-an-approval-comes-from)).
- A false opening spoils the key or leaves its sender a veto, and names nobody ([the ramp's section 9](rime-wider.md#9-limits)). The limits there on stalled and failed runs hold too: the coordinator drops a badly signed entry, and a late entry stalls a run only in round 1 (section 6).
- Guard catches a lasting fault in the values that it reads while a run waits. It catches none in the opening, a kept entry, the description, the record, kid, gid or drawn. A single fault in the opening or in a kept entry, also at the coordinator, therefore gets its honest sender named, and so does a fault in run inside a step after the coin is committed and before it leaves. A fault in view_4, at the coordinator or inside a step, also gets an honest party named.
- A fault in the record, gid, drawn or the copy of did that mac reads during the check lets the certification leave with a store that does not load. A fault in the way, in any round, lets it leave with no counts.
- A fault that strikes a value of guard before the first guard, or after its test and before the next guard, goes under that guard. One flipped bit in the holder sets or the places can then drop a piece from the image with all tests passed, so that $`T - 1`$ cheaters hold the whole key.
- A fault that turns run to zero in round 1 before the draws names nobody and makes the dealt seeds public. Dealt seeds that a fault under a guard turns to zero, before round 2 seals them, pass all rounds, the check and Load. Their pieces are then public, and so is each noise and key that reads these seeds alone (at party 1, all that it holds). The $`T - 1`$ parties outside the holder set of such a piece then hold the whole key, and at party 1 any $`T - 1`$ others do.
- Nothing tests guard at a mark or as an entry leaves. A fault in the 64 bytes, in r, or in a mark that the run holds in memory can therefore take one entry past (S8). A fault in the 64 bytes that goes under a guard takes all later entries past it, and in twins of all honest runs it lets a key be planted on their own disks.

### The key check

- No guard reads the vectors under the key check, their number, the verdict on their ranges and norms, their copy of the row, the tables of the filters or the hits. A fault in any of these can shorten, loosen or skip the check, and so can a fault in the row between a test of guard and the next guard.

### Sessions

- Steps 1 to 3 need no approval of a message. Step 2 spends a count and holds slots.
- The caller names $`S`$ to step 2. A host that takes any set reads it from the 8 bytes after the head.
- The host reads the step and gid or cm from a head. It looks for a stored reply, filed by requester, gid, party, step and bytes. If it finds none, it runs Commit or hands the request only to a state that waits for this step, since a state that takes a request of another step is used up.
- The host bounds the number of states and expires sessions that stand still, since a row with no ledger has no budget that bounds them.
- It holds a request for step 2 or 6 back until the write before it has ended (S3). A step that runs earlier aborts, so anyone who may send Open could otherwise end the approved sessions of others.
- The transport authenticates coordinators, each for the keys that it may name, and rations Commit and Open.
- The coordinator's host drops each reply whose echo is not the one awaited, and waits on. It ends the session after a set time, since an empty reply has no echo either.
- A false tag, flag or response that passes the coordinator's tests names nobody, and a false response costs each honest signer a response. A corrupt signer or coordinator can thus spend the counts of all parties that sign with it, and $`g`$ spent parties end the key. After a failed session a coordinator should try another set, and the host may ration the sessions of a set that fails often. This does not bind a lying coordinator: it can ask for any set that the host takes and make up the pairs of the other signers, since nothing tests them before (C9), and in the same way it can make a set of honest parties fail often at a host that counts failures over all coordinators, and so get this set rationed.
- Of a state, the steps after Open test the set alone, and a failure names nobody. A fault in the party's own sd or sd' can get an honest signer named, as can one in the pairs that the coordinator keeps, and one in the pairs that the party keeps lays the blame on the coordinator. A fault in one copy behind the first test of a step can get an honest party named, also at the coordinator, let flags leave on another rest, or stop the process.
- Where the test on the masks fails, the counts stay charged in memory, and the next write carries them.
- No step tests the pair keys of signing, the matrix of ExpandA or a response for faults. After Load, no step tests pieces, noises, the lists of sets, the row or the counts in memory. A lasting fault in a list can change Rest while signatures still verify. No test sees a passing fault in the set that Rest or Answer reads, or a fault that skips a mask.
- One fault that skips a nonce gives the co-signers the answering share in one response. The co-signers take off their masks and hold $`c_j`$ times the share modulo $`2^{20}`$. This product lies far under $`2^{19}`$ in each entry, so they hold it on the integers, and $`\mathbb{Z}[X]/(X^{256} + 1)`$ has no zero divisors, so it fixes the share.<sup>sketch</sup>
- A fault that puts another party of the group in the place of a co-signer passes in three cases: if it strikes both copies of the set alike, if it strikes the place at which a pair key is read, or if it strikes the list of the tags. It can then get an honest party named, let a false tag pass (C9), mask a response with the key of the wrong pair, or let two masks cancel. One flipped bit in the place can be enough. The test of step 15 reads the numbers of the parties and not the key, and the label of a mask names no pair. So at $`T = 3`$ a middle signer that reads one pair key twice adds one mask and takes it off again, and its response leaves with no mask.<sup>sketch</sup>

### Storage and restarts

- The description, the store and the counts at zero reach the disk before the entry of round 8 leaves. Store and counts are named by gid and party.
- The store and the counts at zero replace nothing. The store and the head each take their name, whole, by one step that fails if the name already exists. If that step fails, the run ends with no entry and removes neither string. A test of the name followed later by a rename would let a copy of the run put counts at zero over those in use, and a removal could take the store from a copy that goes on.
- Each party keeps its own list of the digests of (S8) among its signer's records. Nobody else writes counts, or writes or removes these digests.
- A run is never copied or resumed (section 7).
- The theorem takes the store as secret and unaltered, and box and mac are a second guard. Nobody else holds a party's box, so a party that loses its store drops out. On disk, a seed and a store restore the pieces, and not the right to sign.
- A party also drops out if it loses its counts, or if it restarts by a clock after the end date. The others go on while $`T`$ remain.

### Constant time and secrecy

- These run in constant time, beside the steps that the first file lists: Piece, Noise, Whole, Rest, Answer, W, e', e, tags and their comparison, masks, the box, drawn, guard and its comparison, the comparisons of (V9) and (V10), and lines 1, 2, 6 and 7 of the key check. A failed draw of a piece or a noise may show, and so may the bytes that Digits refuses.
- The values that the first file keeps secret stay secret for the same times, and W and e' go with E and e.
  - Seeds, noise keys, pieces, noises, estimates, rests, answering shares, all keys of F, guard, masks and a response without its masks stay secret for ever.
  - A tag is secret until its sender sends it.
  - An entry of key generation is secret until its mark is written, and it is erased if its mark stood. This rule binds its bytes alone, and the time that signing takes may show, before the mark is written, the body and [the trace](../proofs/signer-tries.md#1-what-time-shows) of the ML-DSA-87 signer, which tests hints after the low bits. [The bound with traces in view](../proofs/signer-tries.md#4-in-the-proof-of-a-design) counts body and signature as shown from the call of this signer on, so a run calls it only once the reply and, in round 8, the key check have passed. On new bytes and with no clone no mark stands, and the theorem bears this count [as for earned responses](../proofs/rime-earned-premises.md#departures-of-the-specifications). (S8) bears it too, for twins on one disk. A run signs round r + 1 only past the mark of round r, so each certification holds the one view of round 5 on which all honest parties passed the mark of round 6, each before its opening showed.<sup>sketch</sup> The body of round 1, a commitment and ciphertexts, needs neither rule, since it reads no message and a twin has the same body.
  - Only one verdict on all tags shows.

### Errors and approvals

- An error in any of the following need not show: Piece, Noise, Whole, Rest, Answer, the key check, Nonce, Finer, the filters, e', e, Admit, Accept, a view, Tag, Mask, the ledger, an input of a hash or of F, a numbered check or a row. Signatures can still verify, and only the coordinator sees one that does not.
  - An implementation must meet all vectors that section 11 names, with the first file's thresholds of Accept, and those of whole runs in its build for tests. It must also test that its checks refuse false messages. Both duties hold again after each update, since (V10) tests only the draws.
  - All parties must derive the same values from the same seeds and views. No step tests that the parties of a group draw one noise, and a second noise on the hidden piece narrows it past $`\hat\sigma`$.
- No step uses an approval up.
  - One approval that the host keeps can serve several sessions, and each session can give as many signatures as it has slots.
  - Hosts that drop an approval after one session do not hold a message to one session, even if all do so. Beside $`T - 1`$ corrupt parties, each honest party that approved can serve a session of its own.
  - Whoever approves files the approval ahead, with gid, ctx and msg. A host that fills in gid from the signer or the request voids this part of (C6).
  - An approval names no signer set. An application that approves a message for one set alone compares this set with the $`S`$ of the state before Reveal.

## 10. Beside the proof

The table lists each place where this file departs from the proof, and why the theorem still holds.

| The proof | This file | Why the theorem holds |
|-|-|-|
| the draws, the check, the keys of the order and the rates of its first file | the forms in [the first file's section 11](rime-capped.md#11-beside-the-proof) | [section 6 of the proof](../proofs/rime-capped-any.md#differences-from-the-fixed-signer-set) reads these changes for this form |
| weights in steps of $`2^{-16}`$ | steps of $`2^{-12}`$ | steps of $`2^{-12}`$ are also steps of $`2^{-16}`$ |
| the check reads $`\nu`$ on a rest | it reads the rest rounded to the grid, and the levels $`\nu_z`$ lie higher by $`\nu_\delta`$ | $`\nu`$ obeys the triangle inequality, so each pair with $`\nu \gt \nu_z`$ is a hit |
| $`\Omega`$ and the test of norms at the exact $`m_0\sigma_b^2`$ | Admit reads R1 and R2, and the test reads R1 − 1 and R2 − 1 | a1 and a2 fix $`\vartheta_bm_0\sigma_b^2`$ exactly, the product in Admit only falls ([Lemma W2](../proofs/rime-earned-premises.md#means-over-keys)), and the test only refuses more |
| the test reads $`\theta`$ | it reads $`e`$, which is rounded up | $`e \le 0`$ just if $`\theta \ge 0`$, and the chance falls by under $`2^{-81}`$ |
| $`n_s = K`$ at $`\upsilon = 0`$, and four responses at most | at most four slots | a further refusal, which reads only public values |
| requests and replies hold the values of a step | also a step byte, gid at Commit, a cue and an echo | the echo is a public function of the request under a label of its own, only the echo and the search for a stored reply read the cue, and the refusals read public values |
| a signer takes the set $`S`$ that the request names | it refuses a set other than the one that its caller names | a further refusal, which reads only public values |
| the coordinator of key generation is the ramp's, which tests lengths, signatures and (V5), and the coordinator names no cheater in a session | it also tests (V4), and it names the sender of a signed entry that fails (V4) or (V5) and of a reply with a true echo that fails a test | the theorem does not read the coordinator |
| no test of a run in memory | guard, before a reply or the tallies are read | a further refusal, which needs a fault; guard never leaves the process and passes on unchanged memory |
| no test of a state | the steps after Open test its set, and Respond the parties of its masks | further refusals, which need a fault, since the set passed (C1) and Open wrote both copies |
| a process takes up a key by storing or by loading | only by Load, which tests all certifications each time | one of the two ways |
| as on the ramp, rnd hashes the signed digest, and the 32 bytes of round 5 hash view_4 | rnd reads the number of the round, and these bytes read no view | a run signs once in each round and draws these bytes once, and [only the proof for copies](../proofs/rime-wider.md#42-key-generation-in-steps) needs the digest and the view |
| on disk, a run ends before its store if an earlier run with its entry of round 1 wrote counts | in both ways, it ends before each entry that an earlier run with this body of round 1 has sent | further refusals, which need repeated fresh bytes or a copied run |
| a load tests the mac | it also tests a digest of the draws, keyed by the seed | the model hides the store, and honest draws repeat |
| $`(e_j)_j`$, with *none* as a value | the named bits and the offsets as sent | they fix this list |
| masks on $`(\mathit{vw}'', j, \tilde{c}_j)`$ | the label also holds $`c_j`$ | $`\tilde{c}_j`$ fixes $`c_j`$ |
| bounds on the coefficients of a rest | on those of the rounded rest | they serve only the widths of integers ([Theorem W6, last case](../proofs/rime-earned-premises.md#a-rounded-rest)) |
| ExpandA and SampleInBall end | both read capped streams | a short stream is public, and the step only refuses |
| round 1 tests that the start has passed | also that this clock has not passed the end, that the end lies at most $`2^{32}`$ seconds after the start, and that the fresh bytes are not zero | further refusals; the first two read only public values, and an honest run meets the third with a chance of $`2^{-256}`$ |
| amounts accrue from the moment of taking up | from the making of the counts, which lies within the dates, and not beyond late − start or late − made | the amounts are lower |
| names of stored matrices, with no inputs given | the name reads gid and $`i`$, as in the first file | only the abort at collisions reads it, and a load takes other matrices under it only at a collision of 64-byte digests, inside the $`Q_h^2 2^{-513}`$ of the ramp's Game 1 |
| stock pieces | digits modulo 9 by rejection, whose refused bytes may show | they are uniform unless the bytes run out, and the refused bytes do not depend on them |

## 11. Errors, sizes and vectors

The program [rime_capped_any_integers.py](../code/calc/variants/rime_capped_any_integers.py) tests each row against the conditions of the theorem and of this section. The bounds of [the first file's section 12](rime-capped.md#12-errors-sizes-and-vectors) on Accept, Factor and Admit, and its formulas for Exp and Round, are proved for any row in range. Its figures for Exp, Round, an attempt and short strings are computed at its own rows, and the program computes them again at these rows.

**Rounded rests.** Each coefficient of xt lies within 1/2 of xh / den. A challenge that passes has 49 terms and $`\lvert c(\zeta)\rvert^2 \le 490`$ at each root. So the error adds at most $`\nu_\delta`$ to $`\nu`$, where

```math
2^{82}\nu_\delta^2 = 490 \cdot 1280 \mathrm{f1}^2 \mathrm{b1} + \mathrm{f2}^2\big(490 \cdot 1536 \mathrm{bA} + \min(490 \cdot 1536, 49^2 \cdot 6m)(\mathrm{bB} - \mathrm{bA})\big) .
```

**At these rows.** The bound on one value of Round lies under $`2^{-86.2}`$ on the coarse grids and under $`2^{-87.1}`$ on the fine ones. One value of First, of a piece or of a noise has at most $`2^{-92.7}`$. So 1,024 draws and one refinement sum to under $`2^{-65}`$, where the proof allows $`2^{-59}`$. Accept lies under $`e^\theta`$ by at most $`2^{-71}`$. On sampled pairs, the logarithm of the product in Admit lies 0.004 to 0.006 under its value at the exact variances. Digits runs out with chance under $`2^{-120}`$, and some sample of a key check runs out with chance under $`2^{-60}`$. The exponent e' stays under $`2^{126}`$ in size, and a rounded rest stays under $`2^{29}`$ before its test.<sup>proof; [computed](../code/calc/variants/rime_capped_any_integers.py)</sup>

| Row | $`T`$ of $`N`$, cap | $`\sigma`$ | $`\upsilon`$ | $`\hat\sigma`$ | $`M`$ | $`\log_2 Q`$, $`Q_a`$ | all pass | bits lost; flip | lenA, lenB |
|-|-|-|-|-|-|-|-|-|-|
| 1 | 3 of 5, $`2^{20}`$ | 18.45, 2.364 | 0.909, 0.449 | 5.28, 1.748 | 1.141 | 20.11, 20.74 | 0.92 | 1.5; 3.0 | 1,536; 158 |
| 2 | 3 of 5, $`2^{24}`$ | 5.43, 1.774 | 0.057, 0.028 | 5.28, 1.748 | 1.259 | 24.11, 25.16 | 0.91 | 1.5; 2.3 | 1,536; 158 |
| 3 | 3 of 5, $`2^{30}`$ | 5.28, 1.748 | 0 | 5.28, 1.748 | 1.318 | 30.11, 31.37 | 0.92 | 1.5; 2.1 | 1,536; 158 |
| 4 | 5 of 9, $`2^{20}`$ | 6.53, 1.928 | 0.345, 0.177 | 5.28, 1.748 | 1.293 | 20.17, 22.27 | 0.95 | 1.5; 2.1 | 1,625; 118 |
| 5 | 5 of 9, $`2^{24}`$ | 5.34, 1.757 | 0.022, 0.011 | 5.28, 1.748 | 1.392 | 24.18, 26.75 | 0.92 | 1.5; 1.8 | 1,625; 118 |
| 6 | 5 of 9, $`2^{30}`$ | 5.19, 1.721 | 0 | 5.19, 1.721 | 1.455 | 30.22, 33.18 | 0.91 | 1.0; 1.7 | 1,625; 117 |
| 7 | 7 of 10, $`2^{20}`$ | 6.42, 1.907 | 0.324, 0.159 | 5.28, 1.748 | 1.354 | 20.24, 23.58 | 0.94 | 1.5; 1.9 | 1,652; 148 |
| 8 | 7 of 10, $`2^{24}`$ | 5.33, 1.756 | 0.020, 0.010 | 5.28, 1.748 | 1.453 | 24.30, 28.34 | 0.95 | 1.5; 1.7 | 1,652; 148 |
| 9 | 7 of 10, $`2^{30}`$ | 5.19, 1.721 | 0 | 5.19, 1.721 | 1.541 | 30.32, 35.00 | 0.94 | 1.0; 1.5 | 1,652; 148 |
| 10 | 2 of 3, $`2^{20}`$ | stock | 0 | stock | 1.238 | 20.07, 20.74 | 0.97 | 0.7; 2.4 | 1,536; 105 |
| 11 | 2 of 3, $`2^{24}`$ | stock | 0 | stock | 1.274 | 24.07, 24.83 | 0.97 | 0.7; 2.2 | 1,536; 105 |
| 12 | 2 of 3, $`2^{30}`$ | stock | 0 | stock | 1.321 | 30.07, 30.93 | 0.95 | 0.7; 2.0 | 1,536; 105 |
| 13 | 3 of 5, $`2^{20}`$ | stock | 0 | stock | 1.393 | 20.13, 21.62 | 0.97 | 0.7; 1.8 | 1,536; 157 |
| 14 | 3 of 5, $`2^{24}`$ | stock | 0 | stock | 1.457 | 24.13, 25.82 | 0.97 | 0.7; 1.7 | 1,536; 157 |
| 15 | 3 of 5, $`2^{30}`$ | stock | 0 | stock | 1.516 | 30.18, 32.23 | 0.97 | 0.7; 1.6 | 1,536; 134 |
| 16 | 3 of 5, $`2^{44}`$ attempts | 5.19, 1.721 | 0 | 5.19, 1.721 | 1.429 | 42.41, 44.00 | 0.95 | 1.0; 1.7 | 1,536; 158 |
| 17 | 3 of 5, $`2^{44}`$ attempts | stock | 0 | stock | 1.702 | 41.51, 44.00 | 0.98 | 0.7; 1.3 | 1,536; 134 |
| 18 | 5 of 9, $`2^{44}`$ attempts | 5.19, 1.721 | 0 | 5.19, 1.721 | 1.580 | 40.46, 44.00 | 0.93 | 1.0; 1.4 | 1,625; 117 |
| 19 | 7 of 10, $`2^{44}`$ attempts | 5.19, 1.721 | 0 | 5.19, 1.721 | 1.680 | 38.44, 44.00 | 0.94 | 1.0; 1.3 | 1,652; 148 |

**Table 6.** The rows in the terms of the proof, for a cap that one set may use up alone.<sup>[computed](../code/calc/variants/rime_capped_any_integers.py)</sup> Each row has $`Jp_{\rm ok} \le 4`$, $`\epsilon_1 \lt 2^{-3400}`$, $`\epsilon_{\rm n} \lt 2^{-80}`$, $`\varepsilon_{\rm good} + \varepsilon_Z \lt 2^{-124}`$ and $`\Lambda_{\rm s} \lt 2^{-12}`$, and on grid pieces $`\hat\sigma`$ lies on the line of the proof's section 5. The flip is the further cost in bits of the released win.

*All pass* is a lower estimate of the chance that all rests of all parties pass the check, and bits lost are read at this value. It is a union bound over the rests, joining the exact distribution of a weighted norm to tails from multilevel splitting, which draws directions under the tilt of the norm where the counts bind. On 920 vectors from fixed seeds for each of 12 groups of rows with equal weights, the estimate less one error, rounded down, is the column at 14 rows, 0.96 at row 16, and 0.94, 0.91, 0.90 and 0.93 at rows 4 to 7, which there pass their targets by 0.01 to 0.02 bit. Plain sampling tests these curves down to $`10^{-5}`$ and no further; no run of the whole check tests the estimate.<sup>[estimated](../code/calc/variants/rime_capped_any_pass.py)</sup> Bits lost count only new runs after failed checks. They depend on rates of hints simulated in 400 or 750 trials per shape, with errors of 0.002 to 0.007.<sup>[measured](../code/calc/variants/rime_capped_any_rates.py)</sup> An error in all pass or in these rates moves bits lost and not the theorem.

| Row | $`Jp_{\rm ok}`$ | $`\Omega_0`$ | mean $`\nu`$; $`10^5\nu_\delta`$; $`\nu_Z`$ | $`\ell_{\rm c}`$ | $`a`$, $`R`$, $`\log_2(\Gamma_0/a)`$ | clipped mass at $`\nu_Z`$ | $`\log_2\Lambda_{\rm s}`$ |
|-|-|-|-|-|-|-|-|
| 1 | 3.972 | 89.0 | 0.0299; 3; 0.0607 | 5 | 1,024; 4; −22.7 | 0.0004 | −36.7 |
| 2 | 3.972 | 125.8 | 0.0453; 5; 0.0820 | 5 | 4,096; 8; −26.5 | $`7 \cdot 10^{-5}`$ | −32.3 |
| 3 | 3.972 | 126.3 | 0.0458; 5; 0.0834 | 5 | 8,192; 8; −33.5 | $`1 \cdot 10^{-5}`$ | −26.0 |
| 4 | 3.993 | 127.0 | 0.0545; 4; 0.0990 | 9 | 2,048; 8; −23.1 | 0.0002 | −34.4 |
| 5 | 3.993 | 124.9 | 0.0610; 5; 0.1110 | 9 | 4,096; 8; −27.7 | $`6 \cdot 10^{-5}`$ | −29.9 |
| 6 | 3.993 | 138.2 | 0.0595; 5; 0.1060 | 9 | 16,384; 16; −34.1 | $`7 \cdot 10^{-6}`$ | −23.5 |
| 7 | 3.999 | 128.3 | 0.0631; 5; 0.1151 | 9 | 2,048; 4; −23.0 | 0.0002 | −33.4 |
| 8 | 3.999 | 124.6 | 0.0692; 6; 0.1257 | 9 | 4,096; 8; −26.8 | $`7 \cdot 10^{-5}`$ | −28.7 |
| 9 | 3.999 | 140.0 | 0.0681; 6; 0.1216 | 9 | 16,384; 16; −33.8 | $`7 \cdot 10^{-6}`$ | −22.0 |
| 10 | 3.925 | 87.5 | 0.0463; 4; 0.0932 | 2 | 1,024; 8; −23.5 | 0.0004 | −37.3 |
| 11 | 3.925 | 87.5 | 0.0463; 4; 0.0937 | 2 | 2,048; 8; −27.7 | 0.0002 | −33.2 |
| 12 | 3.925 | 87.5 | 0.0463; 4; 0.0944 | 2 | 8,192; 8; −33.7 | $`5 \cdot 10^{-5}`$ | −27.1 |
| 13 | 3.972 | 89.7 | 0.0670; 4; 0.1358 | 5 | 1,024; 8; −24.5 | 0.0004 | −35.8 |
| 14 | 3.972 | 89.7 | 0.0670; 4; 0.1365 | 5 | 4,096; 8; −28.9 | 0.0002 | −31.6 |
| 15 | 3.974 | 89.1 | 0.0649; 4; 0.1332 | 5 | 8,192; 8; −35.0 | $`4 \cdot 10^{-5}`$ | −25.2 |
| 16 | 3.972 | 126.7 | 0.0451; 5; 0.0833 | 5 | 16,384; 32; −50.5 | $`2 \cdot 10^{-7}`$ | −13.4 |
| 17 | 3.974 | 89.1 | 0.0649; 4; 0.1350 | 5 | 16,384; 16; −50.8 | $`2 \cdot 10^{-6}`$ | −13.4 |
| 18 | 3.993 | 153.2 | 0.0595; 5; 0.1047 | 9 | 16,384; 32; −46.1 | $`2 \cdot 10^{-7}`$ | −12.7 |
| 19 | 3.999 | 154.6 | 0.0681; 6; 0.1198 | 9 | 16,384; 32; −44.4 | $`3 \cdot 10^{-7}`$ | −13.0 |

**Table 7.** The constants at which the program reads $`\Lambda`$.<sup>[computed](../code/calc/variants/rime_capped_any_integers.py)</sup> Above the last level of Table 5, the program places further levels with the count 0, up to $`Z = 40`$.

**Vectors.** [A Python reference](reference/rime-capped-any) follows this file, computes each line of [the vectors](reference/rime-capped-any/vectors) from their seeds and the coordinator's choices, and is the only program here that checks them.

- One file holds values of single functions on rows 1 to 19, and the thresholds of Accept are among the first file's vectors.
- The other files hold whole runs on rows for tests, which the theorem does not cover. Only a build for tests takes them, and (V1) refuses them elsewhere.
- For the key check, the file of single functions pins the hits by set and level on the first 64 and the last 200 samples, at lv lowered to 7 lv // 8. It also pins the least nr, nb1 and nb2 that pass.
- It pins the verdicts on both sides of these bounds; on stock pieces, nr is 0 and has one side. It pins the verdicts on both sides of the count at each level that the 64 samples reach, and, at dl = 0, on both sides of the count at each level.
- It also pins the hits of one part of 70,000 samples, samples that run out, line 2 on both sides of both ends of the range at each coefficient, lines 2 and 7 on each set in turn, and a run that ends at (V7).

Row $`128 + r`$ is row $`r`$ with nc = 1,024, and each count but the last is x + 3 isqrt(x) + 2, for x = count · 1,024 // nc of row $`r`$. Row 255 is row 2, shortened in the same way to 256 samples, with K = 3 and ns = 2. Row 254 is row 255 with Qa = 60, Q = 6, B1 = 18 · 490 · 256 and B2 = 18 · 490 · bB. Row 253 is row 11, shortened in the same way to 256 samples, with K = 3, ns = 2, Qa = 60 and Q = 6. The digest of such a row reads its own number and values.

In a Reset of a whole run, one of the six rows of places decides all answers of Under. So the vectors also pin six bounds of Reset, on matrices in which each of these rows in turn has the largest eigenvalue. Their inputs are in [heavy.py](reference/rime-capped/heavy.py), at terms = 49 for Gs[0], with values of bA and bB that no row of Table 3 has.
