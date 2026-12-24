# Rime with earned responses: specification

This file specifies, in integers, the bytes and steps of [Rime with earned responses](../ideas/test-split/rime-earned.md). A fixed set of parties, or any $`T`$ of $`N`$ parties, produces signatures for an unmodified ML-DSA-65 or ML-DSA-87 verifier. As many as $`T - 1`$ parties may be corrupt, with no helper involved. Two limits hold throughout. One is that the keys are short-lived, in that the [rows](../terms.md#row) (the parameter sets of section 3) are sized for $`2^{44}`$ [attempts](../terms.md#attempt) (each a nonce used with one challenge) by each party. The other is that a signature counts as soon as its attempt is announced ([accept bits first](../terms.md#accept-bits-first) (signers report the attempts that passed their tests before any response is asked for)), a notion of signing weaker than the standard one. Each process holds a [credit](../terms.md#earned-responses) (which its attempts raise and its responses lower) in memory. Signing writes nothing to disk, apart from a mark after a fault. [proofs/rime-earned.md](../proofs/rime-earned.md) holds the theorems, and [code/rime-earned](../code/rime-earned) implements this text.

*Words.* The *host* is the machine or program, with its store and all processes on that store, that runs a party.

## 1. Overview

This file is written as changes to three other files: [the specification for a fixed set](rime-capped.md), henceforth the *first file*; [the one for any set](rime-capped-any.md), the *second file*; and [the one for the levers](rime-capped-levers.md), the *third file*. Whatever is left unmentioned here is as the third file has it. Counts, slots, ledgers, the ways of keeping counts and the rules (S1) to (S7) are done away with. Keys come in three *kinds*.

| Kind | Who signs | Key generation | Check | Response |
|-|-|-|-|-|
| 1, fixed set | all $`T`$ parties | the first file's (section 5) | sampled | in the clear |
| 2, replicated pieces | any $`T`$ of $`N`$ | the second file's (section 6) | sampled, or none | masked modulo $`2^{20}`$ |
| 3, small groups | any $`T`$ of $`N`$ | a dealer, or five rounds (section 7) | none | masked modulo $`p' = 2^{20} - 3`$ |

| Step | Coordinator to party | Party to coordinator |
|-|-|-|
| 1, Commit | gid (73) | cm, cm', $`K`$ padded vectors (144 + $`K`$ lenA) |
| 2, Open | cm, fd, [$`S`$], the pairs (cm, cm'), $`K`$ sums (137 + [8] + 128 $`T`$ + $`K`$ lenA) | sd (64) |
| 3, Refine | cm, all sd, named bits, an index for each named attempt (73 + 48 $`T`$ + $`\lceil K/8 \rceil`$ + 2 each) | keep bits, a padded vector for each kept attempt (16 + $`\lceil K/8 \rceil`$ + lenB each) |
| 4, Reveal | cm, live bits, a sum for each live attempt, length of ctx, ctx, msg (74 + $`\lceil K/8 \rceil`$ + lenB each, ctx, msg) | sd', [tags] (64 + [32 ($`T`$ − 1)]) |
| 5, Sign | cm, all sd', [tags] (73 + 48 $`T`$ + [32 ($`T`$ − 1)]) | flags (16 + $`\lceil K/8 \rceil`$) |
| 6, Respond | cm, a list of attempts (73 + 2 each) | responses (17 + 608 $`\ell`$ for each that fits in kind 1, 16 + 640 $`\ell`$ each in kinds 2 and 3), or *wait* (16) |

**Tables 1 and 2.** Kinds of keys, and messages with lengths in bytes. Parts in square brackets belong to kinds 2 and 3. Heads, cues and echoes are those of the third file. Steps 1 to 3 run before the message is known, and step 6 may come again.

Checks are numbered as before. (E0), (E1) and (E2) are added, (C8′) takes the place of (C8), and (C2) does not apply. For each input, Section 9 lists its source and its test. Section 11 gives the places where this file and the proof differ.

## 2. Conventions

The *format* of a row is ML-DSA-65 or ML-DSA-87. A vector has $`\ell + k`$ polynomials. Its *parts* are the first $`\ell`$ and the last $`k`$, and its *scored rows* are rows 1 to $`k - 1`$. Each function of the three files uses the numbers in this table instead of its own, and the H defined below instead of its own.

| | ML-DSA-65 | ML-DSA-87 |
|-|-|-|
| $`\ell`$, $`k`$; places, nP = 256 $`k`$ | 5, 6; 1,536 | 7, 8; 2,048 |
| terms of $`c`$, $`\tau`$; of $`c'`$, $`\tau'`$ | 49; 48 | 60; 59 |
| bytes of ctilde | 48 | 64 |
| lanes of First; of Sample | 20; 44 | 28; 60 |
| blocks of F in a mask, kind 2; kind 3 | 24; none | 33; 34 |
| blocks that Sample on a stream reads | 320 | 448 |
| $`\beta`$, $`\omega`$ in Rime's Combine | 196, 55 | 120, 75 |

**Table 3.** The formats. $`G = 523{,}776`$ serves both, and so does the 49 that Spec adds, since each of at most 59 terms errs by one half at most.

```text
H(tag, parts, size = 64)  = cSHAKE256(le(len(x), 8) || x for each part x, size bytes, empty name, "rime-earned/" || tag)
HR(tag, parts, size = 64) = framed("rime/earned-65/" || tag, parts, size), or "rime/earned-87/" by the format;   section 5 alone
tags of H: token, seeds, low, high, view, view2, view3, order, draw, file, pick, echo, wait, fresh, rate, tag, mask, part, row,
           own, pair, mark, and those of sections 6 and 7;   filed serves the crate's sample host
purposes of F: ID = 1, PIECE = 7, TOKEN = 15, CHECK = 16, TAGS = 17, MASKS = 18, AGAIN = 19
EncA(v) = pack(v // L*, 4) || Enc(v mod L0 on row 0, L0) || Enc(v mod L on the scored rows, L), for nP values, in lenA bytes
EncB(v) = Enc(v, L''), for nR = (k - 1) m values below L'', in lenB bytes
```

Parties are numbered from 1 in kinds 1 and 2, and from 0 in kind 3. A number enters a hash in 2 bytes. A set takes 8 bytes in a session, with bit 0 for the first party. Lists for a set follow its parties in ascending order. An *account* is a string of 32 bytes. The *record* of a row joins the following, in this order:

- le(v mod $`2^{64}`$, 8) for each of its 49 integers, in the order of Tables 4 to 8;
- the number of its counts, then the counts;
- k, vk and the weights of each size.

Its *digest* is H("row", [record]).

## 3. Rows

The tables below fix the rows. Rows 1 to 14 keep the numbers of Table 6 of the proof, and row 17 is added for groups of three at 17 of 25. A party never takes an entry from a request. Each row has $`J = 2^{16}`$ offsets, $`\kappa_0 = 130`$ and $`C = 16D`$, and is sized for the $`2^{44}`$ attempts of each party given in the opening.

```text
row  kind  format  T   N   h  b1    bW    bA     bB     L0  L   L'  L''  m
1    1     65      9   9   0  614   2342  6185   22439  16  24  4   58   34
2    1     65      13  13  0  808   3383  8103   27020  22  31  3   58   34
5    2     65      7   10  0  477   1822  4363   17453  16  22  3   44   34
9    1     87      17  17  0  1342  4424  10596  46729  22  32  4   85   41
10   1     87      17  17  0  1413  4424  10596  51778  22  32  4   85   41
12   2     87      13  19  0  1027  4725  9899   32412  22  31  3   52   34
13   3     87      13  19  3  976   4725  8934   32412  22  31  3   56   34
14   3     87      17  25  5  1342  4424  10596  38619  22  32  4   84   41
17   3     87      17  25  3  1216  4424  10596  38619  22  32  4   81   34
```

**Table 4.** Kind, format and parties; widths and grids. $`V_1`$, $`V_W`$, $`V_A`$ and $`V_B`$ are $`2^{40}`$ over b1, bW, bA and bB, and h is the size of a group with a seed.

```text
row  hW  hA  hB  cW                    cA                    cB
1    8   7   12  11114667304062137285  12030563480259192664  6739498861050102903
2    9   8   11  9718365657980595992   10672436395162161442  7765183326587533556
5    9   8   10  9806561335465988027   11033449601269437056  8496332006061200525
9    8   7   12  11109871201003877046  11813572292661208070  7059923141947239968
10   8   7   11  11109871201003877046  11813572292661208070  7327520614647564008
12   7   7   10  11478657306670185712  11787139460291381734  8538494251160192282
13   7   8   10  11478657306670185712  11203707598479161603  8361180529101968256
14   8   7   12  11109871201003877046  11813572292661208070  6625355820371262278
17   8   7   12  11109871201003877046  11813572292661208070  6625355820371262278
```

**Table 5.** Windows and normalisers of the three grids.

```text
row  d0  cap  S0      ng  nk  nl    pk     sq    K    D    C     lm
1    4   300  80714   4   3   1024  55296  1152  9    19   304   21866
2    6   500  123712  10  7   2048  55296  1152  68   121  1936  24077
5    4   200  51549   10  7   2048  55296  1152  9    19   304   27846
9    6   550  206133  8   7   1024  67968  1740  12   25   400   12637
10   6   550  206133  1   1   512   67968  1740  5    9    144   8874
12   6   500  178208  5   4   4096  60416  1570  10   21   336   15370
13   6   500  178208  5   4   4096  60416  1570  16   30   480   17148
14   6   550  206133  5   4   4096  60416  1570  60   115  1840  18264
17   6   550  206133  4   3   4096  60416  1570  129  196  3136  20193
```

**Table 6.** Scores; the pick among the best nk of ng; the length nl of the list of candidates; the filters; attempts in a session, the price of a response and the ceiling of a credit; $`\ln M`$ = lm / $`2^{16}`$.

```text
row  R1        R2       X1        X2       gam   nb1  nb2  sizes
1    28296000  3107300  0         0        0     16   14
2    28296000  3107300  0         0        0     16   14
5    52499738  5765212  28296000  3107300  1286  16   14   1: 5141, 556; 2: 3872, 492 123; 3: 4996, 321 20 26
9    1048580   460926   0         0        0     13   13
10   513807    212341   0         0        0     13   12
12   1144718   473078   513807    212341   2572  0    0    1: 14260, 298; 2: 18612, 150 37; 3: 76109, 31 2 3; 4: 61799, 32 1 0 1; 5: 46669, 38 1 0 0 0; 6: 16589, 103 1 0 0 0 0
13   1510579   624270   700       450      0     0    0
14   1406277   581166   700       450      0     0    0
17   1849175   764200   700       450      0     0    0
```

**Table 7.** Keys. R1 and R2 are the variances of X / den, in squared steps of $`2^{-10}`$. In kind 1 they are those of the piece. In kind 2, X1, X2, gam and the sizes are those of the second file, and R<i>b</i> is $`m_0`$ X<i>b</i> rounded up. In kind 3, X1 and X2 are the widths in thousandths, and R<i>b</i> is $`2^{20}m_0(\mathrm{X}b/1000)^2`$ rounded up, at $`m_0`$ = 2.940, 2.737 and 3.599.

```text
row  chi     a1    a2    nr        fm     fe   nc          lv     dl   counts
1    71300   3380  4439  11564189  50501  47   1000000000  41171  363  570000000 451000000 339000000 238000000 160000000 99300000 59200000 32800000 17300000 8490000 3980000 1750000 728000 285000 106000 37100 12200 3960 1160 344 96 25 7 2 0
2    58300   3637  4651  12242714  34918  48   1000000000  53318  458  566000000 445000000 332000000 233000000 155000000 95900000 56400000 31100000 16300000 7910000 3660000 1590000 654000 254000 93100 32400 10600 3330 970 289 79 21 5 1 0
5    54200   3703  4594  13155577  36197  53   50000000    61644  552  30500000 24700000 18800000 13700000 9310000 6020000 3660000 2120000 1160000 595000 291000 135000 58900 24500 9650 3630 1300 437 144 44 14 4 2 1 0
9    176800  834   4069  10199063  37031  47   100000000   14626  148  57800000 45900000 34700000 24600000 16500000 10400000 6180000 3460000 1830000 913000 430000 192000 80400 32000 12100 4350 1480 475 145 44 12 3 1 0
10   338500  824   3759  9518854   42767  44   100000000   7128   74   58000000 46200000 35000000 25000000 16900000 10800000 6440000 3650000 1960000 990000 472000 215000 92400 37800 14600 5390 1910 632 206 64 19 5 2 0
12   258500  0     0     0         33275  343  0           0      0    0
13   202600  0     0     0         63648  336  0           0      0    0
14   178100  0     0     0         59399  349  0           0      0    0
17   139600  0     0     0         41079  336  0           0      0    0
```

**Table 8.** Admission, and the key check with its counts, up to and with the first zero. A row with nc = 0 has no check.

**Rows for tests** exist only when the crate is built with its feature trial-rows. The theorems do not cover them, and in every other build (V1), (G0), Check and Load refuse them.

Row $`64 + r`$ is row $`r`$ with a check of $`n`$ = 1,024 samples. For s = count · $`n`$ // nc, each count except the last becomes s + 3 isqrt(s) + 2. A row that has no check keeps none.

Row $`96 + r`$ is row $`64 + r`$, with its check of 1,024 samples, on the seed $`\rho`$ of 32 bytes of value 1. [The stored file](reference/glaze-centred-reduced.bin) fits this seed.

Rows 201 to 206 also take this $`\rho`$, with $`n`$ = 256, $`K`$ = 3, $`D`$ = 4 and $`C`$ = 16:

- Rows 201 and 202 are rows 1 and 10 for three parties.
- Rows 203 and 204 are rows 5 and 12 at 3 of 5. They have gam = 932, the one size 2: 1059, 1392 521, and R<i>b</i> = X<i>b</i> · 150143 // 100000 + 1.
- Rows 205 and 206 are row 14 at 7 of 10, on groups of two and of three, at $`m_0`$ = 2.378 and 1.972.

Rows 211 to 216 are rows 201 to 206 under the $`\rho`$ that their key generation draws.

## 4. Nonces, challenges and the test

**Nonces.** Round, its three grids, Nonce and Finer are the third file's, here on $`k`$ rows and nR refined places. First draws $`256\ell`$ values on $`a = 4\ell`$ lanes and reads $`48a + 177 + a`$ F1 words. Lane $`p`$ reads its values at these positions:

- idx at bits $`p + ar`$;
- the sign at bit $`8a + p`$;
- hi at bits $`9a + p + ar`$;
- lo = ((X >> $`45a`$) xor (X >> $`45a + 60 + p`$) xor (X >> $`46a + 119 + 2p`$)) mod $`2^{60}`$;
- fair bit $`r`$ at bit $`48a + 177 + p + ar`$.

Sample on 60 lanes is [that of Rime's variants](rime-variants.md#2-the-ml-dsa-87-parameter-set).

**Fit challenges.** A row fixes both filters and its list of candidates. A polynomial $`c'`$ *passes* if two conditions hold: the squares of auto($`c'`$)[1..127] sum to at most sq, and Spec($`c'`$)<sub><i>t</i></sub> ≤ pk for each $`t \lt 128`$. A value ctilde is *fit* if SampleInBall ends on 256 bytes, gives $`c_0 = 1`$, and $`c'`$ passes.

```text
Moves:  all sets of at most five of the ranks 0 to 15, ordered by the sum of their ranks plus 3 for each member, and at equal
        sums as rising lists in lexicographic order;   the row takes the first nl
Pick(j), lines 3, 4 and 6:
3  near = the 16 places of I_j with the largest |2 x - 1|, from the largest on (rank 0), the lower place first at a tie
4  for each set n of Moves in order, until ng values are fit:  w1_n = w1 with up[p] added mod 16 at p = near[i] for each i in n
       ctilde_n = SHAKE256(mu || w1Encode(w1_n));       there is no pick if fewer than ng are fit
6  order the fit n by score, then by their place in Moves;   the pick is number U mod nk, from 0, for U as in the third file
```

**Admission.** All rows have $`\upsilon = 0`$, so f1 and f2 fall away. Admit reads R1 and R2 and changes in these lines.

```text
be1 = ceil(chi b1 R1 / 2^19);   beW, beA, beD = ceil(chi b R2 / 2^19) for b = bW, bA, bB - bA
4  R = the product of v of P1 l times, v of P0 k - 1 times, v of PW, and all dg, row by row
5  admit if v 2^(x + l x1 + (k - 1) x0 + xW) >= fm 2^(48 * 128 (l + k) + 30 nR - fe)
```

**The rest and the test.** For a signer set $`S`$, a party holds two values, which sections 5 to 7 form:

- its *rest*, an integer vector X equal to $`2^{10}`$ den times the value of the proof;
- Z, the first part of its answering share.

den is 1 in kind 1, $`2^{12}`$ odd in kind 2, and $`\mathrm{lcm}(1, \dots, N - T + 1)`$ in kind 3. Let W = $`c'`$X over the integers, with parts W1 and W2. Let b[p] be bW on row 0, bB on $`I`$ and bA at the other places. Then $`\nu^2 = E/(2^{60}\mathrm{den}^2)`$ and $`\theta = -e'/(2^{61}\mathrm{den}^2)`$.

```text
E  = b1 |W1|^2 + sum over p of b[p] W2[p]^2
e' = 2^11 den (b1 <y, W1> + sum over p of b[p] n[p] W2[p]) + E + 2^45 lm den^2
e  = 2^20 ceil(max(e', 0) / den^2), which the first file's Accept reads
InRange(X) = each coefficient of part b is at most den ceil(20 sqrt(Rb)) in size          (E2), the range test
```

**Samples of a key check.** Few challenges pass the stricter filters, so a sample has 256 tries. With the key and label of section 5 or 6, these lines replace those of the third file.

```text
Terms(b), for 136 bytes:  d = 255 zeros;   for i = 255 - tau' to 254:  read the next bytes, first from b[8], until one, x, is at most i;
        fail if b runs out;   d[i] = d[x];   d[x] = 1 - 2 (bit i - 255 + tau' of b[0..8], lowest first);   return c' with c'[0] = 0, c'[1 + i] = d[i]
for s < nc:  lb = H("part", [label, le(s // 2^20, 8)]);   s' = s mod 2^20
a   c' = the first that does not fail and passes, among Terms(F(key, AGAIN, 256 s' + r, lb)) for r = 0 to 255
b   b = F(key, CHECK, 3 s', lb) || F(key, CHECK, 3 s' + 1, lb) || F(key, CHECK, 3 s' + 2, lb);   I as in line 5 of the first file's KeyCheck, on the scored rows alone and on the bytes of b
c   if there is no c', or b runs out:  raise all hits;    else raise hits[z] wherever E > 2^36 (lv + z dl), for E at den = 1
```

**The file.** Install, Off, Hints0 and Rate are the third file's, with $`\mathbf{u} = (u_0, X^b, 0, \dots, 0)`$. A file reads one entry of $`\mathbf{A}`$. For a given $`\rho`$ this entry is the same in both formats. t0 comes from the recovery data or from the record of the key.

## 5. Keys of a fixed set

The suite byte is 21 (form earned-65) or 22 (form earned-87), with no option bits. A *description* is the following, in order:

- a version (1), the suite, $`T`$, $`N = T`$, the length of a name and the number of the row, in one byte each;
- the digest of the row;
- the name;
- the $`T`$ identity keys.

Whoever forms a description refuses a key of another length or a [blank](definitions.md#blank-keys) key, under which no signature verifies. A seed of zeros has no identity key.

Key generation, Load, Check and Recover are the first file's, with these settings:

- the HR of section 2;
- an image of $`736k`$ bytes;
- the further tags paired, held and guard of H;
- the changes below.

```text
step 1    (V1) also: the row is one of kind 1 with this T, the suite is that of its format, N = T, and the digest is that of the row
          after the test of the own place, the fresh bytes are not zero and differ from the seed, else a refusal that is no fault
step 12   R1 and R2 stand for X1 and X2, in Sample and in line 1 of KeyCheck;   KeyCheck takes the samples of section 4
step 22   is Rime's: box and signature are sent, and no counts are written
each round r, and the certification as round 5:   (S8) before the message leaves, in one act, abort if H("mark", [the own message of round 1, le(r, 1)])
          stands on disk, and else write it there for good
guard     H("guard", [seed, i, the round, run, role, the seed of ML-KEM, the pair keys, the number of the draw that passed, the own first and last entry, pid, rho, sid, the views, the row], 32)
          is taken once the message of a round is formed and before the first draw of step 12, and must come out again before a reply or the tallies of the check are read
Check     also tests the description as (V1) does, but for the own key
Load      also draws the piece a second time, and both draws must be equal, since the image does not read its low 10 bits;
          keep paired = H("paired", [gid, i, kappa_i, the row], 32) and held = H("held", [gid, i, kappa_i, x], 32), on a second kappa_i and the second draw;   memory gives both too
Recover   last, the digest of the row in memory is the one in the description;   else a fault (section 10)
Formed    refuse unless paired and held come out on memory as at Load
X = the piece x;   Z = the first part of x >> 10;   kappa_i as in the first file
```

In a run, each of the following failures is a fault (section 10):

- a seed with no place;
- a guard that fails;
- a failed draw;
- 64 draws of which none passes;
- at the certification, a failed Shown, a box that does not open, or a Load that fails on the party's own identifiers, draws, image, paired or held.

A lower party can list a false identifier of a pair key. So this test names nobody there, and it comes last. A failed test names nobody, but for (V4), which names the party that signed the entry. The coordinator drops a message that lacks its length or fails (V2), (V3), (V7) or the test of a certification, names nobody and waits on. Rounds 1 and 3 are not signed, so anyone can form a message that passes there. The values paired, held and guard never leave the process, so each build chooses their layout.

## 6. Keys on replicated pieces

Holder sets, groups, places, Piece on grid pieces, Common, Noise, Whole, Rest, Answer, kappa<sub><i>i</i></sub> and kappa<sub><i>il</i></sub> are those of [the second file's section 4](rime-capped-any.md#4-pieces-rests-and-keys). Here they act on vectors of $`\ell + k`$ polynomials. HW and enrolments are also those of that file. The further tags of H are check, mark, mac, box, vector, drawn, held, paired and guard. The *vectors* of a party are its held pieces followed by the noises of its own groups, each list in the order of places.

**Description.** The *name* is four bytes: the form, $`T`$, $`N`$ and the number of the row. The form is 5; [the ramp](rime-wider.md#3-parameters) and the second file take 1 to 4. A description is the name, the digest of the row and the $`N`$ enrolments. Whoever forms a description refuses an enrolment of another length or with a [blank](definitions.md#blank-keys) key. A seed of zeros has no enrolment.

**Key generation and Load** are [the second file's](rime-capped-any.md#6-key-generation-and-load), with these settings:

- images of $`736k`$ bytes and masks of $`2{,}560k`$ bytes;
- public key and t0 in the format of the row;
- the marks of (S8) in each round, on the input that the second file gives them;
- the changes below.

```text
step 1    (V1) The name has the form 5 and a row of kind 2 with this T and N, and the digest is that of the row.
          The tests on enrolments stay, the fresh bytes are not zero, and no date is read.
each reply   (V2) as on the ramp:  a reply or entry that fails on lengths, the own body or a signature is not taken and names nobody (Table 9)
steps 11, 19   (V4) on the own coin, or (V5) on the own opening, before the entry leaves;   a fault if it fails
steps 12, 20   this test again, on the kept own body, before the reply is read;   a fault if it fails
guard     in place of that of the second file, H("guard", [seed, i, the round, the 64 bytes of (S8), did, the views, salt, rho, the row, the holder sets with the own places, the keys of pairs, the seeds], 32) is taken once the entry of a round is formed, and in round 8 before the draws of step 22,
          and must come out again before a reply or the tallies of the check are read;   a fault if it fails
step 22   Draw all vectors, form held on a second derivation as Load does, and abort if a draw fails or memory does not give held.   (V7) KeyCheck(i) if nc > 0, and no check if nc = 0
step 23   drawn = H("drawn", [seed, i, gid, x]), where x joins H("vector", [v], 32) for each vector in turn,
          and v joins le(coefficient mod 2^32, 4).   No counts are written.
Load      lines 1 to 4, with this (V1) and this drawn, in this order:  derive lists and keys, and draw the vectors that are kept;
          derive lists and keys a second time from the bytes, and keep held and paired on these, the kept vectors and the row;
          then drawn from memory, held on memory as kept, and the digest of the row in memory as in the description
held      H("held", [gid, i, salt, kappa_i, the pair keys, the seeds of all vectors, the kept vectors, their sets and places, the row], 32)
paired    H("paired", [gid, i, the pair keys, the row], 32), for the steps of a session (section 8)
KeyCheck  lines 1 to 3 and 7 as there;   the samples of section 4 on kappa_i and this label, for E on each xt_S
Formed    refuse unless held comes out on memory as at Load, on the i and gid that the steps of a session read;   X = Rest(i, S);   Z = Answer(i, S);
          refuse if a draw fails or, for nc = 0, if (E2) InRange(X) fails
```

A party may keep its vectors or draw them again for each new set; both give the same integers. The values held, paired and guard never leave the process, so each build chooses their layout.

The first of these, held, covers each secret that Formed, tags and masks read. It finds a fault that comes after Load and before a new rest in three places: in these secrets, in the lists of sets and places, and in the row. It finds none that comes during or after the forming of a new rest. It finds none in the tables and constants formed from the row. Load forms held from a second derivation of the keys and lists, and refuses unless memory gives the same value. A fault that strikes both derivations alike passes.

In a run, a seed with no place, a guard that fails, a failed draw, a held that fails in step 22 and a failed Shown are faults (section 10).

Each vector enters X once. Let $`u = \lvert U \cap S \rvert`$, and let C(a, b) be the binomial coefficient. The piece of $`U`$ has the weight den / $`u`$ less odd times the sum of w(k, j) C($`u - 1`$, j − 1) C($`g - u`$, k − j) over all sizes k and all j. The noise of $`G`$ has the weight −odd w($`\lvert G \rvert`$, $`\lvert G \cap S \rvert`$).

The crate keeps the 130 vectors of row 5. On row 12 it keeps 18,564 seeds and 12,616 keys of groups, and Load and each new set draw 31,180 vectors.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| start of a run | description; the start; 32 fresh bytes; lasting seed | trusted | the channel of the group, with (V1); the host, which counts the runs; the party's own source and store; the bytes are not zero |
| each round | the own list of marks | trusted | the own disk; (S8) before the entry leaves, and in round 8 before anything is written |
| each reply; the tallies | seed, keys, seeds, lists, views and the row of the description in memory | tested | guard, before all else; it does not read the values under the check |
| replies to rounds 1 to 7 | $`N`$ entries | tested | their lengths from row and round, the own body unchanged at place $`i`$, and (V2) each signature under the own view; a reply that fails is not taken |
| reply 1 | commitments; ciphertexts | free | both enter the view; pair keys hash did, the view and both shared keys |
| reply 2 | sealed seeds | free | read at the places that the holder sets give; (V3) tests them in the next reply |
| reply 3 | digests of seeds | tested | (V3) each holder lists the own digest for each piece that both hold |
| reply 4 | coins | tested | (V4) each opens its commitment; salt and $`\rho`$ are formed |
| replies 5, 6 | commitments; echoes | free; tested | (V2) under the view that holds all commitments |
| reply 7 | openings | tested | (V5); record, gid and kid are formed |
| round 8 | tallies of the check | formed | from the own process; they bear the label of this check and cover each sample once; none if nc = 0 |
| Load | the start; seed, description | trusted | the host; as at the start of a run |
| | store | tested | its length, CheckRecord, (V9) on the box and (V10) on the draws |
| | $`N`$ signatures | tested | each on kid, under the key at its place in the description |
| Formed | $`S`$ | picked | (C1) has passed; weights come from row and $`S`$; (E2) if nc = 0 |
| | seeds, keys, kept vectors, lists and row in memory | tested | held, before any draw |
| coordinator, verifier | record, view of round 1, signatures | tested | CheckRecord on a description that it trusts; it compares gid |

**Table 9.** Inputs of key generation, Load and Formed in kind 2. A reply that fails on its lengths, the own body or a signature names nobody and leaves the run as it was, since it can be a late one. The coordinator drops an entry that lacks its length or its signature, and names nobody. A signed entry that fails (V4) or (V5) ends the run and names its sender. A party makes both tests on the own body before its entry leaves, and again before it reads a reply. A failure there is a fault (section 10), since each earlier reply held the own body.

## 7. Keys on small groups

"K<i>n</i>" is section $`n`$ of [the specification of keys on small groups](glaze-groups.md), and Hk is the hash of [Glaze's key generation](glaze-keygen.md#2-conventions-and-numbers). Sets, windows, variances, weights, H_x, Root, Copy, Part, Rest, Sum, Drawn, shares and the store are those of K1, K2, K3 and K5, under their labels, with $`m = N - T + 1`$ and $`D`$ = den. The class of a row is the line of Table 2 in K2 for its $`T`$, $`N`$ and $`h`$, at the widths of the row. There is no key check, no test on the length of a rest, no reservation and no rule on the name of a public key. Further tags of H are link, ask, deal-bytes, parcel, parcel-pad, sealed and held.

**Description.** A party, and a dealer, has a lasting seed of 64 bytes, with the identity key and the encapsulation key of Glaze's key generation. A seed of zeros has no keys. A description serves runs (use 1) or one deal by the dealer that it names (use 2). The serial tells the keys of one committee apart. Whoever forms a description refuses a key of another length or a [blank](definitions.md#blank-keys) key, under which no signature verifies.

```text
cd          = H_class(the record of the row, the empty string, the numbers of K2)
description = le(5, 1) || use || the number of the row || T || N, one byte each || serial (8 bytes) || cd
              || if use is 2, the dealer's identity key || for each party its identity key (2,592 bytes) and its encapsulation key (1,568)
did         = Hk(description; description)
(G0)  the length is exact;  the version is 5 and use is 1 or 2;  the row is one of kind 3 with this T and N;  cd is that of the reader's own numbers;
      the identity keys of the parties and of the dealer are distinct;  the encapsulation keys are distinct, pass FIPS 203, section 7.2, and are not blank
```

**Record and store.** The *record* is that of K5 for a list of one row and no sets: the bytes 1, the number of the row and four zeros, then cd, did, sid, the salt, $`\rho`$ and $`\mathbf{t}`$, in 6,182 bytes. Its *name* is H_id(record) under use 2 and H_run-id(record) under use 1. For a deal, kid is this name, and gid is kid. The host holds a *host key* of 32 secret bytes, which is not zero and follows from no lasting seed.

```text
The tests of a reader:  the length;  the record starts with the list, the own cd and the did of the own description;
      each value 2^13 t1 + t0 lies in 0 to q - 1;  each polynomial of t1 takes 128 different values or more
The tests of a store, for a record and i:  i < N;  the length;  the last 16 bytes are the first 14 of the name and le(i, 2);  the tag holds;
      the share has values below p' and no zero polynomial;  the N - 1 pair keys k_il are not zero and differ
The load of a store, for a record, gid and i:  the tests of a store;   Drawn(i) comes out as stored, with no failed draw
      kappa_il = H("pair", [gid, min(i, l), max(i, l), k_il], 32);   kappa_i = H("own", [gid, i, all k_il joined by rising l], 32)
      A, t1, t0 and tr come from the record;   keep the name and the tag in memory, and held from a second reading of record and store,
      before Drawn;   then step 1 of Keys passes on memory
Keyed(use, x) = x || H("sealed", [the host key, le(use, 1), x], 32),   with use 1 for a run and 2 for a deal
```

**The deal.** The dealer runs K4 on did, with Draw as there. Each store travels under a link key that its party makes from fresh bytes. Signatures on the link are ML-DSA-87.Sign under an identity key, in the context "rime-earned/deal".

```text
Ask, at a party, on 64 fresh bytes:
 1  (G0);  use is 2;  both own keys stand at one place i;  the bytes are not zero and differ from the seed
 2  dz || rnd = H("link", [did, i, seed, bytes], 96);   ek_i = the ML-KEM-1024 key of dz;   send ek_i || the signature on H("ask", [did, i, ek_i]), hedged with rnd;
    erase the bytes and rnd
Deal, at the dealer, on 64 fresh bytes:
 3  (G0);  use is 2, and the dealer's key in the description is the own identity key;  the bytes are not zero and differ from the seed;
    there are N asks, and ask i has its length, a key that passes FIPS 203, section 7.2, and is not blank, and the signature of party i;  a failed ask names nobody
 4  steps 1 to 5 of K4, on H("deal-bytes", [did, seed, bytes]) as its fresh bytes;   the record passes the tests of a reader;   Drawn(i) for each i;   at a failure erase all, and unless it is a fault deal again on fresh bytes
 5  stop if ek_i fails the tests on the key in step 3;   (ct, ss) = Encaps_internal(ek_i, Draw(4, {i}; 32));   box = the store of i xor H("parcel-pad", [did, i, ct, ss], its length);   y = ct || record || box
    send parcel_i = y || the signature on H("parcel", [did, i, ek_i, y]), hedged with Draw(5, {i}; 32);   give kid and the record to verifiers;   erase the deal
Take, at a party that holds dz:
 6  the length and the dealer's signature, else nothing changes;   then the tests of a reader;   the store = box xor the pad under Decaps(ct);
    the tests of a store;   Drawn(i) comes out as stored, with no failed draw, else Take ends and names nobody
 7  file Keyed(2, record || store) under kid and i;   erase dz, also if a test after the signature fails
Load(kid, i):  (G0);  use is 2;  the length and the keyed tag of use 2;  the tests of a reader;  the name of the record is kid;  the load of a store
A verifier or coordinator:  (G0);  use is 2;  the tests of a reader;  the name of the record is the kid that the dealer gave and the group has named
```

**Keys.** Formed($`S`$) runs these steps for a set that has passed (C1). The sum is that of Rest($`i`$, $`S`$) in K3, before its rounding.

```text
1  on the values in memory, the share and the pair keys pass the tests of a store, its tag holds,
   and H("held", [gid, i, sid, salt, kappa_i, the numbers of the class, the row], 32) comes out as at Load,
   on the i and gid that the steps of a session read
2  X = floor((sum + 2^18 kappa-bar) / (2^19 kappa-bar));   refuse if a copy in the sum fails to draw, or unless InRange(X)
3  Z = the centred residue modulo p' of lambda f(i + 1),   lambda = the product modulo p' of (j + 1) / (j - i) over the other members j of S
```

A party sends 6,195 bytes to the dealer and receives 12,377 bytes beside its store. At 17 of 25, on one thread of a Xeon 8488C, as medians of five deals of [the program of a deal](../code/rime-earned/examples/deal.rs), the dealer takes 0.25 s on row 14 and 0.05 s on row 17 for step 3 of the deal with steps 1 to 5 of K4, 0.67 and 0.58 s for each Drawn, and 17 and 15 s in all. On a dealt key a party takes 0.67 and 0.60 s for Take, 0.69 and 0.62 s for a Load, and 0.26 and 0.23 s for a new set. All times are on one core.<sup>[measured](../code/rime-earned/runs/deal.txt)</sup> On the string of a run with its certificate, as in Table 12, a Load takes 0.70 and 0.63 s.<sup>[measured](../benchmarks/designs/rime-earned.md)</sup>

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| a description, in each role | row, use, serial, keys, the dealer's key | trusted | the channel that the group trusts; the application approves it with its use; (G0) |
| | cd | formed | the reader's own numbers; the copy must be equal; no variance or weight is read |
| Ask | lasting seed, fresh bytes, the start | trusted | the host; step 1; it starts none once it holds a string of this description |
| | $`i`$, dz | formed | the place of both own keys; step 2; dz lives in memory until Take, a drop or a timeout |
| Deal | seed, fresh bytes, the start | trusted | the dealer's host; one deal for one description; step 3 |
| | seeds, shares, pair keys, link keys, did, the record, sid, salt and its own two keys in memory | tested | a digest under the label guard of Hk, taken once the record stands, comes out again before each Drawn and before step 5; else a fault |
| | asks | tested | one for each place; length, FIPS 203, the test for a blank key and the signature under the identity key of this place, on did, $`i`$ and the key; a failure names nobody |
| Take | parcel | tested | step 6, under the dealer's key in the own description, on did, $`i`$ and the own link key; other bytes change nothing |
| | kid | formed | the name of the record that the dealer signed |
| | host key | trusted | the host: secret, its own, not zero |
| Load | kid, $`i`$; the start | picked; trusted | a string that is filed under them; the host starts a Load, and no request does |
| | the string | tested | the keyed tag on the use that the description gives, under the host key, which is trusted as at Take; the tests of a reader and of a store; Drawn |
| | gid, kappa, $`\mathbf{A}`$, t1, t0, tr | formed | from the record that passed; no credit, rest or weight |
| name a kid, at the group | reports | tested | one for each of the $`N`$ places, authenticated, on did, kid and $`i`$, each sent after the string has reached the disk and Load has passed on the bytes read back; no call forms them |
| name a kid | kid | trusted | the channel of the description; it enters the host's note for approvals only once a string with this did in its record has passed Load under this kid (section 10) |
| Formed | $`S`$ | picked | (C1) has passed, on the application's approval, before any secret is read for $`S`$; then Keys |
| verifier | record; kid | tested; trusted | the tests of a reader; kid from the dealer, and the group names the kid that it uses |

**Table 10.** Inputs of a deal, its Load and Formed in kind 3.

### The five rounds

On a description for runs, the parties make the key by [version 3 of Glaze's five rounds](glaze-keygen.md#4-the-rounds), with its labels, messages and numbers of steps. Class, cd, Root, Part, Sum, Drawn, the record and the store are those of this section. We call that record the *inner record*. Its name serves the tag and the name in the store alone. The name kid of step 12 is gid. These steps change, and all else stays.

```text
each call   (G0) of this section, and the use is runs
Round 1     (G1) i is the place at which both own keys stand; the count lies in 1 .. 2^20;
            the lasting seed and the 64 bytes are not zero, and they differ
Round 3     (G5) no draw of Part(i), Sum(i, j) or Drawn(i) fails, and a second draw of Part(i) and of Drawn(i) is equal.
            No key check runs, and no length of a rest is tested.
each reply  the digest under the label guard of Hk is taken at the end of rounds 1 to 4 and must hold before the reply is read;   beside the values of
            version 3 it reads le(i, 2), the secret of the run, the seeds of both keys, the hedge, the own cm or com, sid, salt, rho, the last list and op
13  body = the store under the inner record for did, sid, salt, rho and t, which must pass the tests of a reader
    no name of a public key is tested or recorded
    x = le(i, 2) || record || body || Hk(store; kid, i, body; 32);   string = Keyed(1, x)
    write the string under kid and i, where none stands, and read it back;   then send the signature;   erase the run
Load(kid, i, string, certificate):
    1  (G0);   the string has its length, its keyed tag holds for the use 1, and it begins with le(i, 2)
    2  (G8) on the record in the string and the whole certificate, with the tests of a reader on the inner record
    3  (G9) on x, the string less its keyed tag;   then the load of a store, under the inner record and with kid for gid
Verify(kid, record, certificate):   (G0) and (G8), with the tests of a reader on the inner record
```

A failed test ends the run and names no party, but for the place of an invalid key in a description. A seed with no place, a failure of (G5) and a digest under the label guard that fails are faults (section 10), and this digest is tested before the reply is read. No failure of Load changes a string, and Table 13 says which failures set the mark of a fault. ExpandA may fail on a capped stream, and round 3 or Load then refuses. The coordinator tests counts and lengths, and forms record and kid from what it relays, once (G7) holds. No call for a deal reads a description for runs, and no call for a run reads one for a deal.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| start | description, its use, the start | trusted | the channel of descriptions and the application; (G0), use for runs |
| | lasting seed; 64 bytes | trusted | the host; not zero and unlike; the bytes are secret, new for each run and never from a message |
| | count | trusted | the count on the own disk plus one, written before step 1; in range |
| | own number, own seed, dealers of seeds | formed | the place of both own keys; draws of the run; the member of rank $`x \bmod h`$ |
| each reply | the values under guard in memory | tested | guard, before the reply is read; a failure is a fault |
| round 2 | all cm | tested; free | the own one stands at place $`i`$; the others are free until (G3) |
| | ct, box and tag from each $`j`$ | tested | (G2), on lengths that the class gives; the seeds in a box are free |
| round 3 | coins; values same | tested | (G3), the own place too; (G4), on the root of all seeds that both hold |
| | rho, salt, part, sums, Drawn, points, covers, masks | formed | toss, (G5), steps 7 and 8 |
| round 4 | all com | tested; free | the own one stands at place $`i`$; the others are free until (G7) |
| | $`e_{ji}`$ and agree from each $`j`$ | tested | (G6): empty if $`i`$ derives from $`j`$, else 1,792 values below $`p'`$; all $`N - 1`$ values agree hold before op leaves; from a corrupt $`j`$ the point is free |
| | the share | formed | step 10, after the digest under the label guard, whose failure is a fault |
| round 5 | all op | tested | (G7), the own place too; behind the com of a corrupt party the values are free |
| | host key | trusted | the host: secret, its own, not zero |
| | record, kid, pair keys, string | formed | steps 11 to 13 |
| Load | kid, $`i`$; the start | picked; trusted | a string that is filed under them; the host starts a Load, and no request does |
| | string | tested | line 1, under the host key, which is trusted as in round 5; line 3, and the tests of a load on share, pair keys and Drawn |
| | certificate | tested | from anyone; the whole of (G8) |
| coordinator | all messages | free | counts and lengths, and (G7) before it forms the record; it holds no secret |
| verifier | description, kid | trusted | the channel of descriptions; the group names the kid that it uses |
| | record, certificate | tested | from anyone; Verify |

**Table 11.** Inputs of a run. A refusal closes the run, and a fault sets a mark (Table 13).

| $`T`$ of $`N`$; $`h`$ | kB sent; received | string, kB | s of one core: run; Load |
|-|-|-|-|
| 7 of 10; 2, 3 | 39; 136 and 40; 137 | 11.4; 12.3 | 0.11; 0.04 and 0.13; 0.05 |
| 13 of 19; 3 | 71; 264 | 16 | 0.65; 0.21 |
| 17 of 25; 3 | 93; 350 | 20 | 1.9; 0.63 |
| 17 of 25; 5 | 439; 640 | 352 | 2.2; 0.70 |

**Table 12.** A run at the busiest party, with the certificate among the bytes received, but not the file.<sup>[measured](../code/rime-earned/tests/runs.rs)</sup> Description and certificate add 8,787 bytes for each party to the store. The time of a run includes one Load. The first line takes rows for tests, and its times, from [a timed run](../code/rime-earned/runs/run-costs.txt), leave out the install of the file, which the times of the other lines hold. The times of the last three lines come from [the stored rows](../benchmarks/designs/rime-earned.md).

## 8. The process and a session

**The process.** A process has a name for its machine and a name of its own on that machine, 32 bytes each, a count *made* that starts at 0, and a list of admitted accounts. For each key that it has *taken up* it keeps the date of that act in seconds since 1970, a credit cr for each account, and X and Z for up to 64 signer sets. All of this lies in memory. It is never written, loaded, copied or passed to another key, account or process. A credit that the process does not hold is 0. The host starts Recover or Load and then TakeUp, and no request does.

```text
TakeUp(key, date):  change nothing if the date is 0 or the process holds a key with this gid;   else keep key and date, with no credit and no rest
Formed(S):          X and Z from memory under gid and S, and a fault unless S, gid, X and Z give the check value kept with them;
                    else form them with all tests of section 5, 6 or 7, a fault unless the key that gave them has this gid, and keep them with their check value
```

The *check value* of $`S`$, gid, X and Z has 64 bits and never leaves the process. It changes when $`S`$ alone changes, and when any one byte of gid or any one value of X or Z alone changes. Zero values give zero only where $`S`$ and gid alone do, and for each gid one word of 64 bits in the place of $`S`$ does so. It is not a hash, so changes to several values can cancel. *Faults* in section 10 gives such a case.

**A session.** A state names its *seat*, its gid, its account and its cm. The seat consists of the two names of its process, the date of TakeUp and $`i`$. From Open on, the state also keeps $`S`$, X and Z. Low, High, Places, views, tags and echoes are those of the third file. A step that *stays* returns the state unchanged. Every other refusal erases the state and changes no credit.

```text
Commit(account, request):
          0  refuse unless the request has 73 bytes and starts with le(1, 1) || gid, the fresh bytes are not zero, and the process holds gid and has admitted the account
          1  st = le(made, 8) || le(date, 8) || the names of machine and process;   made = made + 1 mod 2^64, in one act;   the key that the step finds has this gid, and Paired, else a fault (section 10)
             tk = F(kappa_i, TOKEN, 0, H("token", [gid, i, 48 fresh bytes, st]))[0..64];   the rest as in the third file
each later step, first:   (E0) stay, with no reply, unless the caller is the account of the state
          (C0) the process holds gid at the seat of the state and has admitted the account, and the request names the step and cm;   lengths, ranges and unused bits
          after the tests on seat and account, the key that the step finds has the gid of the state, else a fault (section 10)
Open:     3  (C1) S is the set that the caller approves (all parties in kind 1), it has T parties among the N, i among them,
             and the list has (cm, cm') at the place of i.   (C1') as in the third file
          4  (X, Z) = Formed(S);   a failure is a fault (section 10)
          5  in one act:  cr = min(C, cr + K), keep vw, and send sd
Refine, Reveal, Sign, Respond:  after the tests of (C0) on seat, step and cm, S in the state equals its second copy and holds i and T parties in all among the N;   else a fault (section 10)
Paired:  by the kind of the secrets in memory:   in kinds 1 and 2, paired comes out on memory as at Load, on the i and gid that the step reads, and in kind 1 the row in memory has kind 1 too;
         in kind 3, these are the i and gid of the store, the pair keys in memory give the kappa_i in memory, and held comes out as at Load
each later step:  Paired, right after the tests of (C0) on seat, step and cm;   Reveal, Sign, Respond:  Paired again, once the step has formed its tags, compared them or masked its responses
         (before it forms them, if the row in memory has kind 1), and before these leave or are charged;   else a fault, even if (C9) fails or a mask is short too
Shown:   s = 1, then s = (s 0x9e3779b97f4a7c15 + w) mod 2^64 for each word w of the sizes and entries of A, its column 1, tr, did, pk, t0 mod 2^32 and the candidates in memory;
         whoever forms a group keeps s from a second ExpandA, column, tr and list of candidates;   memory gives it then, and at each Open right after Paired;   else a fault
Refine, Reveal, Sign:  as in the third file, with e on the X of the state;   no credit is read
Respond: 13  (E1), before (C0):  n = (the length of the request - 73) // 2, or 0 if this is negative;   stay and send wait if the process holds gid and n D > cr
             (C8') The list is not empty, rises and lies below K, each listed attempt is flagged and not erased,
             and the responses of the state, with these, number at most four.
         14  form the responses;   in kinds 2 and 3, i and the parties whose masks were added make up the second copy of S, else a fault, even if a mask is short too;
             in one act with 13:  cr = cr - n D, take the responses and erase the listed attempts
Expire:      on a request, (E0) and then erase the state;   on the word of the host, erase it
wait = H("wait", [request], 16), alone
```

**Responses.** In kinds 2 and 3, lb<sub><i>j</i></sub> is H("mask", [vw'', $`j`$, ctilde<sub><i>j</i></sub>, $`c'_j`$ as 256 bytes with 255 for −1]). For another signer $`a`$, Values($`a`$, $`n`$) reads the blocks F(kappa<sub><i>ia</i></sub>, MASKS, $`x`$, lb<sub><i>j</i></sub>) for $`x \lt n`$, joined, as pack reads values of 20 bits.

```text
kind 1   z = y + c' Z;   a byte of fit bits, then pack(z + 2^18, 19) wherever all entries lie in -2^18 to 2^18 - 1;   one that does not fit is paid too
kind 2   Mask(a) = the first 1,280 values of Values(a, 24), or 1,792 of Values(a, 33);
         z = y + c' Z + sum of Mask(a) over a > i in S - the same over a < i;   pack(z mod 2^20, 20)
kind 3   Mask(a) = the first 1,792 values below p' among the 1,849 of Values(a, 34);   if a mask is short, refuse after the test in 14 and before its act, with no charge
         z as in kind 2, modulo p';   pack(z, 20)
```

**The coordinator** acts as in the third file. It asks for one attempt at a time, at most four times in a session, and after a failure it asks for another flagged attempt. In kind 3 it refuses a value of $`p'`$ or more, adds $`\mathbf{u}`$ and the responses modulo $`p'`$, and subtracts $`p'`$ from each sum above $`p'/2`$. A reply that equals the wait of its request names nobody. The coordinator then keeps the other replies, opens at most $`\lceil D/K \rceil`$ sessions under the same account at the processes that wait, asks for no other response there, and sends the same bytes again to those that waited. It does not ask a third time. The same bytes have the same wait, so a late or repeated copy of the first wait looks like a second one. Once it has taken the first replies, the coordinator therefore drops every wait (so [a wait answers nothing after the first replies](../code/rime-earned/tests/credit.rs)), and it ends the session if no response has come within its time for replies. For each signer set it keeps a bounded stock of sessions that have passed Refine, and it expires the rest. It also expires the states of each session that ends, at whatever step, by the cm of each reply to Commit that echoes its request, at the signer that sent it.

## 9. Tables of inputs

The tables are read as [the definitions](definitions.md#descriptions-inputs-and-parameter-sets) say. *The base* is the first file in kind 1 and the second in kinds 2 and 3, each together with the third. The rows for key generation in kinds 2 and 3 are in sections 6 and 7.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| (V1), Check, Recover, Load | description | trusted | the channel that the group trusts |
| | suite, form or version; row; digest of the row | tested | the byte of this form and kind, a row of Tables 4 to 8 of this kind with this $`T`$ and $`N`$, and the digest from the own tables |
| | format, $`K`$, $`D`$, $`C`$, the check, filters, candidates | formed | from the row; no request carries them |
| | gid | formed | from description and record, as the base |
| | recovery data or store, certifications | as the base | no count is read |
| | lasting seed | trusted | as the base; it serves this description alone |
| TakeUp | the key; the start | trusted | the host, after Recover or Load in this process; no change under a gid that the process holds |
| | date; names of machine and process | trusted for the guard of section 10, free in the proof | 8, 32 and 32 bytes; they enter the label of the token and the seat of a state |
| | credits, rests | formed | none |
| key generation, kind 1 | description, start, fresh bytes | trusted | as the base; the host counts the runs; the bytes are not zero and differ from the seed |
| | the own list of marks | trusted | the own disk; (S8) before each message leaves |
| | the values under guard in memory | tested | guard, before a reply or the tallies are read; a failure is a fault |
| | replies | as the base | with the (V1) and the check of section 5 |
| | tallies of the check | formed | as in Table 9 |
| acknowledge | fresh bytes | trusted | as Rime; the crate has no call for it |
| Install | gid; bytes | picked; free | a key of this process; the party computes fd with gid |
| Commit | step, gid | picked | step 1, and a key that the process holds |
| | account | free; trusted for progress | the transport names the caller, the list of the process holds it, and the state keeps it |
| | cue | free | it only enters the echo and files the stored reply; a new cue starts a new state |
| | fresh bytes | trusted | drawn by the party; no credit changes |
| | made | formed | it rises in the act that forms st |
| each later step | account | formed | (E0): the caller is the account of the state, else the state stays |
| | step, cm | picked | (C0): a state that the step before left (V11) |
| | seat, gid | formed | (C0): the names, the date and the party under which the process holds gid are those of the state, and the process has admitted the account |
| | cue | free | it only enters the echo or the wait and files the stored reply; a new cue starts no state |
| | the credit | formed | the one under gid and account of the state |
| each step | the key that it finds in the process | tested | it has the gid of the request at Commit, and else that of the state; a failure is such a fault |
| Open | $`S`$ | picked | (C1), on the application's approval, before any draw |
| | list, sums, fd | as the base | (C1), (C1′) |
| | X, Z | formed | from memory under gid and $`S`$, on their check value, or from the own store with all tests, (E2) among them on rows with no check; before the rise |
| | the rise | formed | after all tests, once for a state, in the act that keeps vw and lets sd leave |
| | a failure of Formed | formed | a fault: the state is erased, and the host ends the process (section 10) |
| Refine, Reveal, Sign, Respond | $`S`$ in the state | tested | it equals a second copy, which Open forms in another shape, and holds $`i`$ and $`T`$ parties in all among the $`N`$; a failure is a fault, as one of Formed is, with no charge |
| Open | $`\mathbf{A}`$, its column 1, tr, did, pk, t0 and the candidates in memory | tested | Shown, after Paired and before the tests on lengths; a failure is such a fault |
| each step | pair keys (in kind 1 kappa<sub><i>i</i></sub>), $`i`$, gid and the row in memory | tested | Paired, before any draw of Commit and before a later step reads the row for lengths, and again after a step has read the pair keys; a failure is such a fault; after Commit a change of $`i`$ or gid shows first as a refusal by (C0) |
| Refine, Reveal, Sign | all fields | as the base | (C3) to (C7), (C9), (C11); file, set, views, keys of the order, $`\mu`$, candidates, rank and X come from the state or are formed; no credit is read; a seed that fails its digest in (C3) or (C7), or a failure of the own place in (C1), names the coordinator, which tests each seed before it relays it, and no refusal of a signer names another signer |
| Respond | the list | picked | (E1) on its length, else *wait*, which changes nothing and is not stored; (C8′) |
| | pick, set, Z, nonces, masks | formed | from the state; a short mask ends the state with no charge |
| | the parties of the added masks | tested | in kinds 2 and 3, with $`i`$ they make up the second copy of $`S`$; a failure is a fault, with no charge |
| | the charge | formed | (E1), (C8′), the charge, taking the responses and erasing the attempts are one act |
| Expire | a word of the host, or cm | trusted; picked | (E0) on cm; the state is erased, and no credit changes |
| host | approvals, and their withdrawal | trusted | the application; a withdrawal erases each state that is bound to the set or the message |
| | accounts; the ration in attempts and its clock; the clock before a first Commit | trusted | the host, never a request; section 10 |
| | the mark of a fault | trusted | the own disk, where no writer of the store reaches it; written also before each Recover, Load and start of a run, a deal or an Ask that the host makes, and taken back only after a pass (for a start, of its first step, which tests the seed) or a refusal on public data or fresh bytes, so it stays after a refusal of the seed, a tag, a digest of draws, another test on a stored secret, the test of the row in memory or Shown; each such call has a mark of its own and takes back no other, and a fault in a session or in a later step of a run or a deal writes a further mark, also while such a mark stands; a false signature does not set it, and behind one no box is opened and no stored secret is tested; only the test of the seed (at a Load in kind 2 and at the start of a deal) and the keyed tag (at a Load in kind 3) come before signatures, and the mark stays if one of these fails; while an earlier mark stands no TakeUp, no such start, and no Recover or Load but one that a person starts |
| | a repeated request | as the base | the reply that is filed by account and bytes, which name step and gid or cm; no credit changes; never a wait |
| coordinator | a reply | tested | echo, length and encoding, as the base; in kind 3 values below $`p'`$ |
| | wait | free | the 16 bytes of its request, among the first replies alone; section 8 |
| verifier | key; message, context, signature | as the base | a description that it trusts, with the gid in use; ML-DSA.Verify |

**Table 13.** Inputs of the steps that all kinds share. A refusal erases the state, but for (E0) and a wait.

## 10. What the caller must ensure

The duties of [the first file](rime-capped.md#10-what-the-caller-must-ensure), [the second](rime-capped-any.md#9-what-the-caller-must-ensure) and [the third](rime-capped-levers.md#9-what-the-caller-must-ensure) hold for their kinds, except those on counts, clocks, locks and the order of processes. The duties below are added to them, the gravest first. Where the first or the second file says otherwise about faults, *Faults* below, together with the guards of sections 5 and 6, takes precedence.

- *No copy.* From the moment at which it gets its names or starts a Recover or Load, a process is never forked, saved, restored or moved. Two responses on one nonce give the key part away. On the crate, in all three kinds, 38 pairs of responses in 40 trials from 3 of 3 to 7 of 10, and one pair at 17 of 25, each gave the true share and a forgery, on one approval.<sup>[measured](../code/experiments/attacks-earned/tests/earned_responses_copies.rs)</sup> Idle copies draw equal nonces from equal bytes, and beside $`T - 1`$ cheaters they gave 10 forgeries in 12 trials.<sup>[measured](../code/experiments/attacks-earned/tests/earned_responses_starts.rs)</sup> A copied credit alone costs the third remark on the theorem: eight idle copies opened 66 attempts and drew responses priced at 108, where eight new processes open 48 and draw 32.<sup>[measured](../code/experiments/attacks-earned/tests/earned_responses_approvals.rs)</sup> All states end with their process, and no state passes to another process.
- *Fresh bytes.* The 48 bytes of Commit never repeat and never follow from a request. If they do repeat, made keeps apart the tokens of one process, and the date and names keep apart those of two processes, for a process that makes fewer than $`2^{64}`$ Commits.<sup>[proof](../proofs/rime-earned-together.md#3-guards), Lemma 1 and Corollary 5, also for adaptive corruption and quantum queries</sup> The host therefore reads the date at TakeUp from a clock that is not set back under the name of its machine, hands on the first Commit under each key only once this clock shows a later second than the date of the key, and never gives the same names to two processes of a party that were started apart and live at the same time. A fork, or a start with equal bytes, date and names, has no guard. Twins under another count, date or name gave no forgery, and with any one of these, or the wait, dropped from the rules they gave 10 to 12 forgeries in 12 trials.<sup>[measured](../code/experiments/attacks-earned/tests/earned_responses_starts.rs); with [made](../code/experiments/attacks-earned/variants/earned-responses-made.out), [the date](../code/experiments/attacks-earned/variants/earned-responses-date.out), [the names](../code/experiments/attacks-earned/variants/earned-responses-names.out) or [the wait](../code/experiments/attacks-earned/variants/earned-responses-wait.out) dropped</sup>
- *A ration.* No party stops by itself at the $`2^{44}`$ attempts for which the rows are sized. The host rations Open by a rate that starts empty and is counted in attempts, $`K`$ for each Open, so that the rates of all accounts in all processes, summed and multiplied by the life of the key, give at most this count for each party. A ration serves one account under one key, and an account that was never given a ration under a key gets no Commit and no Install there (an empty ration counts as given). The host tells a key by gid, or by did (pid in kind 1) and tr together, and never by tr alone, since a dealer can copy a public key into its record: such a copy gets 0 of 10 Commits under the true key as built, and 10 of 10 where the host tells keys by tr alone.<sup>[measured](../code/experiments/attacks-earned/variants/earned-responses-ration.out); [test](../code/rime-earned/tests/host.rs)</sup> One public key under two descriptions thus has two rations. The clock of the ration never falls, is never fast and is not set by the network. A ration on Commit, at $`K`$ attempts for each, also serves, since each Open follows one Commit, and it bounds as well the draws that need no approval. Under a ration on Open alone nothing bounds the Commits. The bounds count them, and the figures take up to $`2^{68}`$. The transport rations Install too. At a thousand attempts per second for the whole party, the count lasts 557 years. No step ends a key whose ration is spent, and its stores still hold it, so that a later read counts as a corruption. The application therefore withdraws all approvals under gid, the group tells verifiers that the key has ended, and each party erases its store, its seed and their copies.
- *One act.* Open and Respond test and change a credit in one act, and no other step on this credit comes between. A state returns under cm in one act with its stored reply, and a request for cm waits until then. In the act that takes the state, the host looks again for a stored reply, and at Open and Reveal for the approval. A withdrawal is one act too. If it comes while a state is out, it erases this state as it returns, if the state is then bound to this set or message. A host files replies by gid and party.
- *Approvals.* The application approves each pair of gid and signer set before Open, and each triple of gid, context and message before Reveal. Both are filed ahead, by whoever approves. An approval is given for one description and serves only keys on it. Either it names did (pid in kind 1) beside gid, from the application's own copy of the description, and the host compares it with the record of the loaded key; or it takes its gid from the host's note for this description, which holds a published gid only once a string with this did in its record has passed Recover or Load under it. A gid from the group's channel alone does not serve, since a hostile group can publish the gid of another group's key and get approvals under it. An approval of a message may serve several sessions, and each can give up to four signatures: four sessions on row 1 gave 4, 3, 3 and 3 unlike signatures, and a fifth ask was refused.<sup>[measured](../code/experiments/attacks-earned/tests/earned_responses_approvals.rs)</sup> With no approval of the set the host does not run Open. With none of the message it erases the state, but only on a request of its account. When an approval is withdrawn, the host erases each state that is bound to this set or message. Whoever names new sets spends a party's time inside the act of Open, 8.48 s of one core on row 12 at 13 of 19.<sup>[measured](../benchmarks/designs/rime-earned.md)</sup>
- *Runs.* The host counts on disk all runs and started deals toward one key, over all descriptions that serve this end, and bounds them. It raises the count before each start of a run. A party counts and bounds its asks too, since each adds a term of ML-KEM. Each doubling costs a bit. Rows 1, 2 and 5 are level with a stock key for one run, and rows 9 to 17 keep ML-DSA-65's level up to $`2^{16}`$ runs on the lattice terms, while the terms of the key rise from $`2^{-124}`$ to $`2^{-108}`$, although (G1) admits $`2^{20}`$.<sup>estimated, for static corruption and $`2^{44}`$ attempts, on the prices of [the proof](../proofs/rime-earned.md#8-limits-of-the-claim) and [the margins](../security/margins.md#variants)</sup> A run is never copied or resumed. The marks of (S8) stop a run that is played again on the same disk, at the mark of round 1 or of the first round after the copy. They do not stop a twin on another disk or on one restored as at the copy, which plants a key on pieces and cuts a party out of a fixed set.<sup>[measured](../code/experiments/attacks-earned/tests/earned_keys_twins.rs)</sup> Nobody else writes or removes these marks, and the bytes of a message of key generation are secret until its mark is written ([the proof of a design](../proofs/signer-tries.md#4-in-the-proof-of-a-design); *Constant time* says what its signature may show). In kind 2, the host keeps a run that comes back from (V2), and drops each run that has not ended by a time that it set before the run, since a run holds the lasting seed. It drops a reply of a false length before the guard is formed, and rations the replies to a run that comes back. The test of length reads no guard, so a host that drops replies by length calls reply once on a run before it gives the run up. Entries of round 1 are signed under did alone, so the transport gives the coordinator only those of its run: at 3 of 5 a relay takes an entry of an earlier run in round 1, though not in round 2, and all five parties then refuse the next list.<sup>[measured](../code/experiments/attacks-earned/tests/earned_keys_twins.rs)</sup> In kind 1 the same holds for rounds 1 and 3, which are not signed. Mark and store reach the disk before the entry of round 8 leaves, and the store is named by gid and party and replaces nothing. The group publishes the gid that it uses, and does so only after all parties have reported that Recover or Load passed.
- *Descriptions in kind 3.* The application approves a description together with its use. A lasting seed serves one description, so a second key of a committee, or a second deal after a dropped one, takes new seeds and another serial. [A further file](../proofs/rime-earned-properties.md#61-several-descriptions-on-one-lasting-seed) proves the case of seeds that serve several descriptions, for static corruption, classical queries and an ideal link of a dealer, under four rules of the host. Two of them, (K1) and (K4), are the form of the duty *Approvals* that takes gid from a note, filed by description and place. The other two say what a party may erase and serve progress, and this file does not specify them for several descriptions. The group names the kid that it uses over the channel of the description, and a party erases its other strings of this description and its lasting seed, with all copies and backups and all its runs in flight, only after its own Load of this kid.
- *The five rounds.* The duties of [their section 5](glaze-keygen.md#5-what-the-caller-must-ensure) hold, except those on the name of a public key, on reservations, pools, the count of starts, listed sets, passes and the check. The application approves each start and raises the count of runs on disk first. A replayed run can load another share under the true certificate: on a restored disk and the same bytes, the share plus the cheater's offset loads, and seven honest shares no longer give the key, while new bytes, a raised count or a string that stands stop it.<sup>[measured](../code/experiments/attacks-earned/tests/earned_keys_twins.rs)</sup> Twins of all honest runs let a key be planted: at 7 of 10 one cheater forges beside twins of all nine honest runs, and nothing is forged with raised counts or with one run that has no twin.<sup>[measured](../code/experiments/attacks-earned/tests/earned_keys_twins.rs)</sup> The string is durable before the signature leaves, and is neither replaced nor dropped after a timeout. Until a party erases its lasting seed, this seed opens recorded runs, with all seeds dealt to its party. Beside $`T - 1`$ stores it gives the key, with no response, where its party deals no seed to holders alone: for 0.13% of the pairs of party and holders at 17 of 25 on groups of three, and 0.8% on groups of five. Since the cheaters pick their set, such a seed can give the key at once.<sup>[measured](../code/experiments/attacks-earned/tests/earned_keys_seed.rs)</sup> One party can keep a veto or widen the key, by false points to the $`N - T`$ parties to which it sends points, another shared vector or a vector added to its image, and nobody is named. At 7 of 10, none of the 36 sets without the author of a veto then holds the key, a set with it signs only if it mends its response, and a wider key signs on 8, 5 or 2 of 12 responses; one false point stops only the sets with its receiver, 28 of the 36.<sup>[measured](../code/experiments/attacks-earned/tests/earned_keys_veto.rs)</sup> So the group signs a trial string on several sets before it names a kid. The trial finds a veto only on sets without its author and can miss a wider key: on the ten cyclic sets the seven with the author sign and the three without it fail, and a wider key that signs on 8 of 12 responses passes.<sup>[measured](../code/experiments/attacks-earned/tests/earned_keys_veto.rs)</sup>
- *A deal.* A dealer deals once on a description. It runs in one process, is never copied or resumed, and hands out nothing before step 4 has passed for all parties. Its host writes a mark on did and raises the count in one act before step 4, and refuses where the mark stands, since old asks still verify after a crash or from a backup. With no mark, a second deal on the old asks gives two keys with 5 stores each, short of the 7 that sign; the mark stops it, but a backup from before the mark undoes it, so only the rule against copies bars that.<sup>[measured](../code/experiments/attacks-earned/tests/earned_keys_deal.rs)</sup> From this write the deal counts as started, and as a run. A repeat of steps 3 and 4 after a failure of either that is no fault belongs to the same process and passes under this mark. Once all parcels are formed, or a started deal has ended in any other way (after a crash, at the next start), the dealer erases all that K6 lists, with its fresh bytes and its lasting seed. Each of these secrets that lies on a disk is erased by [the rule on erasure](definitions.md#erasure). A kept parcel may be sent again as the same bytes. A party takes one deal for a description. An identity key signs in the context "rime-earned/deal" in steps 2 and 5 alone. A host that signs a caller's 64 bytes there lets the network put a link key of its own at the party's place and read its store. No part of $`\rho`$, sid or the salt of step 4 shows before a parcel, the record or kid leaves the dealer, and never if this step fails ([the bound for quantum queries](../proofs/rime-earned-deal.md#3-the-theorem) reads this). A repeat of step 4 starts only once the one before has failed. These are (D1) and (D3) of [the proof of the deal](../proofs/rime-earned-deal.md#1-the-two-games). The link key counts as the store while it lives and is never written, so a party that restarts between Ask and Take gets no store from this deal, and an old ask that is played again does the same to its party. Neither names anybody: on a deal that took the first ask the party waits on with no store, and on the second ask it loads.<sup>[measured](../code/experiments/attacks-earned/tests/earned_keys_deal.rs)</sup> Seals do not catch a slip inside the deal. A pair key or seed in a wrong store passes all tests, as K6 says: with one such changed line of the deal 10 of 10 parties take and load, and the cheaters hold a pair key or a seed of honest parties alone, while a repeated pair key is refused.<sup>[measured](../code/experiments/attacks-earned/tests/earned_keys_deal.rs), with the slip on [the pair key](../code/experiments/attacks-earned/variants/earned-keys-slip-pair.toml) or [the seed](../code/experiments/attacks-earned/variants/earned-keys-slip-seed.toml)</sup> A parcel that is formed on the coin of another opens that one, while all parties load: at 7 of 10 all ten load, six cheaters read a seventh store and forge, where as built they read none.<sup>[measured](../code/experiments/attacks-earned/tests/earned_keys_deal.rs), with [the slip on the coin](../code/experiments/attacks-earned/variants/earned-keys-slip-coin.out)</sup> No call compares these values, so such a slip counts as a corrupted dealer.
- *Stores in kind 3.* A party files its string under kid and $`i`$, replaces nothing, and holds the host key on its own disk before the string. Nobody else reads or writes either. The tag of a store has no key and finds faults only, so a changed share under true tags loads: with known values written in place of the share and both tags formed anew, the key followed in 5 or 6 releases beside $`T - 1`$ stores, in 5 of 6 cases.<sup>[measured](../code/experiments/attacks-earned/tests/earned_responses_masks.rs)</sup> One leaked pair key, a few responses with no mask, or one share under the weight of another set (40 responses at one pair of sets, a residue at others) can end the key beside $`T - 1`$ stores.<sup>[measured](../code/experiments/attacks-earned/tests/earned_responses_masks.rs); [measured](../code/experiments/attacks-earned/variants/earned-responses-weight.out)</sup> A lost store has no repair.
- *Faults.* On a sound build and store, no tag, no digest of draws or of memory, no check value, no second draw and, in kind 2, no test of the own coin or opening fails; the range test fails with a chance under $`2^{-250}`$, and a draw for a new set in kind 3 with a chance under $`2^{-109}`$. After such a failure, at a Recover, a Load or Open or inside a run, and after a seed with no place at any start or another fault that sections 5 to 8 name, the host ends all processes of the party with their states and keeps a lasting mark. A dealer's failure in step 4 is none of these, except for its guard, and nor is one in step 6, where a fault of the own build or memory shows as that of a false dealer and loses the store.

  **Stores and draws.** No message can make these tests fail, since Take tests Drawn before a parcel is filed, short of a false dealer's search for seeds on which a draw for a new set or the range test fails. With the chance of a failed draw raised to $`2^{-9}`$ and $`2^{-11}`$, 6 sets in 26 deals and 2 in 34 fail at one party after all ten parties took and loaded; about 120 draws of a deal serve such a search, so at $`2^{-119}`$ it takes near $`2^{112}`$ deals.<sup>[measured](../code/experiments/attacks-earned/variants/earned-keys-search-9.toml), [measured](../code/experiments/attacks-earned/variants/earned-keys-search-11.toml), scaled</sup> Nor can a message make a draw in a run fail, since the draw reads a secret seed or a salt that no party knows when it deals its seeds. In a run and its Loads all parties together draw under $`2^{21}`$ vectors, so some draw fails with a chance under $`2^{-98}`$, and in kind 1 all 64 draws of a party miss the check with a chance near $`2^{-180}`$.<sup>[draws counted in the crate](../code/rime-earned/runs/draw-counts.txt), at $`2^{-119}`$ each; the last estimated from the share in Table 14</sup>

  **Marks.** A false description can leave a seed with no place too, and a mark then bars the true start, unless the host has looked for its keys at the places of its role; a look at any offset is beaten.<sup>[measured](../code/experiments/attacks-earned/tests/earned_keys_marks.rs)</sup> So before the mark the host refuses a description that lacks the own public keys, whole at one place of its role. It compares a kept copy of the published bytes, since keys formed anew would test the seed with no mark: they read 512 of 512 bits of the seed, against 3 with a kept copy.<sup>[measured](../code/experiments/attacks-earned/tests/earned_keys_marks.rs)</sup> A reset between a failed test and this write undoes the stop (256 of 256 bits of a pair key read with the mark after the test and a reset, 1 with the mark first), so at a start, a Recover or a Load the mark is written before the test (Table 13).<sup>[measured](../code/experiments/attacks-earned/tests/earned_keys_marks.rs)</sup> The test runs only once the mark has reached the disk, and a host that cannot read the place of its marks makes no such call. In a session and in the later steps of a run or a deal the mark follows the failed test, so there a reset before the write still undoes the stop.<sup>sketch</sup> A person, and no automatic restart, clears the mark once a sound copy loads on a sound build, since blind writes under repeated starts read a secret bit by bit: at 7 of 10 on a dealt key, with no mark or an automatic clear they read 256 of 256 bits of a pair key, and beside six stores give a forgery after 11,441 starts, against 1 bit under the rule.<sup>[measured](../code/experiments/attacks-earned/tests/earned_keys_marks.rs)</sup>

  **Memory in sessions.** A rest from memory skips the tests on the store. A fault that exchanges two parties in the set under which it is kept would give a share under the weight of another set, so Formed tests the check value. With the test dropped, at 7 of 10 and beside $`T - 1`$ cheaters, one such fault shows $`\mathbf{s}_1`$ modulo 3, 5 or 7 in two responses, and three of them give the key.<sup>[measured](../code/experiments/attacks-earned/variants/earned-faults-check-value.out)</sup> The check value finds no fault that struck X or Z before they were kept, or that strikes the copy in a state. Because it is no hash, three flipped bits in two neighbouring values of X (bit 63 of one, bits 63 and 31 of the next) cancel whatever X is, and the test then accepts without regard to the share (47 of 48 attempts flagged, against 29 in kind 1 and 37 in kind 3) until the rest leaves memory.<sup>[measured](../code/experiments/attacks-earned/variants/earned-faults-in-sessions.out)</sup> A passing fault in the weight itself, where the share is formed, meets no such test: one exchange showed $`\mathbf{s}_1`$ modulo 5 in one response, and two exchanges at the factor $`-3/256`$ gave the key within 40 responses.<sup>[measured](../code/experiments/attacks-earned/variants/earned-responses-weight.out); [measured](../code/experiments/attacks-earned/tests/earned_responses_masks.rs)</sup> At 25 parties 108 of 13,800 single exchanges have a factor as wide, and at 10 parties none of 720.<sup>[computed](../code/experiments/attacks-earned/tests/earned_responses_masks.rs)</sup>

  Under pair keys that a fault has turned to zero, or a kind of secrets or, in kind 2, a kind of row that has turned into kind 1, a coordinator could read responses with no mask, so each step tests Paired.<sup>[measured](../code/experiments/attacks-earned/variants/earned-faults-paired.out)</sup> Paired finds a lasting fault in the row and the pair keys (in kind 1 in kappa<sub><i>i</i></sub>, in kind 3 in all that held reads), and none that passes inside the step: one key that turns to zero behind its read shows the response to $`T - 2`$ cheaters.<sup>[measured](../code/experiments/attacks-earned/variants/earned-faults-in-sessions.out)</sup> One changed word of the matrix at Commit can show a word of the transform of the answering share, to the coordinator alone in kind 1 and to $`T - 1`$ cheaters in kinds 2 and 3, if place and bit of the fault are known, so Open tests Shown.<sup>[measured with Shown dropped](../code/experiments/attacks-earned/variants/earned-faults-shown.out); [as built](../code/experiments/attacks-earned/variants/earned-faults-as-built.out)</sup> Shown is a sum and no hash: it finds each change of one word and each change of two of the low 32 bits of words, but four flipped bits in four words can cancel, and then show words of the share.<sup>[measured](../code/experiments/attacks-earned/variants/earned-faults-in-sessions.out)</sup> It finds no fault that has passed before Open, that comes after the Open of a session, that strikes both formings alike or that strikes did, pk or t0 before the group is formed. No step of the coordinator tests its group, and the sum reads neither the images of a fixed set nor the copy of matrix, tr and t1 that assembly reads, so a fault there can name an honest party.<sup>[measured](../code/experiments/attacks-general/variants/guards-roles.out)</sup> Another later fault shows only at a new set or a Load. No test sees a passing fault in a draw for a new set, or a fault in an installed file or in the tables of First, the grids, the filters and Admit. None after a Recover or Load sees one in the tables of Sample.

  A fault in did, tr, gid or the sizes of the matrix, one in $`i`$ after Commit, one in a value of the row that the host or (E1) reads before the step and one inside a step can show first as a wait or a refusal, which sets no mark and may name an honest party or the coordinator, or in the crate as a crash. So can a fault in a value of a run that its guard does not read, such as a kept entry, or one that strikes inside a step. Of a state, the steps after Open test the set alone, since in kinds 2 and 3 each other signer adds a mask. A fault that strikes both copies alike can pass this test and put another party in the place of a signer, and behind the first test of Respond it can also drop a party with its mask, so that $`T - 2`$ cheaters in the set, and for an exchange one outside it, read the response.<sup>[measured](../code/experiments/attacks-earned/variants/earned-faults-as-built.out); [measured](../code/experiments/attacks-earned/variants/earned-faults-in-sessions.out)</sup> One that strikes one copy inside a step drops no party from the list of the masks, by the test in step 14 (without it, one bit shows the response to $`T - 2`$ cheaters), but it can change the list of the tags, so that the tag of a cheater outside the set passes, or show as such a refusal.<sup>[measured](../code/experiments/attacks-earned/variants/earned-faults-masks-test.out); [measured](../code/experiments/attacks-earned/variants/earned-faults-in-sessions.out)</sup> One flipped bit in the place at which a step reads a pair key can pass too. It can mask a response with the key of another pair or, in kind 3 at the own place, with one that anybody forms, so that $`T - 2`$ cheaters in the set ($`T - 3`$ where two masks cancel) read it with no mask, or let a false tag pass (C9). Played, the response is read by 1 and 0 cheaters at 3 of 5 (at 0 the coordinator alone reads it) and by 5 and 4 at 7 of 10, and the false tag passes with one cheater in kind 2 and none in kind 3.<sup>[measured](../code/experiments/attacks-earned/variants/earned-faults-in-sessions.out)</sup> Each step tests that the key which it finds in its process bears gid, and a failure is a fault. A place past the list ends in a crash, a flip in the read for st gives the date of another key, and a flipped bit in the address of the key after this test can pass and mask a response with the pair keys of another key or, in kind 2, if that key has kind 1, let it leave with no mask; in kind 3 no response fits 19 bits, and none leaves.

  One fault that skips a nonce shows the answering share in one response, in kind 1 to the coordinator with no party corrupt, and in kinds 2 and 3 to the co-signers, who know their masks.<sup>[proof](../proofs/rime-earned-properties.md#what-stays-lost)</sup> Less the known masks the response is $`c'`$Z. This fixes Z over the integers in kinds 1 and 2, where $`c'`$Z lies over a hundred deviations inside the $`2^{19}`$ at which kind 2 wraps, and modulo $`p'`$ in kind 3, where $`p' \equiv 5 \bmod 8`$ makes each short nonzero $`c'`$ invertible ([Lyubashevsky and Neven](../references.md#ln17), Lemma 2.2). Played, one skipped draw at Commit gives the share in one response, after one struck Commit; on a fixed set of three, one such fault at each party gives the key with no cheater, and on pieces and groups $`T - 1`$ cheaters forge.<sup>[measured](../code/experiments/attacks-earned/variants/earned-faults-in-sessions.out)</sup> No step tests an approval that the host has filed, so a fault there can approve another string. No step tests a credit or the place at which it is read or written: one flipped bit can let responses leave with no charge or give another key credit with no Open. Played, 17 responses leave on 8 Opens that earn 6, the credit stands at 9 before and after a response, and another key gets 5 with no Open.<sup>[measured](../code/experiments/attacks-earned/variants/earned-faults-in-sessions.out)</sup>

  **Runs.** In a run, a fault in a value that no guard or second draw reads, such as a sum, shows at most as such a refusal, as a crash, or as a Load that fails after the certification has left, except in the cases that follow. No guard reads the vectors under a key check, in kind 2 their number and the verdict on their ranges and norms, their copy of the row, the tables of the filters or the hits, so a fault there can let a key pass that fails its check,<sup>[measured](../code/experiments/attacks-earned/variants/earned-faults-in-runs.out)</sup> and no Load runs the check again. A fault inside a step goes under the next guard, so one in the row can skip or loosen the key check: one bit of lv (kind 1) or nr (kind 2) loosens it, and nc of zero skips it.<sup>[measured](../code/experiments/attacks-earned/variants/earned-faults-in-runs.out)</sup> One in a sent point, the kept sum of points, the share or the image of the part in kind 3, which a run forms once, can pass all tests and leave a false share or a spoiled key that loads, or show a point with no cover. One in the holder sets, the own places, the sum of the dealt pieces or its image in kind 2 can pass all tests and spoil the key, or leave a dealt piece out of the key, which the $`T - 1`$ parties outside its set then hold whole.<sup>[measured](../code/experiments/attacks-earned/variants/earned-faults-in-runs.out)</sup> One in a seed, or in the secret from which a run draws, can pass all tests and show the piece, or in kind 3 the noise, the own copy, the whole part (the secret of the run in round 1) or, at $`h = 2`$, the pair key of two honest parties.<sup>[measured](../code/experiments/attacks-earned/variants/earned-faults-in-runs.out); [measured](../code/experiments/attacks-earned/variants/earned-faults-on-groups.out)</sup> Nothing tests guard at a mark of (S8) or as a message leaves, so a fault in a value that the mark reads, or in a mark that is kept, can take one message past it (in kind 1 a struck round at the opening also the certification, on a gid of its own). One in the own message of round 1 (in kind 2, in its first 64 bytes) that goes under a guard takes all later messages past their marks, which then stop no twin on the same disk.<sup>[measured](../code/experiments/attacks-earned/variants/earned-faults-in-runs.out)</sup>

  **Deals.** A fault inside step 4 of a deal before its guard is taken, or inside step 5, can pass. A key of the deal that turns to zero gives the key to anybody before its draws, and later opens stores to each reader of asks and parcels; a seed that does so in step 4 is public in a store that loads; and a link key that does so in step 5 stops the dealer, since the encapsulation refuses a blank key.<sup>[measured](../code/experiments/attacks-earned/variants/earned-faults-on-groups.out)</sup> Ask forms dz once. If a fault turns it to a known value before the link key is formed, the party still takes and loads, and each reader of its parcel has this party's store.<sup>sketch</sup> No guard reads the values Drawn, the class, the samplers or the kind of record that a dealer keeps, and a fault there moves no byte of a parcel, or ends in a refusal or a crash at the dealer, or in parcels that some or all parties do not take, with no mark.
- *Accounts.* The transport names the caller of each request. The host admits accounts from a list that it bounds, forgets none while the process lives, and files states and replies under their account. It bounds the length of a request before it hashes it (a longer one changes nothing), and bounds the states and the files of each account apart from those of the others, and its ration under each key that it may name. The bound on states holds the stock, the waiting state and $`\lceil D/K \rceil`$ more. The host sends the further Commits of an account to the process that holds the waiting state. A false name costs progress and no security: under it the credit stood at 0 of 16 and the reply was a wait, against 16 of 16 under the own name.<sup>[measured](../code/experiments/attacks-earned/tests/earned_responses_stalls.rs)</sup>
- *Waits.* The host never stores a wait. A wait does not renew the time of a state, so a host that drops idle states gives them longer than a refill and the time for replies together. The host hands a request only to a state of its account that waits for this step, since (E1) reads the length of whatever comes. After a start an account opens $`\lceil D/K \rceil`$ sessions before its first response. Sessions that open while the credit stands at $`C`$ earn nothing, so no stock serves a burst of more than $`C/D`$ responses: at $`C/D = 4`$, 14 asks got 4 responses.<sup>[measured](../code/experiments/attacks-earned/tests/earned_responses_stalls.rs)</sup>
- *Stalls.* A signer that flags and does not respond costs the others $`D`$ attempts of credit: at $`D = 4`$ four are spent, no signature comes and nobody is named.<sup>[measured](../code/experiments/attacks-earned/tests/earned_responses_stalls.rs)</sup> A false wait costs them $`\lceil D/K \rceil`$ sessions, two at $`D = 4`$ and $`K = 3`$. A second wait costs the coordinator its whole time for replies, and then the session ends.<sup>[test](../code/rime-earned/tests/host.rs); [test](../code/rime-earned/tests/credit.rs)</sup> In kinds 2 and 3 a false tag, flag or response names nobody.
- *Constant time.* The steps that the three files list run in constant time, and so do held, Paired, guard, check values, InRange, the division in e, all sums modulo $`p'`$ and, in kind 3, Root, Copy, Part, both roundings, Drawn, boxes, points, covers, masks of images, all steps on shares and tags, and the tests of a store. X, Z, their check values, keys of groups, roots and, in kind 3, the secrets of a store, each value of Copy, Part, Sum and Rest, the sum in a rest before its rounding, points and covers stay secret for ever. Credits, waits, the samples of a key check with their tries, the verdicts on fresh bytes, draws, shares, tags, keys, digests of draws, held, Paired, guard, check values and the range, and the places of refused values below $`p'`$ or $`q`$ may show. So may [the trace](../proofs/signer-tries.md#1-what-time-shows) of the ML-DSA-87 signer, which tests hints after the low bits. [The bound with traces in view](../proofs/signer-tries.md#4-in-the-proof-of-a-design) counts message and signature as shown from the call of this signer on, also before a mark is written, so a step calls it only once its tests on what came in, its key check and its Load have passed. Take opens no box before length and signature have passed, so it may show the test that refuses ([proof](../proofs/order-of-tests.md#3-dealt-keys)). It tests the tag before the range of the share: ahead of signature and tag, the verdict on the range of the share would give the share in about $`2^{19}`$ calls.<sup>[measured](../code/calc/security/rime-order-of-tests.py) on a model</sup>

## 11. Beside the proof

The tables of [the first file](rime-capped.md#11-beside-the-proof), [the second](rime-capped-any.md#10-beside-the-proof) and [the third](rime-capped-levers.md#10-beside-the-proof) apply, except for their lines on counts, clocks, slots, ledgers, stock pieces, the guard of a run and rows that are not defined there. The check here has 24 or 25 levels. The lines below are added to those tables and take precedence where two lines differ. Given that these tables list all departures, Lemma W7, Table W2 and Corollary W8 treat all lines at the levels of Theorem W6, also against quantum queries (at twice $`n`$). They add $`\epsilon_{\rm dep} = Q'_c 2^{-384} + n_0 2^{-255}`$ to $`\epsilon_{\rm once}`$ (under $`2^{-214}`$ at $`Q'_c \le 2^{68}`$ and $`n_0 \le 2^{40}`$) and, for a deal on the premises (D1) to (D5) there, the $`\epsilon_{\rm link}`$ of [the proof of the deal](../proofs/rime-earned-deal.md).<sup>[proof](../proofs/rime-earned-premises.md#departures-of-the-specifications)</sup>

| The proof | This file | Why the theorem holds |
|-|-|-|
| one suite byte | the suites 21 and 22, the form of section 6 and the version of section 7 | each names one kind (the row names the format), no other built form uses it under the same hash of a description (helpers ahead take the version 5 under Pingo's labels), and gid hashes it |
| a description names a row | also its digest | a further refusal on public values |
| rows of section 6, with $`M`$ and $`D`$ as printed or larger | constants of admission, levels and counts of their own, $`Z = 40`$, $`M`$ lower by about 0.001 on rows 1, 2 and 5 and by up to 0.0003 on rows 9 and 10, L″ = 85 on rows 9 and 10, and row 17 | the theorems take each row that meets their premises, none reads L″, and section 12 reads each term at these integers |
| rows on stock pieces, listed sets, a fixed set with no check, a cap with no credit | not defined here | |
| the test reads $`\theta`$ | it reads $`e`$, which is rounded up to a multiple of $`2^{20}`$ | $`e \le 0`$ just if $`\theta \ge 0`$, and the chance falls by under $`2^{-61}`$ more, inside $`d_0 = 2^{-57}`$ |
| on groups, a rest with no rounding | rounded to a multiple of $`2^{-10}/\mathrm{den}`$ | [Lemma W5 and Theorem W6](../proofs/rime-earned-premises.md#a-rounded-rest) at $`D'' = 2^{10}D'`$;<sup>proof</sup> section 12 reads the levels at $`\nu_z + \nu_\delta`$ |
| a bound of 20 deviations | den ⌈20 √R<i>b</i>⌉ on X | it is an integer at or above this bound, so no rest within the bound is refused ([Lemma W5 (c)](../proofs/rime-earned-premises.md#a-rounded-rest); in kind 2 the paragraph on row 12), and section 12 sizes the integers for it |
| a state of this process, party and key | a state at this seat | each such state has the seat, and by the duty *No copy* a state at this seat is one of this process |
| no test of a state | the steps after Open test its set, also against a second copy, and Respond the parties of its masks | a further refusal, which needs a fault, since the set passed (C1) |
| no test of keys or row in a session | Paired and the gid of the found key at each step | a further refusal, which needs a fault; its values never leave, and it passes on unchanged memory, so the proof drops it before Game 3 |
| no test of public values in memory | Shown, when a group is formed and at Open | a further refusal, which needs a fault; it reads public values and passes on unchanged memory |
| a failed Formed refuses the set | it also ends the process | a further refusal, at events at which Game 4 aborts or at failed copies that the game hands out |
| the adversary names any account | Commit refuses one that is not admitted | a further refusal on public values |
| any fresh bytes and date | Commit and the start of a run in kinds 1 and 2 refuse bytes of zeros, a start in kind 1 also bytes equal to the seed, and TakeUp the date 0 | further refusals; those on bytes come at events of chance $`2^{-384}`$ at Commit and at most $`2^{-255}`$ at a start, inside $`\epsilon_{\rm dep}`$ of [Lemma W7](../proofs/rime-earned-premises.md#departures-of-the-specifications) |
| the application approves $`S`$ on rows with no check | on all rows, and a withdrawal erases states | the same |
| $`n`$ is the length of the list | it is read from the length of the request | they are equal for each request that passes (C8′) |
| a short mask erases its attempt | it erases the state | no response leaves, and nothing is taken off |
| a party keeps rests | for 64 sets, each with a check value, and each state holds its own; a new rest is refused unless its key has this gid | a rest is a function of store and set; the value never leaves, and both tests pass on unchanged memory, so the proof drops them before Game 3 |
| the check draws fit challenges | 256 tries, under a label for each $`2^{20}`$ samples | the inputs of F differ, and a sample that runs out counts at each level |
| in kind 1, a host that marks rounds | (S8) | a further refusal, which needs repeated fresh bytes or a copied run |
| in kind 2, a digest of the draws | a digest of the digests of the vectors | the model hides the store, and honest draws repeat |
| the keys enter F alone, and Formed tests nothing of memory but the tag in kind 3 | held also hashes keys, in kind 1 the piece, in kind 2 the row, seeds, kept vectors and lists, and in kind 3 the row and the class; Load forms it from a second derivation (in kind 2 step 22 does so too), and in kind 1 draws twice; in kind 3 Formed repeats the tests on share and pair keys | the value never leaves, and each test always passes on unchanged memory, so the proof drops it before Game 3 |
| the last round and each load draw all vectors | a later set may draw them again | a draw is a function of its seed, so no draw that passed fails later |
| a private, authenticated link of the dealer, with one keyed tag | Ask, Deal 5 and Take | the theorem takes the link as ideal; on the duties of section 10 ((D1) to (D5) of the proof), this form adds once, for classical queries, $`g Q_{\rm ask}`$ terms of ML-KEM-1024 with no decapsulation (and $`2^{-174}`$ for each), since an old ask still verifies, $`g + 1`$ of ML-DSA-87, and $`Q_h 2^{-256} + Q_h^2 2^{-512} + N^3 2^{-257}`$<sup>[proof](../proofs/rime-earned-deal.md#3-the-theorem), Theorem 2 (a); (c) for quantum queries</sup> |
| the application names the use and the dealer | both stand in the description, with a serial | did hashes them, and each call refuses the other use |
| the keyed tag is a duty of the host | each Load tests it, under a key that the host hands in | it is the test under Load in [Table B on the key](../proofs/glaze-group-keys.md#2-the-key), which the proof takes over, with a byte for the use |
| Keys tests Drawn, once after a load | each Load does, and so does Take | one of the allowed times, and it reads no signer set of a request; at Take a further refusal, which the parcel of an honest dealer passes on a sound build |
| no guard at a dealer | one over the values that Table 10 lists | the values never leave, and the test passes on unchanged memory, so the proof drops it as it drops held |
| K4 takes fresh bytes that are not zero | also unlike the seed; the record passes the tests of a reader before a hand-out; Draw(4, ·) and Draw(5, ·); K4 runs on H("deal-bytes", [did, seed, bytes]) | the test of the record fails with chance under $`2^{-216}`$, and a try under $`2^{-101}`$ ([Lemma 3](../proofs/rime-earned-deal.md#4-a-try-passes)); a further refusal on the bytes; deal-bytes, Draw(4, ·) and Draw(5, ·) are paid inside the $`Q_h^2 2^{-512}`$ of the link's terms (Theorem 2) |
| wait has one form in bytes | a hash of its request | a public function of values that the adversary holds, under a label of its own |
| a second wait ends the session | it is dropped, and the session ends when its time for replies has passed | the coordinator is free in the game, it asks no third time, and the timeout bounds the session |
| any seed in kinds 1 and 2; a failed draw ends a run | a seed of zeros is refused; a failed draw, a guard that fails, or in kind 2 a failed (V4) or (V5) on the own body, also before it leaves, ends the processes of the party too | further refusals, at an event of chance $`2^{-256}`$ or less, inside $`\epsilon_{\rm dep}`$ of [Lemma W7](../proofs/rime-earned-premises.md#departures-of-the-specifications), at one at which the run ends as before and at one that needs a fault (repeated tests by its type (T2), ends of processes by (T3)); guard never leaves and passes on unchanged memory, so the proof drops it before Game 3 |

## 12. Errors, sizes and vectors

**Errors** are bounded in [Lemmas D2 to D6](../proofs/rime-earned-premises.md#draws-and-programs). As logarithms of Rényi divergences of order $`2^{14}`$ they are at most $`2^{-85.7}`$ for Round on both coarse grids, $`2^{-84.6}`$ on the fine grid, $`2^{-93}`$ for a value of First, or of Sample in kinds 1 and 2, and $`2^{-74.6}`$ for one attempt (the kept try and the refinement; [Lemma D3](../proofs/rime-earned-premises.md#draws-and-programs), [computed](../code/calc/variants/earned_draws_bounds.py)), where the proof allows $`2^{-59}`$. Copies in kind 3 are those of [the key on small groups](glaze-groups.md), at its variances. Accept lies under $`e^\theta`$ by less than $`2^{-60.9}`$, and Admit's product under the full determinant by about 0.01 in the logarithm. $`\nu_\delta`$ is $`3.3 \cdot 10^{-5}`$ for the rounded rests in the check of row 5, and under $`2 \cdot 10^{-7}`$ in kind 3. W stays under $`2^{39}`$ in size, $`e'`$ under $`2^{112}`$, $`e'/\mathrm{den}^2`$ under $`2^{106}`$ and the test of norms under $`2^{105}`$. A new row needs what the three files ask, all conditions of Lemmas D2, D3 and D5, and (F0) as $`\lfloor (2^{19} - 1)/\mathrm{nl} \rfloor (\mathrm{nk}\,M - \mathrm{ng}) \ge 1`$, or at the larger number of draws that its price names (else it keeps the premise $`p_{\rm fit} \ge 2^{-11}`$), with nc < $`2^{40}`$, m ≤ 41, nb2 from 10 to 15 in kind 1, ng ≤ nl ≤ 4,096, $`T \le 32`$, an odd part of den under $`2^{16}`$ and $`C \ge \max(K, 4D)`$.<sup>[proof](../proofs/rime-earned-premises.md#draws-and-programs); [computed](../code/calc/variants/rime_earned_integers.py)</sup>

**Public chances.** On all rows $`Jp_{\rm ok} \le 4`$, $`\epsilon_1 \lt 2^{-2900}`$, $`\epsilon_{\rm n} \lt 2^{-68}`$, the terms of the key lie under $`2^{-124}`$ at $`Z = 40`$, $`\varepsilon_2 \lt 2^{-452}`$ at $`Q_h = 2^{128}`$, and the clipped mass at $`\nu_Z`$ is under $`10^{-6}`$. A nonce is kept with chance 0.16 or more, and Digits runs out with chance under $`2^{-160}`$. Of 200,000 sampled $`c'`$, 21.7% passed on ML-DSA-65, 21.3% on rows 9 and 10 and 6.4% on rows 12 to 17.<sup>[computed](../code/calc/variants/rime_earned_integers.py); shares on a sample</sup> [A count on 2<sup>24</sup> strings](../proofs/rime-earned-premises.md#the-share-of-fit-challenges) puts $`p_{\rm fit}`$ at 0.0205, 0.0246 and 0.0074 or more, with an error chance under $`2^{-128}`$ if the strings are read as uniform and the table of SampleInBall is balanced. The theorems ask no bound on it, since each row meets (F0) there at $`2^{19}`$ draws. At these values a list holds fewer than ng fit candidates with chance under $`2^{-15}`$, and some sample of one party's key check runs out with chance under $`2^{-59}`$.<sup>[computed](../code/calc/variants/rime_earned_integers.py)</sup>

| row | $`m_0`$; $`\ell_{\rm c}`$ | $`M`$ | mean $`\nu`$; $`\nu_Z`$ | $`\chi\nu^2`$; $`\Omega_0`$ | admitted | pass | $`a`$; $`R`$ | bits lost: MLWE; ST with the flip | lenA; lenB | attempts; responses | earned over spent | kB sent; received | rounds after the message |
|-|-|-|-|-|-|-|-|-|-|-|-|-|-|
| 1 | 1; 0 | 1.396 | 0.0488; 0.0759 | 170; 198.2 | 0.998 | 0.86 | 16,384; 64 | 0.99; 3.7 | 1,632; 125 | 28.3; 1.17 | 1.28 | 54.2; 58 | 7.5 |
| 2 | 1; 0 | 1.444 | 0.0556; 0.0851 | 180; 209.6 | 0.998 | 0.86 | 16,384; 64 | 0.99; 2.7 | 1,711; 125 | 207; 1.41 | 1.21 | 384; 390 | 7.5 |
| 5 | 1.856; 9 | 1.529 | 0.0576; 0.0909 | 180; 227.0 | 0.995 | 0.96 | 16,384; 64 | 0.99; 2.5 | 1,610; 117 | 28.6; 1.21 | 1.24 | 54.7; 56 | 7.6 |
| 9 | 1; 0 | 1.213 | 0.0291; 0.0470 | 150; 177.7 | 0.999 | 0.86 | 1,024; 32 | 1.99; 4.5 | 2,287; 231 | 38.8; 1.22 | 1.28 | 104; 111 | 7.7 |
| 10 | 1; 0 | 1.145 | 0.0203; 0.0333 | 140; 165.1 | 0.999 | 0.86 | 512; 32 | 2.00; 5.1 | 2,287; 231 | 14.2; 1.18 | 1.34 | 41.6; 48 | 6.9 |
| 12 | 2.228; 17 | 1.264 | 0.0264; 0.0419 | 180; 227.3 | 0.995 | | 512; 32 | 2.00; 6.3 | 2,287; 170 | 30.9; 1.20 | 1.22 | 83.2; 87 | 7.4 |
| 13 | 2.940; 17 | 1.299 | 0.0294; 0.0470 | 175; 221.8 | 0.995 | | 1,024; 32 | 2.00; 4.7 | 2,287; 174 | 47.8; 1.29 | 1.23 | 125; 129 | 7.3 |
| 14 | 2.737; 23 | 1.321 | 0.0318; 0.0509 | 180; 230.9 | 0.994 | | 1,024; 32 | 1.99; 4.2 | 2,287; 230 | 193; 1.38 | 1.22 | 493; 500 | 7.8 |
| 17 | 3.599; 23 | 1.361 | 0.0354; 0.0569 | 175; 222.3 | 0.995 | | 2,048; 32 | 2.00; 5.7 | 2,287; 190 | 377; 1.60 | 1.20 | 943; 948 | 7.5 |

**Table 14.** The rows in the terms of the proof, at $`2^{44}`$ attempts of each party, and costs per signature and signer with no wait and with spare sessions ready for the repeats.<sup>[computed](../code/calc/variants/rime_earned_integers.py) on the prices that the proof prints; costs estimated on the proof's rates of Combine</sup> The column admitted is [simulated](../code/calc/variants/rime_earned_maker.py) on 400,000 pairs a row, with errors near 0.0001. The column pass rounds down the shares from the fitted model of the counts, which is good to about 0.004 and gives 0.864, 0.862, 0.964, 0.867 and 0.864 on rows 1, 2, 5, 9 and 10 after one error of its draws is taken off. The whole simulated checks given below the table support the column. The costs take the share of attempts that get an offset as 0.975. A count [in the crate](../code/rime-earned/tests/named.rs) gives 0.9815 ± 0.0007 ([35,508 of 36,178](../code/rime-earned/runs/named.txt), on the stored file), and at that share the bytes sent and received fall by about 0.5%. All other columns are computed. Received bytes leave out ctx and msg, and Expire (64 B), which come once for each used session. Pass is the share of draws that pass the check in kind 1, and of runs in which all rests of all parties pass on row 5. Earned over spent divides the attempts that honest runs open for a response by $`D`$.

On rows 1 to 14, widths, grids, filters, picks, $`K`$ and $`D`$ are those of the proof's Table 6, but for L″ = 85 on rows 9 and 10, where Digits would refuse a third of its bytes at 87 and 88. The rows admit more pairs than that table, at nearly the same $`M`$, and a session has no slots, so rows 1 to 14 send about 1 to 3.5% less.<sup>[computed](../code/calc/variants/rime_earned_integers.py)</sup> Weights in steps of $`2^{-12}`$ raise $`m_0`$ on row 12 from 2.223 to 2.228. The counts of Table 8 come from [simulated checks](../code/calc/variants/rime_earned_maker.py) of 512 keys for each row, with 2.04 billion pairs on row 5, 1.53 billion on rows 9 and 10, and 10 million on rows 1 and 2. Rows 1 and 2 take the shape of the tail from row 5. On each row, the fit reads the last four to six levels on a parabola that extends the simulated tail.<sup>estimated by simulation</sup> Whole simulated checks extend no tail. They pass 0.875 ± 0.006, 0.873 ± 0.005, 0.866 ± 0.006 and 0.866 ± 0.006 of the draws on rows 1, 2, 9 and 10 (64, 64, 96 and 96 directions of normal keys, each on all nc samples and weighed over all lengths). On row 5 they pass at least 0.964 ± 0.002 of the runs (256 directions, a union bound over 840 rests).<sup>[estimated by simulation](../code/calc/variants/rime_earned_whole_checks.py)</sup> An error in the counts moves the share that passes, and with it the bits lost, and not the theorem.

**Vectors.** [The crate's vectors](../code/rime-earned/vectors) pin single functions on each row of section 3, shares on replicated pieces up to 13 of 19, and six whole runs on rows 201 to 206, with key generation of each kind, waits and restarts. They also pin six keys on rows 211 to 216, with the marks of a fixed set. Long values are stored as the first 32 bytes of their SHAKE256 digest, and a round as the digest of the joined digests of its messages. The indices of Refine are stored, since this file leaves the search to the coordinator. [A second program in Python](../code/rime-earned/reference) follows this text and computes all lines again; it is not independent of the crate. It omits the host, seats, held, Paired, the test of the gid of the found key, Shown, guard, check values, the test on the set of a state, the last test of the digest of the row (at Recover in kind 1, at Load in kind 2), the tests on received values in key generation, the Load before the certification and the second draw of a Load in kind 1, the tests of the own coin and opening in kind 2 and, in kind 3, the rest of line 1 of Keys and the second draws of (G5), none of which moves a byte. Its controls change one input of each file and must give a different result, and in each run a number of changed values end at the test that this file names.
