# Ogive: specification

Ogive is a threshold signer targeting an unmodified ML-DSA-65 verifier, for groups where at most one party is corrupt. A signature involves three signers, or else two pairs of parties with one pair drawn from each of two [teams](#4-keys) (a team and its complement split the parties, and the parties of a team hold one piece of the key). Counted from the message, three signers need roughly 3.2 rounds, and two pairs roughly 3.2 in the form pairs or 2.2 in the form slots. Here Ogive's steps are specified down to the byte, for implementers and as a reference for checking code. [The page](../ideas/test-hidden/ogive.md) describes the construction and [proofs/ogive.md](../proofs/ogive.md) holds the theorems. [proofs/ogive-as-specified.md](../proofs/ogive-as-specified.md) gives their form for these steps, [proofs/ogive-integers.md](../proofs/ogive-integers.md) bounds the errors of the integer programs, and [code/ogive](../code/ogive) contains the code. Notation and encodings are taken from [Rime's specification](rime.md), as are the functions Sample, Piece, KeyCheck, Cell, Steer, Combine and Accept.

## 1. Overview

The parties number $`N`$. Throughout the lifetime of a key no more than one of them is corrupt. The coordinator, which relays every message, may also be corrupt. A party's *host* is the machine or program, with its store and all processes on that store, running it. A *form* remains fixed for the lifetime of a key.

| Form | Who takes part | Test | Rounds for a list |
|-|-|-|-|
| three | any three parties | one joint test on the counts of three pairs | List, Score (once for each stage), Release |
| pairs | two parties of each of two teams | Rime's test in each pair | List, Flags (once for each stage), Call |
| slots | the same | the same | List, Answer |

A *group* is a pair of parties who draw one nonce from one [stream](../terms.md#streams), pseudorandom output that the two of them compute from their pair key. Each request names the participating set $`S`$ and, within it, $`T`$ *approvers*. The remaining members of $`S`$ are *helpers*, which answer without giving an approval. Each party keeps a single 32-byte seed. Its keys and pieces are derived from this seed together with public recovery data. Across restarts, its host retains the following: the trusted description, the recovery data, the party's number, the key's published identifier gid, approvals together with their uses, the counts of key generations and of lists that it caps and, if it hedges its tosses, a key and a number for this use (section 14). All signing state resides in the memory of a single process, its *keeper*.

| Phase | Rounds | What happens |
|-|-|-|
| Key generation | 4, then a certification | As in Rime, on the pieces of the form. |
| Pool | 31 or 32 (three), 1 (pairs, slots) | $`S`$ fixes fresh streams for its groups. Three signers also make *kits* by MPC on bits. |
| Block | 2, then a delivery | Up to 64 commitments open before any message, and their attempts become *free*. |
| List | 3 or 2, and one for each further stage | A late coin fixes the challenges, places are tested in order, the first pass is released, and all later places become free again. |

On the first check that fails, a party *aborts*. The step then sends nothing, and the state that it took no longer exists.

## 2. Conventions

**Encodings.** Integers are little-endian. A party, a set of parties (with bit $`i - 1`$ for party $`i`$), an index and every count that enters a hash take 2 bytes, written le(x), and le(x, m) has m bytes. A *string of bits* is written from the lowest bit of its first byte on, each value with its lowest bit first, and the unused bits of the last byte are zero. A decoder refuses every other length or padding. A *word* is 8 bytes of a stream, read as an integer, and bit(x, e) is bit $`e`$ of x. The *name* of a pool or a list is the first 16 bytes of its digest pid or d1. A vector of 1,280 or 1,536 values is read polynomial by polynomial, and its *halves* I and II are the first and the last 640 or 768 values.

**Hashing.** HK and F are Rime's. Each part of an input carries its length, and the output has 64 bytes unless a length is given.

```text
H(tag, parts, size = 64) = framed("ogive/" || form || "/" || tag, parts, size),   form = three, pairs or slots
purposes of F:  ID = 1, TAG = 4, PIECE = 7, POOL = 17, GATE = 18, SEAL = 19, LINK = 20
k_G = F(kappa_G, POOL, 0, pid)[0..32],   for the pair key kappa_G of the two parties of G
Stream(G, tag, parts) = H(tag, [k_G, pid, le(G), parts...]),   read as far as a step needs
mu = SHAKE256(SHAKE256(pk, 64 bytes) || 0 || len(ctx) || ctx || msg, 64 bytes),   as in FIPS 204
```

Here did is the hash of the group description, which Rime's specification calls pid. In this file pid names a pool, and gid names the key. kappa_i is the own key of party $`i`$, and kappa_il the key of the parties $`i`$ and $`l`$.

**Places and groups.** Requests and replies are listed by *place*. Three signers stand at the places 0, 1, 2 in increasing order. Places and groups are numbered modulo 3: group $`g`$ holds the places $`g`$ and $`g + 1`$, so place $`p`$ *leads* group $`p`$, *holds* group $`p - 1`$ and *lacks* group $`p + 1`$. Among two pairs, the places 0 and 1 hold the two parties of the team of party 1, and the places 2 and 3 the other two, each pair in increasing order. Group 0 holds the places 0 and 1, and group 1 the places 2 and 3. The *mate* of place $`p`$ is place $`p`$ xor 2. The *partners* of a place are the places that share a group with it, in increasing order. In hashes a party enters by its number and a group by its set.

**Responses** are taken modulo the prime $`p' = 2^{20} - 3`$. pack20 writes 640 values at 20 bits each, in 1,600 bytes, and its decoder refuses a value of $`p'`$ or more. Mask(x) reads 6,400 bytes of the output x as 640 integers of ten bytes, each modulo $`p'`$.

## 3. Rows

A description names a row by its number. A nonce has the variance $`32V`$ in its first part and $`V`$ in its second, and hid serves Steer. On a row with $`L \gt 0`$, images lie on a grid of $`16L`$ points; on the other rows they are sent as 1,024 cells. The *modulus* $`m`$ is $`16L`$ or 1,024. Gaussian pieces have the variances vp1/256 and vp2/256.

**Table 1.** Three signers. The grid of scores has $`2^g`$ steps in $`\ln 2`$, the circle has $`\mathsf{G} = 2^{\mathit{bits}}`$ values, $`\mathsf{lo} = 2^g a`$, $`B = \mathit{bnd}/10^4`$ and $`\Lambda = \mathit{level}/10^3`$.

| Row | N | pieces (vp1, vp2) | V/10^5 | hid | L | g | bits | a | bnd | level |
|-|-|-|-|-|-|-|-|-|-|-|
| 1 | 3 | stock | 1296 | 20000 | 0 | 3 | 6 | 2 | 781 | 1303 |
| 2 | 4 | stock | 1296 | 20000 | 0 | 3 | 6 | 2 | 832 | 1381 |
| 3 | 5 | stock | 1296 | 20000 | 0 | 3 | 6 | 2 | 877 | 1450 |
| 4 | 3 | 13994, 571 | 1230 | 19500 | 0 | 4 | 7 | 2 | 566 | 919 |
| 5 | 4 | 13994, 571 | 1296 | 20000 | 0 | 3 | 6 | 2 | 585 | 1005 |
| 6 | 5 | 13994, 571 | 1296 | 20000 | 0 | 3 | 6 | 2 | 616 | 1052 |
| 7 | 3 | stock | 1333 | 20000 | 32 | 3 | 6 | 2 | 769 | 1284 |
| 8 | 4 | stock | 1333 | 20000 | 32 | 3 | 6 | 2 | 820 | 1362 |
| 9 | 5 | stock | 1333 | 20000 | 32 | 3 | 6 | 2 | 864 | 1430 |
| 10 | 3 | 13994, 571 | 1268 | 19500 | 32 | 4 | 7 | 2 | 558 | 907 |
| 11 | 4 | 13994, 571 | 1268 | 19500 | 32 | 3 | 6 | 2 | 592 | 1015 |
| 12 | 5 | 13994, 571 | 1268 | 19500 | 32 | 3 | 6 | 2 | 623 | 1062 |

**Table 2.** Two pairs, in both forms. V, lnMZ, nom, tilt, off and nb are those of Rime's rows for 2 of 2, in suite 1 and in suite 5.

| Row | pieces (vp1, vp2) | V/10^5 | hid | L | lnMZ/10^6 | nom/10^3 | tilt | −off | nb |
|-|-|-|-|-|-|-|-|-|-|
| 13 | stock | 2228 | 21372 | 0 | 6652 | 18950 | 32 | 32711544669 | 5 |
| 14 | 14689, 557 | 2100 | 20765 | 0 | 4565 | 8840 | 36 | 40888982674 | 6 |
| 15 | stock | 2228 | 21109 | 22 | 6652 | 18950 | 32 | 32711544669 | 5 |
| 16 | 14689, 557 | 2100 | 20494 | 24 | 4565 | 8840 | 36 | 40888982674 | 6 |

Steer takes the row's hid. It drops a challenge with fewer than 49 terms among two pairs, and keeps it among three signers, where Combine then gives nothing. The bound of its filter is 1,250 for three signers, in the form of [the all-live signer](all-live.md#6-a-session), and Rime's 2,048 for two pairs.

## 4. Keys

**Description.** A *description* is the version 3, the form (0 three signers, 1 two pairs in three rounds, 2 two pairs in two rounds), the number of the row, $`T`$, $`N`$ and the length of a name, in one byte each, then a set *team* (2 bytes), the name and the $`N`$ identity keys in order. Its hash is did = HK("description", [description]). A key serves one form and one row for life. Each *block* $`U`$ indexes a piece $`\mathbf{s}_U`$, which the parties outside $`U`$ hold and the least of them deals.

| Form | Rows | (V1) also tests | Blocks, in increasing order | Keys of F |
|-|-|-|-|-|
| three | 1 to 12 | $`N`$ is the row's, $`2 \le T \le 3`$, team = 0 | the $`N`$ sets of one party | from seeds |
| pairs, slots | 13 to 16 | $`4 \le N \le 16`$, $`2 \le T \le 4`$; team lies in 1 to $`N`$ and holds party 1; team and its complement have two parties or more | team and its complement | from a root and ML-KEM |

**Key generation, Check, Recover.** These are [Rime's](rime.md#5-key-generation), with did for pid, the blocks for the sets of $`T - 1`$ parties, the prefix of this file in H, and no option. Three signers take the changes for [keys from seeds](rime-variants.md#4-keys-from-seeds-and-repair), with no repair. In (V1) and (V10), the tests of these bases on version, suite, row and $`N \gt T`$ give way to these: the version is 3, the form is one of the three with one of its rows, and the tests in the table above hold. Check takes the description that the caller trusts, refuses data that hold another, and tests the signatures before it reads images or forms the matrix. No signature verifies under a [blank](definitions.md#blank-keys) identity key. A box has 32 bytes for each held seed, after the root and $`N - 1`$ pair keys among two pairs, so teams of any size have boxes of one length. Three rules are new or fixed here.

- Piece takes one draw (the byte 0 in its label), also on Gaussian pieces. These come from Sample(key, PIECE, label) at the row's variances.
- A call refuses a seed of 32 zero bytes, and a run refuses fresh bytes that are zero or equal to the seed.
- (V9) is the test below. A party shows only whether all its shares pass.

```text
Triple(S, m) = 3 s_(m) + the sum of s_(u) over u outside S,   for three signers, m in S, and s_(u) the piece of the block {u}
(V9), three:   Passes(Triple(S, m)) for each set S of three parties that holds i, and each other m in S
(V9), pairs:   KeyCheck(Scale(s)) of Rime with the row's nom, tilt, off and nb, for the one held piece s

Passes(x):
1  a = sum of x_l x_l* over the first part + 32 sum of x_l x_l* over the second part
2  room = 288 bnd^2 (V - 1183^2) - 49 10^8 a_0
3  return room >= 0 and room^2 >= 4 1250 10^16 (a_1^2 + ... + a_127^2)
```

On all rows the coefficients of a triple lie under $`2^{9}`$ in size. If room is not negative, $`a_0 \lt 2^{23}`$ bounds each $`a_j`$, and both sides of line 3 stay under $`2^{120}`$. Where Rime would draw a piece again, an Ogive key generation ends at (V9). Over 1,000 runs a row, honest runs end there in 0.6 to 2.0% of cases on rows 1 to 12 (1.1% pooled), 1.9 and 1.5% on rows 13 and 15, and 18.5% on rows 14 and 16.<sup>[measured](../code/ogive/examples/key_rate.rs)</sup> The busiest party sends 23,638, 29,974 and 36,374 bytes among three signers at $`N`$ = 3, 4 and 5, and 21,078 among two pairs at $`N = 4`$.<sup>[measured](../benchmarks/designs/ogive.md#bytes-keygen-t2-n3-f1-form-three-signers-pool1024-block24)</sup> The recovery data take 35,657, 47,612, 59,631 and 39,420 bytes, for a name of four bytes, and a party stores them with its seed of 32 bytes.<sup>[measured](../benchmarks/designs/ogive.md#store-t2-n3-f1-form-three-signers-pool1024-block24)</sup>

## 5. Nonces and images

Attempt $`j`$ of a pool has one nonce for each group. Here toss is the second toss of the pool among three signers, and pid among two pairs.

**Nonces on cells.** Nonce(G, toss, j) is Sample at the variances 32 V and V, on the first 320 blocks of 136 bytes of Stream(G, "nonce", [toss, j]). Its value w is its image mod $`q`$.

**Nonces on a grid.** A row with $`L \gt 0`$ has m = 16 L points (the N of Rime's grids) at the step D = 523,776 / L, and point $`k`$ lies at gp(k) = k D + k // m on the integers. Round is that of [Rime under two counts](rime-capped.md#4-samplers) on its coarse grid (e = 1), with mul, Exp, Signed and Side as there, and with these changes. KAP = 2^155 // (2 V) and sh = 28, so $`\kappa = 1/2V`$. The number h is the least with (h D)^2 ≥ 144 V. A coin has 14 bytes, and Side gives out[i] = w >> 15. First is that file's First at the variance 32 V.

| Rows | V | L | D | h | c | draws kept |
|-|-|-|-|-|-|-|
| 7 to 9 | 133,300,000 | 32 | 16,368 | 9 | 10,431,884,462,742,158,593 | 0.85 |
| 10 to 12 | 126,800,000 | 32 | 16,368 | 9 | 10,695,208,508,771,563,893 | 0.76 |
| 15 | 222,800,000 | 22 | 23,808 | 8 | 11,728,001,769,879,543,431 | 0.27 |
| 16 | 210,000,000 | 24 | 21,824 | 8 | 11,079,237,579,241,571,114 | 0.60 |

The constant c is $`\lfloor (1 - 2^{-20})2^{64}/\sum_{k \in \mathbb{Z}}e^{-k^2D^2/2V} \rfloor`$.<sup>[computed](../code/calc/variants/ogive_grid.py)</sup>

```text
Nonce(G, toss, j):  for r = 0 to 1023:
1      y = First(Stream(G, "first", [toss, j, r]));   take the next r if it fails;   u = A y mod q
2      for s = 0 to 5:  b = Stream(G, "round", [toss, j, r, le(s, 1)]), 3,584 bytes
                        k[p] = Round(u[p], b[14 i .. 14 i + 14]) at each place p = 256 s + i;   take the next r if one fails
3      return the nonce (y, gp(k) - u) and its value w = k mod m
   fail
```

The numbers j and r take two bytes, and among two pairs pid stands for toss. The number of draws and the row at which a draw ends may show.

**Parts.** Let $`\mathbf{a}_G`$ be the value w of the nonce of group $`G`$. Part is what a place sends before its pad, Add joins the parts of all places, and Opened turns a sum into a vector modulo $`q`$.

```text
[x] = Cell(x mod q) on cells, and x mod 16 L on a grid;     all parts are taken mod m
Part(p), three:   p = 0: [a_0^I + a_2^I] - [a_2^II];   p = 1: [a_0^II + a_1^II] - [a_1^I];   p = 2: [a_1^I] + [a_2^II]
Part(p), pairs and slots:   [half I of a_G] at the places 0 and 2,   [half II of a_G] at the places 1 and 3
Add(x_0, x_1, ..) = (x_0 + x_2, x_1 + x_2) for three,   (x_0 + x_2, x_1 + x_3) for pairs and slots
Opened(x) = ((2 x + 2) q >> 11) mod q on cells,   x (2 gamma_2 / L) on a grid
```

**Halves as bytes.** Enc writes 768 values below $`m`$, and Pads reads a pad for each of $`K`$ such halves from a stream, in turn. For $`m`$ = 1,024 and 512 a half travels as pack(v, 10) or pack(v, 9), in 960 or 864 bytes, and its pad is the next string of this length, read in the same way. For L = 22 and 24 a value is L a + b with a < 16 and b < L. The half is pack(a, 4), then the digits b in groups of g, with g = 13 in 58 bits or g = 5 in 23 bits. A group is the integer in base L with its first digit lowest. The last group holds the 1 or 3 digits that are left, in 5 or 14 bits. Groups follow one another with no gap, lowest bit first, and the half takes 813 or 826 bytes. A decoder refuses a group of n digits at L^n or more and a set bit after the last group. A pad reads the next 1,484 bytes. The first 384 give a, read as pack(a, 4), and the digits b are x mod L for the first 768 bytes x below 242 or 240 among the other 1,100. If there are fewer, the step aborts. Which bytes are refused may show.

## 6. The score

Three signers compute one *count* for each own group and each place of a stage, and both holders of a group must reach the same integer. Here wt(a, b) is the inner product of the first parts plus 32 times that of the second parts. The share is X = Triple(S, m) = $`3\mathbf{x}_G`$, with no Scale, and (V9) has tested it for both own groups. Noise runs at Commit, beside the nonce, on the streams and toss of the attempt's own pool, and its failure ends this pool. All inputs but the row and c are secret, and each step runs in constant time. Only the bit that a draw failed opens.

```text
RL  = 245461841629398282873184673143046618760        2^127 / ln 2, rounded down
RS  = 177063290163490348481642059157802705261        2^126 / ((ln 2)^2 (1 + 2^-28 + 2^-56 + 2^-84)), rounded down
KAP = 15399092747990707263439768495925312656 at g = 3,  7532793738471517003159606440586690994 at g = 4        2^127 (2^(1 / 2^g) - 1), rounded down
C0 = ((RL >> 2) // (6 10^8)) (2 10^5 level + 3 bnd^2) >> 60;   K1 = (RL >> 14) // (96 V)
M0 = 288 V bnd^2;   K2 = RS // (225 10^6 V)
mul(a, b) = 2 a1 b1 + (a1 b0 >> 63) + (a0 b1 >> 63),   for a = 2^64 a1 + a0 and b = 2^64 b1 + b0

Noise(G, toss, j):
1  x = Four(the first 5,320 bytes of Stream(G, "score-pad", [toss, j]));   fail if this draw fails
2  g1 = x[0] + 2^14 x[1] + 2^28 x[2] + 2^42 x[3];   g2 = x[4] + 2^14 x[5] + 2^28 x[6] + 2^42 x[7]
3  k = the integer of the first 8 bytes of Stream(G, "dither", [toss, j]);   return (g1, g2, k)

Total(P, S, g2, k):
1  T = isqrt((M0 - 10^8 S) K2 - 2^118)
2  z = mul(2^63 k, KAP);   p = RL // 20;   for m = 19 down to 1:  p = RL // m - mul(p, z)
3  return C0 + (P K1 >> 48) - (T g2 >> 59) + (mul(p, z) >> 62)

Count(ybar, c, X, g1, g2, k), for the nonce ybar and the integer share X of the group:
1  W = c X, over the integers;   return (Total(wt(ybar, W), wt(W, W), g2, k) - g1) >> (65 - g)
```

Four(b) draws 256 values of variance $`2^{31}`$ with the ladder and the table of Rime's Sample, on four lanes. The ladder has $`J = 12`$ levels and F1 = 74 bits. Four reads b as 665 words of 8 bytes, and bit $`i`$ of word $`x`$ is bit $`x`$ of string $`i`$. In string $`i`$, whose integer is X in this paragraph, lane $`p \lt 4`$ reads idx at the bits $`p + 4r`$, the sign at bit $`32 + p`$, hi at the bits $`36 + p + 4r`$, lo = ((X >> 180) xor (X >> 240 + p) xor (X >> 303 + 2p)) mod $`2^{60}`$ and fair bit $`r`$ at bit $`369 + p + 4r`$. It gives value $`64p + i`$, and four ties in a string fail the draw. RL, RS, K2, the argument of isqrt, z, p and all terms of mul are unsigned words of 128 bits, the other values fit 128 bits with their signs, and Total errs by under 9 units ([Lemma 1](../proofs/ogive-integers.md#1-the-score)).

## 7. Pools

A *pool* serves one set $`S`$ and fixes the streams of its groups. Lists go by place. The *next* place of place $`i`$ is $`i + 1`$, and the place *before* is $`i - 1`$. A round and the counts J and J' take 2 bytes. A run lives in memory and names its gid and its party. Toss refuses a fresh string of 48 zero bytes, and two equal strings among three signers. Each step takes the state of the step before in one atomic act, and a failed check ends the pool.

### Two pairs

```text
Toss(gid || S || J):   (P1) gid is the own one, S lies in 1 to N, holds i, and has exactly four parties, two of each team, and 1 <= J <= 4096;   send r_i, 48 fresh bytes
Keep(the four r):      (P2) the own r stands at its place;   pid = H("pool", [gid, S, J, le(0, 2), empty string, the joined r])
                       keep gid, i, S, J, pid, toss = pid, k_G and next = 0;   send nothing
```

### Three signers

```text
Toss(gid || S || J || J'):   (P1) gid is the own one, S lies in 1 to N, holds i and has exactly three parties, J and J' are multiples of 16, and 16 <= J <= J' <= 4096
        draw r_i and r'_i, 48 fresh bytes each;   send ct_i || ct'_i, where ct_i = H("toss", [gid, S, J, J', i, le(0, 1), r_i]),
        and ct'_i is the same with le(1, 1) and r'_i
Open(ct || ct' of each place):   (P2) the own values stand at their place;   keep the list;   send r_i
Derive(the three r):   (P3) each r_l opens ct_l;   pid = H("pool", [gid, S, J, J', the list, the joined r])
        k_S = H("common", [pid, the seed of s_(u) for each u outside S, in increasing order, one part each], 32);   seen_G = pid for both groups;   send layer 1
```

Toss is round 1, Open round 2, and layer $`m`$ round $`m + 2`$. Prove, Swap and Show follow the last layer.

**Wires.** A wire holds one shared bit for each of the J' kits. A *piece* of it is a string of J'/8 bytes, with kit $`n`$ at bit $`n \bmod 8`$ of byte $`n // 8`$, and each group has one piece. Random wire number $`f`$ has as its piece of $`G`$ the $`f`$-th such string of Stream(G, "pool/bit"). The constant 1 is all ones at group 0 and zero at the others. Only(x, g) keeps the piece of group g and puts zeros at the others. A sum adds pieces by xor. A *gate* is a sum of products of wires, and gate number $`t`$ has eta_G as the $`t`$-th string of Stream(G, "pool/blind"). Its piece of group $`i`$ is

```text
z_i = eta_i xor eta_(i-1) xor the sum, over its products x y, of x_i y_i xor x_i y_(i-1) xor x_(i-1) y_i
```

which place $`i`$ computes and sends to the next place. The *layer* of a gate is one more than the largest layer of its factors. A sum has the largest layer of its terms, and the other wires have layer 0. The message of a layer joins the strings z_i of its gates by number.

**The circuit.** Random wires and gates are numbered apart, each kind from 0, in the order in which this program makes them, with arguments read from the left. Dot is a gate and Rand a random wire, and nb is the number of bits of the circle.

```text
Prefix(n):     p_0 = 1;  p_1 = Rand;  for j = 1 to n - 1: p_(j+1) = Dot(p_j Rand)
Mono(x):       m_0 = 1;  for s = 1 to 2^len(x) - 1: m_s = x_b if s = 2^b, else Dot(m_u m_(s-u)), where u keeps the lowest
               ones(s) // 2 set bits of s
Table(m, f):   the sum of the m_s at which the algebraic normal form of the public function f has the coefficient 1
Add(x, y, out):   s_0 = x_0 + y_0;  c = Dot(x_0 y_0);  for j = 1 to len(x) - 1: s_j = x_j + y_j + c;
               if j < len(x) - 1 or out: c = Dot((x_j + c)(y_j + c)) + c;   return s, c
Kit:
 1  idx = g times Rand;  m = Mono(idx)
 2  for k = 0 to 9:  p = Prefix(8);  val_k = Dot(sum over j < 8 of (p_j + p_(j+1)) Table(m, bit 79 - 8 k - j of thr));  full_k = p_8
 3  bef_1 = full_0;  for k = 1 to 8: bef_(k+1) = Dot(bef_k full_k);   keep = val_0 + Dot(sum over k = 1..9 of bef_k val_k)
 4  for b < g:  al = Table(m, bit b of alias);  low_b = al + Dot(keep (idx_b + al))
 5  nc = 2^(nb - g) - a;  p = Prefix(nc);  for b < g: e_b = low_b + p_nc + Dot(low_b p_nc)
 6  hot_j = p_j + p_(j+1) for j < nc - 1;  hot_(nc-1) = p_(nc-1);  e_(g+b) = the sum of the hot_j with bit b of j + a set
 7  r = nb times Rand;  for j < nb - 1: cy_j = Dot((Only(r_j, 0) + Only(r_j, 2))(Only(r_j, 1) + Only(r_j, 2))) + Only(r_j, 2)
 8  from = r_0, then the bits of Add(r_1 .. r_(nb-1), cy, no);   (to, wrap) = Add(from, e, yes)
 9  h = nb - nb // 2;  fh = Mono(from_h ..), fl = Mono(.. from_(h-1)), th = Mono(to_h ..), tl = Mono(.. to_(h-1))
10  for v < 2^nb, with u = v >> h and w = v mod 2^h:
        b_v = Table(fh, x < u) + Table(th, x < u) + wrap + Dot(Table(fh, x = u) Table(fl, x <= w) + Table(th, x = u) Table(tl, x < w))
```

The mask r_G of a kit is the number whose bit $`j`$ is the piece of $`G`$ of r_j. The wires e hold $`E + \mathsf{lo}`$. The lists thr and alias come from the integers $`n_i = \lfloor 2^{81 + g}\,2^{-i/2^g}(1 - 2^{-1/2^g}) \rfloor`$ for $`i \lt 2^g`$, where n_0 gains what the sum lacks of $`2^{80 + g}`$, by the rule Table of [Rime's sampler](rime.md#9-the-accept-test-masks-and-the-sampler) with $`2^{80}`$ for $`2^{96}`$. The circuit has 199 gates in 26 layers at $`g = 3`$, nb = 6, and 289 in 27 at $`g = 4`$, nb = 7.<sup>[Lean](../lean/ties/Refine/Ogive/Main.lean#L28 "Refine.Ogive.Main.counted")</sup> This count trusts no bound. [The claims on the crate](../lean/ties/Refine/Ogive/Main.lean) take two premises on loops with no bound: each call of ML-KEM returns ([S43](../lean/BOUNDS.md#s43)), and, in the steps that make a pool, Coin ends ([S34](../lean/BOUNDS.md#s34), [S56](../lean/BOUNDS.md#s56)). Where one of these fails, the claims that take it say nothing. SampleInBall reads at most 256 bytes in the claims and in the code ([S4](../lean/BOUNDS.md#s4)).

**Links.** What a party sends to one other party travels under a pad, and from Prove on with a MAC. After a party has tested the messages of a round, it adds the bytes of this round on each link to seen_G, as they travelled and with their MACs. A direction with no message gives the empty string.

```text
Hide(G, round, sender, x) = x xor Stream(G, "pool/pad", round, sender), at the length of x
Mac(G, round, sender, x, more) = Stream(G, "pool/mac", round, sender, seen_G, x, more)[0..32]
seen_G = H("pool/seen", [seen_G, round, the bytes from the lower place, the bytes from the higher place])
```

**The check.** Each party P proves its gates by [Nunatak's check](nunatak.md#5-the-check) in the field of 256 bits. The second verifier V2 is the next place, and the first verifier V1 the place before. Kit $`n`$ lies in lane $`n \bmod 16`$, and a lane lists its kits in order, each with one relation for each gate. For a product x y of place $`i`$ the relation has two slots, with u = x_(i-1), v = y_i and then u = y_(i-1), v = x_i. Its linear terms are l1 = eta_(i-1) and l2 = eta_i + z_i + the sum of the x_i y_i. The streams are ST1 = Stream(group of P and V1, "pool/first", P) and ST2 = Stream(group of P and V2, "pool/second", P).

```text
salt = Stream(group of P and V2, "pool/salt", P)[0..32];   dg_n = H("proof", [pid, P, le(n, 2), salt, bytes]), where dg_0 reads
       the strings z of all gates by number, and dg_n the message of level n
cn_n = H("coin", [pid, P, dg_0 || .. || dg_n]);   point n is Coin on the stream cn_n, for n = 1 to 5
       the weights are Draws from cSHAKE256(cn_0[0..64] || dg_0), under the customization string "nunatak/coin"

Prove:   send Hide(the five levels) || Mac to the next place, then Hide(dg_0 || .. || dg_5) || Mac to the place before, with more empty
Swap:    (P4) both MACs hold;   run V2 on the levels of the place before, and V1 on the digests of the next place
         send Hide(final pair || last point) || Mac, of V2 to the next place and then of V1 to the place before,
         where more joins the six digests of that proof as the sender holds them
Show:    (P5) both MACs hold on the own digests, and for both proofs the last points agree and the final test passes
         send Mac on r'_i, with more empty, to the next place and to the place before, then r'_i
Keep:    (P6) both MACs hold, and each r'_l opens ct'_l;   toss = H("coins", [pid, the joined r'])
         keep gid, i, S, J, J', pid, toss, both k_G, k_S, the own masks and pieces of each b_v, next = 0 and counter = 0;   send nothing
```

The points drawn by Coin are covered by the Lean claims only under the premise that Coin ends ([S34](../lean/BOUNDS.md#s34), [S56](../lean/BOUNDS.md#s56)). Its loop has no bound, and Lean's model takes draw 0 if no draw ends it. A MAC of Prove or Swap reads its message under the pad. A MAC of Show reads r'_i as it is sent to all, and no MAC lies under a pad. A reply joins the part for the next place, the part for the place before and the part for all. The coordinator gives each place the part from the place before, then the part from the next place, then the parts for all. Pieces, pads, levels, digests, coins and pairs are secret, and only verdicts show. A party sends 3,022 bytes for 16 kits and 30,464 for 1,024 in 31 rounds, or 42,368 for 1,024 kits on 128 values in 32.<sup>[measured](../code/ogive/src/making/tests.rs)</sup>

## 8. Blocks

A keeper serves one party under one gid. It holds pools, blocks in work, free attempts and open lists. It *keeps* a pool only if the pool names its gid and party and no pool that it has kept, or ended, had the same name. An attempt is named by its pool and its index. It is *free* while it lies in the supply, *listed* while a list holds it, and *spent* once it is dropped. Open and Take first take the block of (pool, $`a`$) out of the keeper, so a failed step spends it. Each request starts with hd = name of the pool || le(a) || K, with K in one byte. Party $`i`$ stands at place $`p`$, and $`l`$ runs over its partners.

```text
Commit(hd):
 1  (B0) the pool is kept, 1 <= K <= 64, a >= next and a + K <= J;   next = a + K, in the same act
 2  sd = F(kappa_i, TAG, 0, H("token", [gid, pid, le(a), le(K), le(i)]))[0..48]
 3  X = H("commit", [gid, pid, le(a), le(K), le(i), sd]);   cm = X[0..64];   pad_0 .. pad_(K-1) = Pads on the rest of X
 4  for j = a .. a + K - 1 and each own group: draw the nonce, then the noise of section 6 (three) or
        coins = the 64 words of Stream(G, "accept", [le(j)]) (pairs, slots);   if a draw fails, end the pool
 5  send cm || Enc(Part(p) + pad) for each j
 6  pairs, slots: append Link(mate) xor F(kappa_(i,mate), LINK, i, pid)[0..32], the same bytes at each Commit on the pool,
        where Link(j) = Stream(G, "link", [le(j)])[0..32] for the group G that lacks j

Open(hd || cm of each place || sum || 32 bytes link, if pairs or slots):
 7  (B1) the block was committed with this K and not opened, lengths are exact, the own cm stands at place p, link = link_i
         if a link key is taken, and sum is 2 K strings of Enc: both halves of Add on the padded parts, for each j
 8  ct = H("content", [gid, pid, le(S), le(a), le(K), the joined cm, sum]);   gate(l, m) = F(kappa_lm, GATE, l, ct)[0..48]
 9  pairs, slots, if no link key is taken: keep link_i = link and lambda_i = link xor F(kappa_(i,mate), LINK, mate, pid)[0..32],
        for the life of the pool
10  send sd xor (gate(l, i) over all l) || gate(i, l) for each l

Take(hd || sd of each place):
11  (B2) the block was opened with this K, and each sd, the own one too, gives its cm by step 3
12  w_j = Opened(sum_j - Add(the pads of j));   mark each j free, with w_j and ct;   send nothing
```

If Pads runs out, the step aborts. To *end* a pool is to drop it with its blocks, its free attempts and each list that names it or holds one of its attempts.

## 9. Lists

The List request is name of the pool || le(S) || le(approvers) || w || P || P further names of pools || L || for each place a number of a pool (0 for the named one, $`n`$ for the $`n`$-th further name) and le(j) || len(ctx) || ctx || msg. The values w, P, L, the numbers of pools and len(ctx) take one byte each. Places are numbered from 0. A list takes pid, streams, shares, kits, their counter, J', k_S, the link key and link_i from the pool that it names. An attempt brings its nonces, noise or coins, w_j and ct.

```text
List:
 1  (L1) 1 <= L <= 64, the named pool is kept, S is its set, the approvers are T members of S,
         1 <= w <= 8 in the form slots and w = 0 in the others, and among two pairs the link key is taken
 2  (L2) the attempts are free and distinct by name of pool and index (two numbers may give one name), and their pools have the set S
 3  (L3) the application approves (did, gid, i, S, ctx, msg) for this list, or i is no approver
 4  d1 = H("list", [gid, pid, le(S), le(approvers), le(w), mu, then le(j) and ct for each place])
 5  refuse if an open list has the name of d1;   mark all attempts listed
 6  half(G, l) = Stream(G, "half", [d1, le(l)])[0..32];   across(j) = H("across", [lambda_j, d1], 32)
 7  send half(led group, i) || half(held group, i) (three),   or half(G, i) || across(i) (pairs, slots)

Pick(k):  read H("shift", [coin, d1, le(k)], 1536) as 3,072 half-bytes, the low half of a byte first;
          y+ = the first 1,280 values that CoeffFromHalfByte accepts, and no pick if there are fewer;
          return Steer(mu, w_j + A y+ mod q), for the attempt j at place k
```

(L2) and the marks of step 5 are one act, after (L3), so the host asks its application before the call. A refused List changes nothing, even if it repeats the request of an open list. A party that declines a list may spend the free attempts that it names, among those whose pools have the set $`S`$. The *coin* joins the pieces of all groups in order. Among three signers the piece of $`G`$ is the xor of its two halves, and among two pairs it also adds across of both parties outside $`G`$. Each later request starts with the name of its list. A step on a list first takes the list out of the keeper, and only a step that passes puts it back, so a second, malformed or refused request closes the list and spends all that it holds. A place with no pick counts as a miss, and the steps below skip it.

## 10. Three signers after the message

A list keeps the digests d and pb, from d = pb = d1. A stage has $`s`$ places with a pick, numbered $`k = 0`$ to $`s - 1`$, and entry $`e`$ of a vector is bit $`e`$ of a word. Words(G, tag, n) is the first $`n`$ words of Stream(G, tag, [d]). Below, led is group $`p`$, held is $`p - 1`$ and lacked is $`p + 1`$. In the steps G is a group in a subscript, as the first argument of Stream, Words and veil, and where a line calls it a group. Elsewhere it is the size $`\mathsf{G}`$ of the circle. The share X_G of an own group is Triple(S, m) for the signer m outside $`G`$. Kit number $`n`$ gives the masks r_G and the pieces b_G[v] of the own groups. told is a string of $`s`$ values of *bits* bits each, for the $`s`$ of the last stage.

```text
Score(name || n || le(kit) || coin at the first stage, told at later ones):
 1  refuse after Release
 2  first stage:  (L4) coin has 96 bytes, and its pieces of both own groups are true;   d = d2 = H("opened", [d1, coin])
    later:        Claim(told, 0, s)
 3  (S1) n >= 1, the list holds n more places, kit >= counter and kit + n <= J'
 4  pb = H("asked", [pb, the whole request]);   take the picks of the next n places, of which s exist
 5  place k takes kit number kit + k;   erase all kits below kit + s;   counter = kit + s
 6  d = H("stage", [d, le(n), le(kit), the joined ctilde]);   o_G[k] = (r_G + Count) mod G, for both own groups (section 6)
 7  veil(G, k) = Stream(G, "veil", [d2, le(the place of k in the list), le(kit + k)])[0] mod G
 8  e_G[k] = the bits above k of Words(G, "hide", s)[k], with bit k set if G is group 0
    x[k] = the bits above k of Words(led, "cancel", s)[k];   chi[k] = x[k], with bit k = the xor of bit(x[k'], k) over k' < k
    eta[k, v] = word (G + 1) k + v of Words(led, "zero", s (G + 1)) xor that of held, for v = 0 .. G
    psi_G[k, x] = word G k + x of Words(G, "row", s G)
 9  for x < G:  v = (o_led[k] + o_held[k] + x + lo) mod G
        row[k, x] = b_led[v] (e_led[k] xor e_held[k]) xor b_held[v] e_led[k] xor eta[k, v] xor chi[k] xor psi_led[k, x]
    pad[k] = psi_held[k, o_led[k]] xor eta[k, G]
10  send one string of bits: (o_led[k] + veil(led, k)) mod G for all k, veil(held, k) for all k, at bits bits each,
        then for each k the bits k .. s - 1 of row[k, 0], .., row[k, G - 1] and pad[k]

Claim(told, claimed, count):   it tests the length and padding of told, and nothing else;   o_lacked = told
 1  for k < count:  v = (o_0[k] + o_1[k] + o_2[k] + lo) mod G;   bit k of pc_led and pc_held = b_led[v] and b_held[v] of its kit
 2  pc_lacked = pc_led xor pc_held xor claimed
 3  d = H("claim", [d, o_0, o_1, o_2, le(count), claimed, pc_0, pc_1, pc_2]),   each o_g in s bytes, and the words in 8 bytes

Release(name || k || told):
 1  (S2) the last step was Score, and 1 <= k <= s;   Claim(told, 2^(k-1), k);   c = the challenge of place k - 1 of the stage, whose place in the list is the called one
 2  lb = H("call", [d, le(k)]);   pb = H("asked", [pb, the whole request])
 3  key(l, m) = F(kappa_lm, SEAL, l, lb)[0..32];   seal = the xor of key(i, l) over both partners l
 4  z_G = y_G + 699049 c X_G mod p', on first parts;    R = Mask(H("blind", [k_S, lb]))
 5  m = z_0^I + z_2^I - z_2^II + R (p = 0),   z_0^II + z_1^II - z_1^I + R (p = 1),   z_1^I + z_2^II - R (p = 2)
 6  send pack20(m + Mask(H("mask", [pb, le(i), seal]))) || for each partner l:
        key(l, i) xor Stream(the group that l lacks, "cover", [lb])[0..32]

Reclaim(name || value):
 1  (S3) the last step was Release, and value = seal, compared in constant time
 2  free the places of the list after the called one, and forget the list;   send nothing
```

Nobody sends lb, d after a Claim, or any value that reads them and is not listed here.

## 11. Two pairs after the message

Party $`i`$ lies in group $`G`$ with the parties $`a \lt b`$, and $`l \lt m`$ are the parties of the other group, whose link keys lambda_l = Link(l) and lambda_m = Link(m) it derives. flag_k is Accept(c_k, Scale(piece), nonce, coins) at $`L = 1`$, as one byte. part_k is pack20 of half I (places 0 and 2) or II (places 1 and 3) of $`\mathbf{y} + c_k\mathbf{s}_1 \bmod p'`$. Here $`k`$ is the number of a place in the list.

```text
key(j, k, x) = H("key", [lambda_j, d, le(k), x], 32), for a byte x;     start(j) = H("start", [lambda_j, d], 32)
mate(j) = Stream(G, "mate", [d, le(j)])[0..32];     ch = H("begin", [d, le(G), mate(a) || mate(b) || start(l) || start(m)])
show(k) = H("show", [ch, key(l, k, 1) || key(m, k, 1)], 32)
next(k) = H("chain", [ch, flag_k, key(l, k, 0) || key(m, k, 0) if flag_k = 1, else 64 zero bytes])

Flags(name || from || n || coin in the first request):
 1  from is the number of places that earlier requests named, 1 <= n <= the places that are left, and n = L in the form slots
 2  first request:  (L4) coin has 64 bytes, and its piece of G is true;   d = H("opened", [d1, coin]);   form ch
 3  let s places among the next n have a pick;   out = ceil(s / 8) + 32 s + 1600 w bytes of Stream(G, "fill", [d, le(i), link_i]), or zeros if w = 0
 4  used = 0;   for the t-th of these places k, in order:   sent_k = (w = 0 or used < w);   pad = H("body", [ch, le(i), link_i], 33)
 5      if sent_k:  bit t of the flags = flag_k xor bit(pad[0], 0);   string t of the keys = key(i, k, flag_k) xor pad[1..33]
 6      if w > 0, sent_k and flag_k = 1:  slot number used = part_k xor H("slot", [ch, show(k), le(i), link_i], 1600);   used = used + 1
 7      keep show(k), flag_k and sent_k;   ch = next(k)
 8  send mate(i) || start(i) in the first reply, then out: the flags with zeros in unused bits, the keys, the slots

Call(name || k || value):
 1  (R1) place k has a body, sent_k holds and value = show(k);   (R2) flag_k = 1;   only the joint verdict shows
 2  free the places after k, and forget the list;   send part_k in the form pairs, and nothing in the form slots
```

In the form slots the one Flags request is the proof's Answer. Steps 4 to 7 take the same time whatever the flags are.

## 12. The coordinator

A *plan* gives the most places of a list, the numbers of picks in the first stage and in later ones, both at least 1, and w. The coordinator lists its oldest free attempts, among three signers no more than the named pool has kits left, forms the coin, and computes the picks itself. It chooses n so that a stage holds the wanted number of picks, within the list and the kits that are left. It records a pool once, keeps next and counter for each pool as the parties do, sends them as a and kit, and delivers the Commit and the Score requests of one pool in the order made, since a late one is refused and a refused Score closes its list.

- *Blocks.* It adds the padded parts by Add, passes each link string to the mate of its sender, removes the gates and opens the sums as Take does. It keeps the link strings of a block that opens, since each party that replied to Open holds the string that it was sent, unless this changed on the way (section 14), and it names a pool of two pairs in a list only after such a block. So a block that is lost before it opens costs its attempts alone, unless its link string was changed, and blocks may run side by side. If a block opens and a party loses it before or at Take, the coordinator counts attempts that this party lacks and loses each list that names one of them.
- *Three signers.* The value o of group $`g`$ is the first field of place $`g`$ less the veil from place $`g + 1`$. The *word* is the xor over all places $`p`$ and all $`k`$ of row[k, o of group $`p + 1`$] and pad[k], each at its bits $`k`$ to $`s - 1`$. At a zero word it asks for the next stage, and else it calls the lowest set bit, plus 1. Place $`p`$ is told the values of group $`p + 1`$. The two keys for a party xor to its seal, which removes its mask and frees its later places.
- *Two pairs.* It forms both values ch, and opens the four bodies of each place in turn. It aborts if an unused bit is set or the flags of a group differ. If both groups pass, it calls the place with the value show of each group, and in the form slots it opens the slot of each party whose number is the count of earlier passes of its group. Else it forms the next values ch from the opened keys. A list is spent once a group has used w slots.
- *The signature.* It adds the parts by Add, y+ and the offset of the pick modulo $`p'`$, lifts the sum to $`[-(p' - 1)/2, (p' - 1)/2]`$, runs Combine and then Verify. If this gives nothing, a new list follows. Among three signers and in the form slots, a sum with 160 or more values over $`p'/4`$ in size shows a false key, and the list is closed with no showing. An honest sum meets this rule with chance under $`2^{-176}`$ on rows 13 and 15, the widest, and $`2^{-208}`$ or less on the others, and a false key escapes it with chance under $`2^{-126}`$ unless its sender reads the other replies first, which bears on progress only.<sup>[computed](../code/calc/variants/ogive_long_values.py)</sup> A list with no pass is closed at all parties. After a release the coordinator counts the later places as free again, but for those of a pool that it has ended. Among three signers and in the form slots the list is still open at the parties, so it counts none of them if it has ended the pool of any attempt of the list. Take, Reclaim and the Call of the form slots need no reply, and can ride on the next request, as steps of their own that run first.

**Table 3.** Lengths in bytes, for $`n_p`$ = 3 or 4 places and $`h`$ bytes of Enc.

| Step | Coordinator to party | Party to coordinator |
|-|-|-|
| Commit | 19 | $`64 + hK`$, and 32 among two pairs |
| Open | $`19 + 64n_p + 2hK`$, and 32 among two pairs | 144 (three), 96 |
| Take | $`19 + 48n_p`$ | none |
| List | $`24 + 16P + 3L`$, ctx and msg | 64 |
| Score | 115, then $`19 + \lceil s\,\mathit{bits}/8 \rceil`$ | $`\lceil ((\mathsf{G} + 1)s(s + 1)/2 + 2s\,\mathit{bits})/8 \rceil`$ |
| Release; Reclaim | $`17 + \lceil s\,\mathit{bits}/8 \rceil`$; 48 | 1,664; none |
| Flags | 82, then 18 | $`\lceil s/8 \rceil + 32s + 1600w`$, and 64 at first |
| Call | 49 | 1,600 (pairs), none (slots) |

## 13. Points fixed beyond the proof

Both theorems hold for the steps of this file, against classical queries, with [a proof](../proofs/ogive-as-specified.md) for each point below. It takes the duties of section 14, the order of tests in the last item and [a limit on what time shows](../proofs/ogive-as-specified.md#1-the-game). The points add under $`2^{-250}`$ to the bounds at $`2^{128}`$ hash calls, $`2^{64}`$ pools and one start of a run at each party, and what time shows of identity signatures moves EUF to the game with traces.<sup>proof; [computed](../code/calc/security/ogive-as-specified.py)</sup>

- **Names of 16 bytes.** A keeper refuses a second pool or open list of one name, so a name finds one state. All digests hash pid, ct and d1 whole, so parties that read a name differently reach different digests.
- **One key for a keeper.** All its pools have its gid, which gives the test of gid in (L2). A pool whose kits or indices are used up stays kept while its attempts are free.
- **One stream for a name and a digest.** Places and values read disjoint words of it, which are independent outputs, as separate calls would be.
- **Zeros for absent keys** in a chain value keep the length fixed. The flag stands before them, so the input still fixes flag and keys. The first chain value has a name of its own.
- **Pads and fill read link_i,** the public string from which a party took its link key. Each input still holds the hidden value on which the proof rests. A party that is copied before its first Open, or repeats its string after a restart, can take a second link key. Without this part its two answers differ by the flag at each dead place, and about 5,000 such lists give the key.<sup>[measured](../code/experiments/attacks-pingo/tests/ogive/pairs.rs)</sup> With it they lie under unrelated pads, since link_i fixes the link key under pid ([proof](../proofs/ogive-cloning.md#4-two-pairs)). The values across, start and key do not read link_i, so each further string that a party takes on a pool adds one key to a search.
- **The link string comes with each block.** It follows from pid and the keys of pairs, so each Commit on a pool sends the same bytes, and the test in (B1) reads public values. A party still takes one link key for a pool.
- **Flags names its first place,** so no two requests on a list are equal.
- **w in each d1,** as 0 in the forms with no slots.
- **A shift that runs out** leaves its place with no pick. This has a chance under $`2^{-180}`$,<sup>[computed](../code/calc/security/ogive-as-specified.py)</sup> and it follows from public values. It [costs no term](../proofs/ogive-as-specified.md#7-what-time-shows).
- **Caps.** A keeper holds at most 16 pools, 16 blocks in work, 16 open lists and 1,024 attempts, keeps at most 65,536 pools in its life, and refuses more. A coordinator records at most 65,536 pools. These counts are public.
- $`L = 32`$ **for three signers.** It takes the 864 bytes of 496 points, needs no rejection in pads and keeps more draws. Of $`L`$, [Lemma 5 of the proof](../proofs/ogive.md#5-a-grid-other-options-and-roads-that-lose) asks only that it divides $`2\gamma_2`$ and that an exact draw is kept with chance 0.06 or more. The integer draw is proved on the eight grid rows alone.
- **A second List** on an open list fails (L2) and leaves the list open. It sends nothing and moves no mark, so the game can drop it.
- **The check of a pool.** A MAC reads the earlier bytes of its link through the running digest seen_G, which joins the collisions of Game 1. The weights come from a second hash on cn_0 and dg_0, which is a fresh oracle value whenever cn_0 is new. It is one more random oracle, and its calls count in $`Q_h`$. All random wires read one stream of a group, and all values eta another.
- **Seeds and fresh bytes of zeros,** fresh bytes equal to the seed, and two equal strings of a Toss among three signers are refused, which changes an honest run with chance at most $`2^{-255}`$ for each string.
- **Short draws.** ExpandA reads 1,008 bytes a polynomial, and a short draw aborts key generation, Check and Recover. SampleInBall reads 256 bytes, and a short draw there gives no abort. Each has a chance under $`2^{-425}`$ for a stream, as computed for [the all-live signer](all-live.md#6-a-session), and [the bounds](../proofs/ogive-as-specified.md#3-short-streams-and-zeros) pay $`Q_h2^{-425}`$.
- **Freedoms that change no byte.** In (V3) a party may test its own signature with the others, k_S may be formed as late as Keep, and the coordinator may read a reply to Flags as the first one while it holds d1 in the place of the chain value of group 0. The crate does all three.
- **Relays.** The coordinator of a key generation tests the number and the lengths of the messages of a round, the empty deals of (V2), then (V3), (V4) and (V7), and at the end the signature on each box. The coordinator of a pool tests (P1), the number and the lengths of the replies, and that each r and r' opens its digest. These tests serve progress alone. In key generation a message that fails a length, (V2), (V3), (V7) or the signature on a box names nobody, since it or an unsigned entry before it can be late or changed on the way. A refusal by the coordinator leaves its run as it was, so its host can drop this message and wait for another. The host ends the run after a time, and the run counts among the runs.
- **Kinds and order of refusals** are free within a step but for this order, since time can show a verdict. It reads no secret, and a step ends at its first failed test, or after the other tests of its kind. Check comes before the mac, the mac before Load, (V8) before (V9), each tag before its digest in (V6), (P4) before the points of a verifier, and both MACs of (P5) before last points and final tests. In key generation tests on a reply come before the next message is formed, and Load before the signer. In a keeper tests on requests, names and caps come before a counter moves or a draw reads a secret, and those on names and caps before each test on a secret. A step that shows one joint verdict alone and spends the same may take any order. With (V9) in view behind a failed Check and mac, [a model](../code/calc/security/ogive-order-of-tests.py) read most of a hidden piece's second part in 60,000 calls.<sup>measured</sup> Where a step names a joint verdict, as Call and (V9) do, its tests show as one. What a refused step spends is fixed above.

## 14. What the caller must ensure

- *The description* comes over a channel that the parties trust. Whoever forms it refuses a key of another length and a name or list that does not fit its byte, and each party compares its number with the one that its application expects. A seed is uniform and secret, and serves one description and nothing else. Several runs on one description give several keys, so the group publishes the gid in use, and parties, coordinators and relying parties compare it. A group uses a key only after all parties have stored the recovery data and recovered from them. Each party confirms this itself, on the channel of the description, in a statement that names gid and the party. No statement of the coordinator serves. The group publishes a gid only once it has all these statements, and a run whose statements do not come counts among the runs.
- *Two parties hold the key.* These are any two among three signers, and one of each team among two pairs. Two places on one machine, or a second corruption at any time, end the key. Parties of a team hold one piece, and $`T`$ counts approvals only. At $`N = 3`$, or in a team of two, one lost seed ends the key, since this file has no repair.
- *No copies.* A keeper, a pool and each state of a pool or a key generation live in memory, and are never stored, copied or resumed. Fresh bytes are uniform and serve once. If two honest parties of one group are cloned or reset, or repeat their bytes, beside a cheater in the set, or if all parties do, two responses meet one nonce and the key is revealed in both forms: 17 of 17 and 9 of 9 second responses forge.<sup>[measured](../code/experiments/attacks-pingo/outputs/ogive.out)</sup> Among three signers, a copy of one party while a pool is made, or a repeat of its fresh strings at any later toss, reveals the masks of its kits and their numbers E.<sup>[measured](../code/experiments/attacks-pingo/tests/ogive/three.rs)</sup> Counts at dead places are then revealed, and if the source keeps repeating, about a thousand lists give a piece<sup>[measured](../code/experiments/attacks-pingo/tests/ogive/three.rs)</sup>, so such a party counts as corrupt. Several processes may run on one seed, each with pools of its own ([proof](../proofs/ogive-as-specified.md#4-names-keepers-and-hosts)). A pool reveals its fresh strings, so they serve nothing else. A cheater that foresees the sources of both honest signers chooses the toss: it obtained a chosen byte in 8 of 8 pools, and in none when it foresaw one source,<sup>[measured](../code/experiments/attacks-pingo/tests/ogive/duties.rs)</sup> a case that [the theorem on clones](../proofs/ogive-cloning.md#2-three-signers) covers. A party whose run of key generation is cloned or repeats its bytes counts as corrupt. Where time reveals failed draws alone, and for classical queries, the key tolerates such runs if one run that certified it had fresh bytes, no clone and a party that is never corrupted. The bound then carries the count of all runs, clones included, and the adaptive factor $`N`$ needs two such runs at two parties.<sup>[proof](../proofs/ogive-cloning.md#6-key-generation-and-the-specified-form)</sup>
- *Hedged tosses.* A host should not hand the bytes of its source to Toss as they are. At enrolment it draws 32 bytes hk and keeps them beside the seed, as secret as the seed and for this use alone. All processes of the enrolment share one number b, in the store that holds the count of runs, which no restart or restore lowers. A process reads and raises b in one act, and it starts no Toss before this write has reached the store. It keeps the value that it took, and it counts its Tosses by a number n in memory, raised in the act that starts a Toss. Toss takes the first 96 bytes (48 among two pairs) of KMACXOF256 under the key hk and the customization string "ogive/toss" on le(b, 8) || le(n, 8) || the request || x, for 32 bytes x of the source. No message changes, and the price is one write for each start of a process. The bounds then hold for classical queries, with $`N - 1`$ more terms for the PRF, also if the adversary knows, chooses or repeats the sources of all parties at tosses.<sup>[proof](../proofs/ogive-cloning.md#6-key-generation-and-the-specified-form), Corollary 6</sup> A count in memory alone does not serve, since each new process repeats it: on a stuck source 16 processes showed all masks of a pool, and a forgery followed after 1,304 lists. With b the masks came out at chance.<sup>measured: [play](../code/experiments/attacks-pingo/tests/ogive/three.rs), [output](../code/experiments/attacks-pingo/outputs/ogive.out)</sup> If b falls back, or a live process is cloned, the bytes are worth what x is worth. The rule does not cover key generation.
- *One act.* Calls on a keeper, and on each state of a pool, run one at a time. The host finds a keeper by gid and party, taken from the link and never guessed, and hands a state of a pool only the reply to its own last message. Requests on a pool in the making carry no name, so the host finds the state by its own first message, and a request that goes astray ends the pool.
- *Approvals* are filed by did, gid and party, never by public key, name or message alone, and serve only the description and the party for which they were given. An approval filed by message and party alone signs under another key if the host fills in did, gid and party from the keeper; one filed by gid as well is refused.<sup>[measured](../code/experiments/attacks-pingo/tests/ogive/duties.rs)</sup> A host holds one record for each enrolment, with a seed, a description and a party number that never change, and the application names it by a handle of the host, never by a gid, hash, public key or name from a group. Each approval that a keeper can read, including one for another design, takes its party from this record, and with it did, or a gid that the record holds only after Recover has passed on this description, and the host compares these values with those of the keeper. Otherwise a second committee can publish this gid as its own, and approvals for it at $`T - 1`$ hosts sign under this key beside one cheater.<sup>[measured](../code/calc/security/ogive-committees-gid.py) at $`T = 2`$</sup> An approval serves one list, which gives at most one release. The host writes its use, in a store that no restart lowers, before the reply to List leaves. A party cannot test a reported miss of the format, so each further list on a message can give one more signature, [and no more](../proofs/ogive-notions.md#3-the-count), and the host caps its lists for a message. A helper approves nothing, so a signature rests on $`T - 1`$ honest approvals if the cheater is an approver.
- *Replies.* A reply is sent again only as stored bytes and only to the same request, filed by requester, gid, party, step and bytes, and for a pool in the making also by its run, found as under *One act*, and by its round, which the transport names. A step is never run again. A reply to Toss is never stored, since equal requests start distinct pools.
- *Rationing and ending pools.* The transport names the step, authenticates coordinators, and rations pools, blocks and lists: only an approver's List needs an approval, so where $`T`$ is below the size of the set, anyone who reaches a keeper and knows the name of a pool can spend its supply.<sup>[measured](../code/experiments/attacks-pingo/tests/ogive/duties.rs)</sup> At any $`T`$ such a requester can use up the indices of the pool by Commit and fill the caps of the keeper, and it spends the supply as well if the host spends the attempts of a list that it declines. The transport ends pools that no longer serve, at the parties and at the coordinator, since a keeper holds only 16. Where it can, it ends a pool only while no list that names the pool or holds one of its attempts is open at a party or in work at the coordinator, since a party spends such a list whole. The cases are these.
  - If the pool ends at a party before Reclaim or the Call of the form slots arrives, and the coordinator had not ended it when it read the last replies, the coordinator counts spent attempts and loses each list that names one of them.
  - If the coordinator has ended it, a list that names it ends at its next step with no signature and gives back no place.
  - The parties can keep later attempts that the coordinator drops: on a list that names the pool or holds one of its attempts, if the coordinator alone has ended the pool, and in the form pairs on a list that names it, if the parties ended it after Call.

  A party's host sees only its own lists, so it also ends, with no word from others, a pool that no request has used for a time that parties and coordinators share. Otherwise a coordinator that falls silent, or reports lists in work, keeps its places until a restart. A coordinator ends such a pool before this time is over, counted from the last request that all places answered, since otherwise its lists on the pool are refused. An idle supply thus lasts no longer than this time. A coordinator that keeps using its pools keeps their places, and only a ration on the pools that it holds at once leaves room for others. A party's host closes stalled lists and drops stalled blocks after a time, since a list keeps its seal and its spent nonces until Reclaim.
- *Link strings.* A link string that is changed before the first Open that passes gives its party a false link key. Lists on the pool then fail, and so do later Opens unless the changed string is sent again, and the host ends the pool. A string that is changed on its way to the coordinator and changed back on its way to the party spoils the coordinator's record, and lists on the pool fail until a further block opens.
- *Other keys.* A host caps the runs of key generation on a description. It tests the cap and raises the count in one act, for all processes of the party, before it starts a run, and it never takes a raise back. The count lies in a store that no restart or restore lowers, and it carries over to a new description for the same use, as in [Rime's section 10](rime.md#10-what-the-caller-must-ensure). This is Rime's count of starts, and here it is the count of runs as well. A run thus counts also if it ends after round 1, as [the bounds ask](../proofs/ogive-as-specified.md#5-keys). Whoever may start runs can spend the cap, so the transport authenticates this requester. Any party or the coordinator can end a run after it sees the key, and both theorems carry the number of runs as a factor, so each doubling costs one bit.<sup>[computed](../code/experiments/attacks-pingo/tests/ogive/duties.rs), over 512 keys</sup> A host drops pools, marks and approvals with their key. Under the rule on approvals and against classical queries, the theorems [also cover](../proofs/ogive-committees.md#2-theorem-and-proof) a seed that serves several descriptions, of this file or of Rime's parameter sets 1 and 2 only, with a cloned party counted as corrupt. The host must then learn from the true group which description is its own. Against quantum queries the theorems take one description for a seed, with its form fixed in advance.
- *Counts.* The theorems count attempts: $`2^{70}`$ in pools of three signers on which two parties have sent Show on one pid, and among two pairs $`2^{64}K`$ in blocks on which an honest party has sent Open, for the $`K`$ = 12 or 9 of Rime's row. No code counts them.
- *Refusals* reveal that a step refused, and not why. A refusal names a party only in (V4), for a key of ML-KEM or a coin under this party's signature, and no other refusal is evidence against a party. A host ends pools and keepers, closes or declines lists, drops blocks and sends stored replies on the basis of requests, replies, approvals, clocks and refusals alone, never of a secret of a state ([proof](../proofs/ogive-as-specified.md#1-the-game)).
- *Time and erasure.* Steps on secrets run in constant time: draws, shares, key checks, parts, pads, the circuit and its check, counts, flags, tables, Claim, responses, masks and the tests of MACs, coins and showings. Parts, sd, pads and the gates gate(l, i), which cover the own sd, stay secret at party $`i`$ until (B2) passes, and gate(i, l) leaves it only in step 10 of section 8. The values o, d after a Claim, lb, seals, flags, chain values, sent_k and used are secret until a step sends them. Link keys, part_k, pieces of a coin, the values half, across, mate, start, key and show, and the other bytes of streams and pads in sections 10 and 11 leave a party only in the bytes that a step sends. A response of three signers without its seal is secret unless its call was true. At $`N = 3`$ the key k_S is public, and the common mask hides nothing.
- *One program.* Both holders of a group must compute nonces, counts, flags and picks identically, bit for bit. An error in the score, in Accept, in Round, in the circuit or in a row does not appear in the output, since signatures still verify: with an error in the score, 97% of releases verify, as without it.<sup>[measured](../code/experiments/attacks-pingo/variants/ogive-score.out)</sup> An implementation must meet the vectors of these functions. Faults in stores, memory or computation lie outside all theorems.

## 15. Sizes and test vectors

Sections 4 and 7 and Table 3 give all lengths. A half takes $`h`$ = 960 bytes on cells, 864 on the grid of three signers, and 813 or 826 on rows 15 and 16. A stage of eight places at $`\mathsf{G} = 64`$ takes 305 bytes from each signer, and one of five at $`\mathsf{G} = 128`$ takes 251. A keeper holds about 30 kB for a free attempt of three signers, 18 kB for one of two pairs, and 48 bytes for a kit.<sup>[computed](../code/ogive/tests/common/held.rs)</sup> [The proof](../proofs/ogive.md#4-rows-and-costs) gives the cost of whole signatures.

The crate meets the [vectors](../code/ogive/vectors) of the score and of Round, which [two](../code/calc/variants/ogive_integers.py) [programs](../code/calc/variants/ogive_grid.py) recompute in exact integers. The alias tables of kits match those of [the program that costs them](../code/calc/variants/_ogive.py). [A Python reference](../code/ogive/reference) meets the vectors of key generation, of whole runs on cells and on grids, of sections 8 to 12 on dealt keys and ideal kits, of a false claim at place 64 of a stage, and of refused requests. One run of three signers passes over a place with no pick. The vectors of two pairs hold no such place.
