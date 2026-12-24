# A centred row for Glaze: specification

This document gives the specification of the centred row, which is an option in [Glaze's specification](glaze.md). Its contents are the rows and their records, the list of rows and signer sets that a key serves, the integer key check KeyCheck, the nonce with its third width, the public file and the steering rule SteerC that takes it as input, the procedures Make, Rate and Install, the names that bind a file to a pool, what the caller is obliged to do, and test vectors. The proofs of Glaze's forms, in [glaze-centred](../proofs/glaze-centred.md), [glaze-grid-nonce](../proofs/glaze-grid-nonce.md), [glaze-group-keys](../proofs/glaze-group-keys.md), [glaze-joined](../proofs/glaze-joined.md), [glaze-keygen](../proofs/glaze-keygen.md), [glaze-lean](../proofs/glaze-lean.md), [glaze-modules](../proofs/glaze-modules.md) and [glaze-set-counts](../proofs/glaze-set-counts.md), depend on it. The construction is explained in [the idea page](../ideas/test-hidden/glaze-centred.md).

*Words.* The *host* is the machine or calling program that runs a party; in the rules on keys, entries, stops and tables of sections 3 and 8 it is the machine with one store of [Table D of Glaze's proof](../proofs/glaze.md#the-deal-the-reservation-and-the-coordinator), with all parties and processes that use this store.

## 1. What changes

"Section G<i>n</i>" is section $`n`$ of Glaze's specification. Its conventions hold here: the hash H_label, digests of 64 bytes, the draws u64, below and key, and the programs m and pair of section G4. Integers are little-endian, signed ones are in two's complement, and shifts round down. A key with no centred row follows that specification as it stands.

| Where | Change | Here |
|-|-|-|
| G3, rows | a third width dev0, a bar, and a number for each row | 2 |
| G5, deal and key check | a list of rows, fixed before the deal; one check in integers for each row | 3 |
| G6, nonce | polynomial 0 of the second part is drawn at its own width | 3 |
| G8, steering | SteerC in place of Steer | 5 |
| G7 and G9, request, task, coins, toss and Pool1 | they carry the steering name; refusals B0, B5 and B6 | 7 |
| G9, Prove and Answer | the view of a reply also names the challenge | 7 |
| new | Make, Rate and Install | 6 |

The option adds no round, and it adds no field to any message of a block.

**Finer cells, more signers and ML-DSA-87.** The rows of section 2 take the changes of section G13, which [Glaze's Corollary 3](../proofs/glaze.md#larger-rows) covers on its own rows and [Theorem N](../proofs/glaze-centred.md#3-theorem) on these: cells of 11 bits, $`T'`$ signers that each check all $`T' - 1`$ proofs, and the constants and lengths of the format. The list, the tested values and the refusals B0, B5 and B6 take the place of its guard that a key serves one row, and the listed sets of section 3 are the sets that the key check of G5 and G13 covers. Four points are added.

- *The sampler* has [60 lanes](rime-variants.md#2-the-ml-dsa-87-parameter-set) on ML-DSA-87.
- *The chain.* The cap of section G7 on the chain of a request reads 23, for row 12.
- *Keys for* $`N \gt T`$ take the variances of [Glaze's Table 3a](../proofs/glaze.md#theorem), or at 17 of 25 [those of the variants](../proofs/glaze-variants.md#the-rows-and-their-checks), in units of the squares of the row's widths.
- *Key generation.* [Rime's](rime.md#5-key-generation) serves only $`N = T`$ here, with [the changes for Glaze](../proofs/glaze-keygen-all.md#1-the-steps), on all rows with $`N = T`$.

## 2. Rows

A *centred row* has a number, the columns of Table 3 in section G13 and two more. The first is dev0, the total deviation of polynomial 0 of the second nonce part. The second is *bar*, the least count of the test in section 6. The *class* of a key is its format, its widths, $`T`$ and $`N`$. Tables 1 and 2 are the only rows. For each class and each number $`T'`$ of signers they hold at most one centred and one plain row, and [the proof's conditions are checked on each](../proofs/glaze-centred.md#4-the-rows).

| row | format, key widths | $`T`$ of $`N`$ | $`T'`$ | dev1 | dev2 | dev0 | $`B`$ | $`\Lambda`$ | chain $`n`$ | $`K_b`$ | bar |
|-|-|-|-|-|-|-|-|-|-|-|-|
| 1 | 65, (7.2, 1.475) | 5 of 7 | 5 | 112,500 | 24,000 | 45,000 | 798 | 1,751 | 11 | 6 | 4,038 |
| 2 | | 6 of 9 | 6 | 117,500 | 25,000 | 50,000 | 880 | 2,090 | 12 | 8 | 3,984 |
| 3 | | 7 of 10 | 7 | 115,000 | 25,000 | 50,000 | 969 | 2,465 | 13 | 12 | 3,997 |
| 4 | | 8 of 12 | 8 | 120,000 | 25,500 | 50,000 | 1,045 | 2,826 | 14 | 17 | 3,945 |
| 5 | | 9 of 13 | 9 | 120,000 | 26,000 | 55,000 | 1,106 | 3,161 | 15 | 24 | 3,906 |
| 6 | | 11 of 15 | 11 | 125,000 | 27,000 | 50,000 | 1,197 | 3,764 | 17 | 44 | 3,764 |
| 7 | | 13 of 19 | 13 | 130,000 | 28,000 | 50,000 | 1,327 | 4,518 | 19 | 95 | 3,553 |
| 8 | | 13 of 19 | 14 | 125,000 | 26,500 | 55,000 | 1,084 | 3,846 | 17 | 48 | 3,807 |
| 9 | | 13 of 19 | 16 | 120,000 | 25,500 | 55,000 | 890 | 3,392 | 16 | 31 | 3,940 |
| 10 | | 13 of 19 | 19 | 117,500 | 25,000 | 45,000 | 758 | 3,164 | 15 | 24 | 3,983 |
| 11 | | 14 of 20 | 14 | 130,000 | 28,000 | 50,000 | 1,384 | 4,881 | 20 | 136 | 3,554 |
| 12 | | 17 of 25 | 17 | 135,000 | 29,000 | 60,000 | 1,533 | 5,930 | 23 | 388 | 3,212 |
| 13 | | 17 of 25 | 18 | 130,000 | 28,000 | 50,000 | 1,250 | 5,005 | 20 | 154 | 3,574 |
| 14 | | 17 of 25 | 19 | 127,500 | 27,500 | 55,000 | 1,107 | 4,570 | 19 | 100 | 3,645 |
| 15 | | 17 of 25 | 21 | 125,000 | 26,500 | 50,000 | 961 | 4,189 | 18 | 68 | 3,824 |
| 16 | | 17 of 25 | 25 | 122,500 | 26,000 | 50,000 | 810 | 3,877 | 17 | 50 | 3,892 |
| 17 | | 8 of 8 | 8 | 112,500 | 24,000 | 50,000 | 774 | 2,102 | 12 | 8 | 4,036 |
| 18 | | 12 of 12 | 12 | 117,500 | 25,500 | 50,000 | 905 | 2,986 | 15 | 20 | 3,950 |
| 19 | | 16 of 16 | 16 | 122,500 | 26,500 | 50,000 | 1,012 | 3,844 | 17 | 48 | 3,851 |
| 20 | | 17 of 17 | 17 | 125,000 | 26,500 | 55,000 | 1,032 | 4,038 | 18 | 58 | 3,815 |
| 21 | | 20 of 20 | 20 | 127,500 | 27,500 | 55,000 | 1,094 | 4,635 | 19 | 106 | 3,664 |
| 22 | 87, (1.0, 1.0) | 13 of 19 | 13 | 110,000 | 25,000 | 50,000 | 966 | 3,312 | 16 | 28 | 3,770 |
| 23 | | 17 of 25 | 17 | 110,000 | 26,500 | 50,000 | 1,100 | 4,297 | 18 | 76 | 3,402 |
| 24 | | 17 of 17 | 17 | 105,000 | 24,000 | 45,000 | 748 | 2,952 | 15 | 20 | 3,924 |
| 25 | 87, (1.0, 0.663) | 13 of 19 | 13 | 105,000 | 23,000 | 45,000 | 715 | 2,468 | 13 | 12 | 4,005 |
| 26 | | 17 of 25 | 17 | 110,000 | 24,500 | 45,000 | 806 | 3,175 | 15 | 25 | 3,858 |
| 27 | | 17 of 25 | 25 | 100,000 | 21,500 | 45,000 | 452 | 2,212 | 13 | 9 | 4,064 |
| 28 | | 17 of 17 | 17 | 105,000 | 22,500 | 40,000 | 550 | 2,189 | 13 | 9 | 4,032 |

**Table 1.** The centred rows, with cells of 11 bits and $`W = 3.5`$. $`B`$ is in ten-thousandths and $`\Lambda`$ in thousandths of a nat. A block holds $`K_b = \lfloor e^\Lambda/(1 - e^{-W})\rceil`$ attempts, one expected pass of the joint test, since a block serves one call and a failed format spends it.

| row | format, key widths | $`T`$ of $`N`$ | $`T'`$ | bits | dev1 | dev2 | $`B`$ | $`\Lambda`$ | chain $`n`$ | $`K_b`$ |
|-|-|-|-|-|-|-|-|-|-|-|
| 101 | 65, (7.2, 1.475) | 5 of 7 | 5 | 10 | 115,000 | 20,250 | 910 | 2,000 | 12 | 8 |
| 102 | | 6 of 9 | 6 | 10 | 117,500 | 20,750 | 1,030 | 2,440 | 13 | 12 |
| 103 | | 7 of 10 | 7 | 10 | 120,000 | 21,250 | 1,100 | 2,790 | 14 | 18 |
| 104 | | 8 of 12 | 8 | 10 | 122,500 | 22,000 | 1,190 | 3,210 | 15 | 28 |
| 105 | | 9 of 13 | 9 | 10 | 125,000 | 22,500 | 1,250 | 3,560 | 16 | 41 |
| 106 | | 11 of 15 | 11 | 10 | 127,500 | 23,500 | 1,360 | 4,260 | 18 | 90 |
| 107 | | 13 of 19 | 13 | 10 | 132,500 | 24,250 | 1,520 | 5,150 | 21 | 249 |
| 108 | | 13 of 19 | 19 | 11 | 120,000 | 21,250 | 858 | 3,569 | 16 | 39 |
| 109 | | 14 of 20 | 14 | 10 | 132,500 | 24,750 | 1,570 | 5,520 | 22 | 375 |
| 110 | | 17 of 25 | 18 | 11 | 132,500 | 24,000 | 1,399 | 5,583 | 22 | 372 |
| 111 | | 17 of 25 | 25 | 11 | 122,500 | 22,000 | 931 | 4,435 | 19 | 95 |
| 112 | | 8 of 8 | 8 | 10 | 115,000 | 20,500 | 890 | 2,410 | 13 | 12 |
| 113 | | 12 of 12 | 12 | 10 | 122,500 | 22,000 | 1,040 | 3,420 | 16 | 35 |
| 114 | | 16 of 16 | 16 | 10 | 127,500 | 23,250 | 1,160 | 4,390 | 19 | 100 |
| 115 | | 20 of 20 | 20 | 10 | 130,000 | 24,500 | 1,260 | 5,310 | 21 | 296 |
| 116 | 87, (1.0, 1.0) | 13 of 19 | 13 | 11 | 115,000 | 22,750 | 1,115 | 3,812 | 17 | 59 |
| 117 | | 17 of 25 | 17 | 11 | 120,000 | 23,750 | 1,287 | 5,006 | 20 | 228 |
| 118 | 87, (1.0, 0.663) | 13 of 19 | 13 | 11 | 112,500 | 21,250 | 808 | 2,781 | 14 | 18 |
| 119 | | 13 of 19 | 19 | 11 | 105,000 | 19,500 | 466 | 1,975 | 12 | 8 |
| 120 | | 17 of 25 | 17 | 11 | 120,000 | 22,750 | 908 | 3,565 | 16 | 47 |
| 121 | | 17 of 25 | 25 | 11 | 107,500 | 20,250 | 496 | 2,418 | 13 | 12 |
| 122 | | 17 of 17 | 17 | 11 | 110,000 | 20,750 | 619 | 2,456 | 13 | 13 |

**Table 2.** The plain rows that a list may hold beside them, in the units of Table 1. Those with 10 bits are from Table 1 of section G3, and those with 11 bits from Table 3 of section G13. They take Steer. Rows 8, 9, 12, 14, 15, 20 and 24 have no plain row of their size, and at 17 of 25 on ML-DSA-65 none with 17 signers meets the proof's conditions.

```text
cell = (q - 1) / 2^bits                  4092 at 11 bits: cells = image // 4092, pads and sums mod 2048, 352 k bytes an attempt
var1 = (dev1^2, T');   var2 = (12 dev2^2 - T' cell^2, 12 T');   var0 = (12 dev0^2 - T' cell^2, 12 T')
m0 = ceil(702 B / 100000);   b = mul(S, B 2^64 // 10000) >> 64;   level = units(Lambda 2^64 // 1000);   the rest as in G3
format 65:  k = 6, l = 5, tau = 49, beta = 196, omega = 55, ctilde of 48 bytes, spread 4476, smoothing 1183
format 87:  k = 8, l = 7, tau = 60, beta = 120, omega = 75, ctilde of 64 bytes, spread 5490, smoothing 941
row name (16 bytes) = format (65 or 87) || bits || T' (2 bytes) || dev1 || dev2 || dev0 (4 bytes each)
row record (168 bytes) = number, format, the two key widths in thousandths, T, N, T', bits, dev1, dev2, dev0, B, Lambda, n, K_b, bar,
                         m0, b, half_b2, level, far (as in G7), 8 bytes each;   dev0 = bar = 0 on a plain row
```

The row name is an input to the trials of Rate. The record holds every number of the row that a pool reads. It enters the name of a centred pool, and section 9 fixes all 50 records.

## 3. The list, the key check and the nonce

**The list** of a key names the rows at which it may sign: their count in one byte, then their numbers, one byte each. The signer sets that the key serves are named with it, before any seed of a deal, run or piece is drawn. We call them the *listed sets*, and they are public. The string *sets* holds their count in 4 bytes and then each set in 4 bytes, with bit i for party i. A count of 0 stands for all sets of the listed sizes. With fewer sets, or with no row for $`T`$ signers, the key is no longer $`T`$ of $`N`$: it dies once each listed set holds a lost or unwilling party. At 17 of 25, tolerating any $`f`$ such parties takes at least $`\binom{25}{f}/\binom{8}{f}`$ sets of 17, which is 4, 11, 42, 181 and 949 for $`f`$ = 1 to 5. The application picks sets that cover the losses that it must tolerate.

```text
CheckList(class, list, sets):   (L1) the numbers rise, each stands in Table 1 or 2, and at least one stands in Table 1
                                (L2) each row has the class of the key
                                (L3) the sets rise as integers, and each lies below 2^N and has the size of a listed row
Deal(class, list, sets, arg, seed):  CheckList, and arg is one of the argument's two sets of parameters (G10), else refuse;   seed has 32 fresh bytes
 1  deal as in G5, from the first 32 bytes (N = T) or 64 bytes (N > T) of H_glaze/deal-list(seed, list, sets);
    for N > T the pair keys and own keys are 32 fresh bytes each, which no stream of the deal reads
 2  for each row of the list, each listed set S of its size and each i in S:  KeyCheck(the scaled rest of i in S, D, row)
    at a failure, deal again from a fresh seed;   refuse shares of S with an entry of 2^40 or more, or whose sum less D u_0 does not have the image D t mod q,
    a t0 beyond 2^12, a u_0 of 2^36 or more, at N = T a rest other than the share, a zero rest beside a share, and the keys that G5 refuses
 3  reserve the key as in G11;   give each party the string of G5, the list, sets, the public key, the description of G11 (with t0, u_0 and arg) and, in secret and unchanged, its pair keys, its own key and
    an entry for each listed set S that holds it and each listed row of that size:  the version 1, the party's and the row's number, S, share, rest, D, kappa and the digest
    H_glaze/entry(g, the version, the party's and the row's number (1 byte each), S and D (4 bytes each), share and rest (8 bytes a value),
                  kappa_0..127 (4 bytes each), the party's keys for the members of S in order, its own key at its own place), on ten parts;
    erase all that G5 lists, the pair keys and own keys among them, in the order that step 3 of the reservation in G11 gives
```

No call reserves a key in step 3, the stop at a faulty entry (under *Tested values* below) is the caller's, and the deal for $`N \gt T`$ runs in tests only. [Table D of Glaze's proof](../proofs/glaze.md#the-deal-the-reservation-and-the-coordinator) gives the inputs of these steps, and it binds.

A party runs CheckList when it takes its key, and keeps the list and the sets with the key. It never takes them from the coordinator or from the store of the file, and no row or set is added later. Where [Rime's key generation](rime.md#5-key-generation) makes the key, the group description carries the list, the string sets is formed as 4 zero bytes, which name the set of all parties, its test (V1) refuses all but $`N = T`$ and runs CheckList with the class that its own fields give, and its key check runs at each row. The list then enters pid, all views and gid, and the description also carries the argument's set of parameters, where (V1) refuses all but the two of section G10. The host keeps [the rule on <i>g</i> of key generation](glaze-keygen.md#5-what-the-caller-must-ensure), with gid for kid, the certification for step 13 and Recover for Load, so it records $`g`$ on disk before it certifies and keeps this record over restarts. The sentences there on strings and seeds do not carry over: Rime's seed is the only way to the share, and it stays for the life of the key. A host notes a named gid only beside the description on whose channel it came, and only if data, filed or sent with the word, pass Check with this gid and the pid of this description, since another group served by the same host could else have its approvals filed under the gid of this key. A failure of Check, of the search for the own place or of the mac in Recover changes nothing, since anyone may supply the data. [The steps](../proofs/glaze-keygen-all.md#1-the-steps) fix the version, the class and the own key. No crate runs this form. [Table A of the proof](../proofs/glaze-centred.md#inputs-of-the-forms-with-no-code) gives its inputs, and it binds.

**One rest.** For $`N = T`$ the rest is the piece, with D = 1. For $`N \gt T`$ the dealer alone forms shares and rests, by [the deal of big keys](rime-wider.md#11-keys-with-every-group-of-each-size-for-a-test-of-the-callers-own), on the scale D = lcm(1, ..., $`N - T + 1`$), at most 2,520. It hands out no seed, piece or noise, and a party forms no share or rest. [Key generation](glaze-keygen.md) is the form in which parties derive them from seeds. An outsider takes a dealt key as in [Glaze](glaze.md), with the list of holders, $`T`$, $`N`$ and the listed sets and rows from the dealer, in one authenticated string.

**KeyCheck** is one integer program for every listed row, plain ones too, so that the dealer and each party get one $`\kappa`$ and one verdict from one rest. It takes the place of the check of section G5, whose steps 1, 2, (K2) and (K4) stand in real numbers. Write top1/den1, top0/den0 and top2/den2 for var1, var0 and var2 less $`16^2`$, where (num, den) less $`16^2`$ is (num - 256 den, den). On a plain row var0 is var2, and step 1 still takes three quotients. On a centred row $`\Gamma`$ divides the term of polynomial $`\ell`$, the first of the second part, by $`\sigma_{0,0}^2`$ = top0/den0. The reserve $`\omega^2`$ is the larger of $`1200^2/\sigma_{0,2}^2`$ and $`32c^2/\sigma_{0,1}^2`$, with the smoothing constant $`c`$ of the format and no other. S and half_B2 follow section G3, from the m0 and b of section 2.

```text
C_i = the first output of cossin(i 2^39), for i = 0..511                              cos(pi i / 256), 48 bits after the point
at(p)_z = 2^48 p_0 + 2 (sum over t = 1..127 of p_t C_(t (2 z + 1) mod 512)), for z = 0..127           the values at the roots
om = max(mul_div(1200^2 den2, 2^64, top2), mul_div(32 c^2 den1, 2^64, top1));   inv = div(2^64, 2^64 - om)

KeyCheck(xhat, D, row):                                             the rest is xhat / D
 1  a1, a0, a2 = the sums of xhat_j xhat_j* over j < l, j = l and j > l;   for t = 0..127:
        G_t = mul_div(a1_t, 2^64 den1, D^2 top1) + mul_div(a0_t, 2^64 den0, D^2 top0) + mul_div(a2_t, 2^64 den2, D^2 top2)
 2  (K4) room = 2 half_B2 - (2^72 // 10^6) - 2^12 - tau G_0 >= 0;   then spread isqrt(2 (sum over t = 1..127 of G_t^2)) <= 100 room
 3  target_z = ((S >> 20) isqrt(max(mul(at(G)_z >> 48, inv), 2^44) << 64)) >> 76               32 bits after the point
 4  kappa_t = (sum over z of target_z C_(t (2 z + 1) mod 512) + 2^86) >> 87 for t = 0..127, cut to [-364, 364] for t >= 1
 5  kappa_0 = kappa_0 + 1 - ((the least over z of (at(kappa)_z - 2^16 target_z)) >> 48);   kappa_128 = 0, kappa_(256 - t) = -kappa_t
 6  (K1) |kappa_0| <= 29524;   (K3) as in section G5, on all 256 coefficients, with tau and spread
```

The check fails at the first test that fails, and (K2) needs no test ([Lemma N6](../proofs/glaze-centred.md#2-lemmas)). A build may also fail at once where an entry of xhat reaches $`2^{21}`$ in size, since room is then negative on every row for D up to 2,520. With that test first, and the sign of room tested before the squares of step 2, each value on the rest fits a signed word of 128 bits.

**Tested values.** For a listed set $`S`$ that holds it and a listed row of size $`\lvert S\rvert`$, a party's *tested values* are g, the row's number, $`S`$, the share and the rest with their scale D, $`\kappa`$, $`\kappa^{-1}`$, $`\varphi`$ and the variances that the check read. They serve this key, set and row only: a rest tested at one row signs at no other, and a share serves no other set. The party takes share, rest and $`\kappa`$ from the dealer, as Glaze's code does. At each load, once the tag of section 8 holds, it refuses an entry whose version is not that of its build, whose row or set is not listed, whose set has another size than the row, does not rise below $`N`$ or lacks the entry's number, or whose lengths or D are not those of the row. These tests read public fields only. It then tests the digest, since for $`N \gt T`$ no other step tests more of the share than its size before it answers. The digest is as secret as the share, and it finds faults only: against someone who can replace an entry whole, the channel needs a tag under a key that the adversary lacks, and nobody else writes the store. At each load it also refuses a scaled share with an entry of $`2^{40}`$ or more in size and, at $`N = T`$, a share other than the rest, which (V1) tests again and a loaded key always passes, and at each load, never at a request, it runs KeyCheck on this rest at this row, all in constant time, since the values that shape the nonce have no meaning on a rest or $`\kappa`$ that fails it. It refuses the entry unless this run passes and returns the $`\kappa`$ of the entry, which it compares in constant time too. On a sound entry and build it gets the $`\kappa`$ and the pass of the deal, so it has no verdict of its own. A failure of any of these tests shows a faulty dealer, build or store. The party stops signing, and if a second run confirms the failure it drops its pools and signs no more under this key, for any set. It writes this stop to disk, under its own number with the name of the deal, which holds $`g`$, or with kid or gid, and never under $`g`$ alone, so a restart keeps it and a faulty entry of a false deal bars no other key. Only the confirmed stop is written, and a drop of the key keeps it. The version names the form of an entry, the tests of a load, KeyCheck among them, and the numbers of the rows, which the digest does not read, and a build that changes one of these raises it, unless it only adds a test that step 2 of Deal has made in each build of this version, which no dealt entry fails. So a build that raises it refuses older entries on a public field, and their key serves on its own build or is dealt again (a key that comes with no own key is dealt again, as section G11 says). A host keeps the version with the entry, and passes 0 for an entry that names none. A build that runs a false check under the same version confirms its own failure, so it can end the key at a party for good. On a key from [the five rounds](glaze-keygen.md) the version of the description serves in the same way for the form, KeyCheck and the test on the length of a rest, and cd for the numbers of the rows. Where the stored values name no version of the check, any build with another check can end the key. A stop after a failed tag, digest or test on public fields, or after (G9) or (G11) of key generation, is not written, since nobody else writes the store, and a sound store or build may serve again there. So a load tells three refusals apart: on public fields, at the digest, and after a true digest. A written stop ends the key in each process of the host, and the host loads no entry under a number and name that have one, which no call of the code tests. A crash before the write, or a restore of older bytes, undoes it, and no rule here prevents that. A wrong name or list from the host's own lookup fails in the same way, so the tag on an entry also covers its version, the name, the list and the sets, which are stored beside it, and the second run takes the values that pass this tag before the party stops for good. Nobody else acts on its word. Under key generation, [the redraw in Piece, in round 3 and inside (V8)](../proofs/glaze-keygen-all.md#1-the-steps) of each run and each Recover, runs this program at all listed rows, on the piece unscaled.

**The nonce.** It has three variances: $`\sigma_{0,1}^2`$ = var1 less $`16^2`$ on the first part, $`\sigma_{0,0}^2`$ = var0 less $`16^2`$ on polynomial $`\ell`$, and $`\sigma_{0,2}^2`$ = var2 less $`16^2`$ on the other polynomials. Step 4 of section G6 draws $`\mathbf{n}_0`$ at $`\sigma_{0,1}^2`$ and $`\sigma_{0,2}^2`$, as before. It then replaces polynomial $`\ell`$ by Sample1 at $`\sigma_{0,0}^2`$, on the next bytes of the same stream. Only then is $`\mathbf{w}`$ formed. It reads the final $`\mathbf{n}_0`$ and divides each term by the variance of its polynomial, and the $`\Gamma`$ behind $`\varphi`$ takes the same three divisors. A build that misses one of these places still signs (variants with var2 [in w](../code/experiments/attacks-glaze/variants/centred-narrow-w.toml) or [in the Γ behind φ](../code/experiments/attacks-glaze/variants/centred-narrow-phi.toml), with [w from the first draw](../code/experiments/attacks-glaze/variants/centred-first-draw.toml), and with [one draw](../code/experiments/attacks-glaze/variants/centred-one-draw.toml)), and [its releases show the direction of the rest at each root](../proofs/glaze-centred.md#5-what-fails-without-each-rule). A return to step 4 repeats both draws. Sample1 is [Rime's Sample](rime.md#9-the-accept-test-masks-and-the-sampler) on four lanes, read from bit planes, with the Table, Ladder and levels of its variance:

```text
Sample1(D, V):  F = the length of levels;  read 369 + 4 F words u64 from D;  for i = 0..63:
    X = the integer whose bit p is bit i of word p;   for lane p = 0..3:
        idx = bits p + 4 r of X, r = 0..7;   sign = bit 32 + p;   hi = bits 36 + p + 4 r, r = 0..35
        lo = ((X >> 180) xor (X >> 240 + p) xor (X >> 303 + 2 p)) mod 2^60;   fair bit r = bit 369 + p + 4 r
        x[64 p + i] and the count of ties as in Sample
    if a string has four ties, the failure is opened and the draw is made again on the next words
```

Sample1 is the type Planes of [the crate gauss](../code/common/gauss/README.md) with one polynomial. The two draws must read disjoint bytes. Shared bytes would tie polynomial $`\ell`$ to a few values in each lane of the other polynomials.

## 4. The lattice and the file

Since $`q = 16 \cdot 2\gamma_2 + 1`$, a value $`x = 2\gamma_2r_1 + r_0`$ has $`16x \equiv 16r_0 - r_1 \pmod q`$. So $`16x \bmod^\pm q`$ is 16 times the distance of $`x`$ from the centre of its interval of HighBits, within 16. An offset $`\mathbf{y}`$ on column 0 centres row 0 of the commitment $`\mathbf{W}`$ if $`16(\mathbf{W}_0 + \mathbf{A}_{00}\mathbf{y})`$ is short modulo $`q`$. That asks for a close vector in

```math
L = \lbrace(\mathbf{u}, 14\mathbf{v}) : \mathbf{v} \in \mathbb{Z}^{256},\ \mathbf{u} \equiv 16\mathbf{A}_{00}\mathbf{v} \pmod q\rbrace \subset \mathbb{Z}^{512} .
```

$`L`$ reads $`\rho`$ through $`\mathbf{A}_{00}`$ only, which ExpandA makes alike in both formats. Let a basis have rows $`\mathbf{b}_j = (\mathbf{U}_j, 14\mathbf{Y}_j)`$ for $`j = 0, \dots, 511`$, and Gram-Schmidt coefficients $`\mu_{ij}`$. As $`(q\mathbf{e}_p, 0) \in L`$, there is an integer matrix $`D'`$ with $`\sum_j D'_{jp}\mathbf{b}_j = (q\mathbf{e}_p, 0)`$. As $`q \equiv 1 \pmod{16}`$, $`D' \bmod 16`$ is the transpose of the first 256 rows of $`(\mathbf{U} \vert \mathbf{Y})^{-1} \bmod 16`$.

| Part | From byte | Content |
|-|-|-|
| Dual | 0 | Dual[j][p] = $`D'_{jp} \bmod 16`$ for j < 512 and p < 256: the half-byte p mod 2 (low half first) of byte 128 j + p // 2 |
| Mu | 65,536 | Mu[j][i] = $`\lfloor 512\mu_{ij}\rceil`$ for j = 0..191 and then i = j + 1..511: 2 bytes, signed |
| Y | 225,088 | Y[j][p] for j < 512 and then p < 256: 3 bytes, signed (only the value mod $`2^{24}`$ matters) |
| v0 | 618,304 | 256 values of 3 bytes, signed: the second half, over 14, of a short vector of $`L`$, not zero |

**Table 3.** The *file* has 619,072 bytes, and every string of this length decodes. Its digest is bd = H_glaze/basis(rho, file).

## 5. The rule

Write sgn_n(a) = ((a + 2^(n-1)) mod 2^n) - 2^(n-1). No sum saturates. As in section G8, phase(v) = ((v << 16) + q // 2) // q mod 2^16 for v in [0, q), and coarse(v) = ((v + 8) >> 4) mod 256.

```text
Centre(w):                                  w: 256 values in [0, q)
 1  f_p = ((phase(w_p) + 128) >> 8) mod 16                              the place in the interval, in sixteenths
 2  g_j = ((sum over p of Dual[j][p] f_p + 8) mod 16) - 8               for j = 0..511
 3  for j = 191 down to 0:
        a   = sgn_32(512 g_j + sum over i > j of Mu[j][i] g_i + 4096)
        g_j = sgn_16(g_j - 16 (a >> 13))
 4  y_p = sgn_24(sum over j of g_j Y[j][p]) >> 4                        in [-2^19, 2^19)

SteerC(mu, x):                              A_0, A_1: the first two columns of A;   P = A_0 v0 mod q, once for each file
 1  W = (cell x + (cell / 2) T') mod q
 2  r_0 = (((isqrt(dev2^2 + tau 2^26 // 12) * 24 // 10) << 16) // q) >> 4;   r_1 = dev2 * 24 // 10
 3  for b = 0..7:
        V = W + X^b A_1 mod q;   y_b = Centre(row 0 of V);   V = V + A_0 y_b mod q;   c1 = coarse(phase(V) + 2048)
        for e = 0..511:  c0 = coarse(s_e phase(X^(e mod 256) P)), with s_e = 1 for e < 256 and -1 otherwise,
                         and phase(-y) read as -phase(y) mod 2^16
            u = c1 + c0 mod 256;   score = sum over all 256 k places of max(r_0 - min(u, 256 - u), 0)^2
    keep the first (b, e) in this order with the least score
 4  U_0 = y_b + s_e X^(e mod 256) v0 mod q, centred in [-(q-1)/2, (q-1)/2];   U = (U_0, X^b, 0, ..., 0)
    (hi, lo) = Decompose(W + A U mod q), as in FIPS 204
 5  near = the six places of largest |lo|, in falling order of |lo|, the lower place first at a tie
 6  steps 6 and 7 of Steer, with the constants of the format: the 64 choices, admissibility, the rule on x[0][0], the score
```

Steps 2 and 3 of Centre are nearest plane on the rounded target. Only bits 13 to 24 of a reach g_j, so any wrapping word of 25 bits or more serves. Above index 191 the Gram-Schmidt lengths of a true file are under $`q/100`$,<sup>[measured](../code/glaze/centred/runs/files.txt)</sup> so these coordinates are only centred. $`L`$ is a module, so $`X^e\mathbf{v}_0`$ stays short: it moves row 0 a little and draws the other rows afresh. The index $`(b, e)`$ takes the place of Steer's offsets.

**One pick for each attempt.** Score runs SteerC on the pool's tables and keeps the pick. Prove and Answer read the kept pick and never steer again. Where [the coordinator sends the challenges](../proofs/glaze-variants.md#three-cheaper-parts-and-a-centred-row), Score tests each sent $`\tilde{c}`$ before it reads $`\kappa`$, marks the attempt void and sends 0 if it is not admissible, and keeps it otherwise, Prove refuses a void attempt, rule 5 of that form runs SteerC at Prove and compares with it, and Answer reads the kept $`\tilde{c}`$. A failed test of that rule names nobody, since cells, paths and seeds pass through the coordinator.

**Combine** is unchanged, with this $`\mathbf{U}`$. With responses masked modulo 1,048,583 the coordinator reads the integers of step 4 and $`\mathbf{u}_0`$ as centred integers modulo that prime, and verifies the signature as that form asks. A party then holds its share as the integer vector on the scale D, or as its centred residue modulo this prime, so a key of version 1 of key generation, and each entry that is kept from it, never takes this form. At $`N \gt T`$ no test of section 3 sees a share that was kept modulo $`q`$, so no step reduces a share modulo $`q`$, and the dealer also tests the sum of the shares over the integers, as [the joined form](glaze-joined.md#3-keys-nonce-score-and-rotation) does. The dealer's description names both forms, a third one with fewer verifiers and how entries hold shares, the tag on an entry covers them, and no request picks one. A generated key takes none of the three, since no description of key generation has a field for them. No crate runs these forms on these rows, and Theorem N is for keys with none of the three. [Tables A and B of the proof](../proofs/glaze-centred.md#inputs-of-the-forms-with-no-code) give their inputs, and they bind.

## 6. Making, testing and installing the file

**Make** is not normative. It holds no secret, may use floating point, and reads only $`\rho`$, the list of rows, coins of its own and its own list of offered vectors, in a process apart from the deal and from all signers. Our maker runs these steps.

1. Start from the rows $`(q\mathbf{e}_j, 0)`$ and $`(16X^j\mathbf{A}_{00} \bmod q, 14\mathbf{e}_j)`$, for $`j \lt 256`$.
2. Run four stages, at block sizes 2, 10, 20 and 20. A stage repeats *sweeps* until the potential $`\sum_i (512 - i)\log_2\lVert\mathbf{b}_i^\ast\rVert`$ falls by at most 2,000, 300, 300 and 100 in a sweep.
3. A sweep is two passes. A pass runs Seysen's reduction on the whole basis, cuts the rows into segments of 128, shifted by 64 in the second pass, and reduces each segment alone. A segment runs eight such passes on pieces of 40 rows, and a piece gets LLL at $`\delta = 0.99`$ and one tour of BKZ.
4. End with Seysen's reduction of the whole basis, in its recursive form ([[Ducas, Pulles, Stevens 2025](https://eprint.iacr.org/2025/774)], section 2.2, Definition 1 and Algorithm 1).
5. Take $`\mathbf{v}_0`$ from $`3.2 \cdot 10^6`$ tries of nearest plane from 0 on the rows under 160, each after four random steps of $`\pm 1`$ among rows 110 to 159. Among the shortest 1 in 64, keep the vector whose first half costs the fewest hints at a noise of 70,000, with a fifth of a hint for each $`20{,}000^2`$ of mean square in $`\mathbf{v}`$, its second half over 14. The shortest vector found serves too.

Step 4 is necessary. Centre keeps g in 16 bits and multiplies it by entries with 9 bits after the point, so g must stay small, and it does when the dual basis is short. On one basis, at the same potential and $`\mathbf{v}_0`$, size reduction in place of step 4 gave $`\lvert g_j\rvert`$ up to $`2^{18.9}`$ in place of $`2^{9.3}`$ (on key 1, over 400 targets, 392 of them with a wrap), and Rate then counted 171 and 431 against bars of 3,212 and 3,858.<sup>[measured](../code/glaze/centred/examples/measure/main.rs)</sup>

Any maker should stop on values, since its sweeps are not ours. It aims at (T1) a potential under 2,206,000, (T2) entries of Mu that fit 16 bits, (T3) $`\lvert g_j\rvert \lt 2^{11}`$ on 400 uniform targets with no wrap (ours fixes them once and does not look for wraps), and (T4) a pass of Rate at each centred row of the list. At a miss of T1 to T3 it runs more sweeps. At a miss of T4 it replaces $`\mathbf{v}_0`$ by $`X\mathbf{v}_0`$, which keeps the set of offsets and draws new trials for all rows, and after two such turns it takes a new $`\mathbf{v}_0`$ or more sweeps. In [our maker](../code/glaze/centred/README.md) one call gives up after four more stages, and then drops its rows, or after four vectors. A start from the rows of step 1 in an order that a seed gives, each half on its own, keeps its rows, and further calls add a stage or offer other vectors. A new start in the same order, on the same key, build and machine, repeats its sweeps, and it offers most of the old sets of offsets again unless its caller hands it the list of them. Our maker runs these tests, but for the wraps of (T3). After a start under a seed or a further stage it offers files also on a basis that misses (T1) or (T3), so its caller asks first whether they hold.

**Who makes it.** Anyone may. A dealer can hand the file out after the key, since $`\rho`$ leaves only at the hand-out of [Table D](../proofs/glaze.md#the-deal-the-reservation-and-the-coordinator). After a key generation the least party, or anyone whom it pays, sends it through the coordinator before the first centred pool. The file enters no round, view or identifier of the key. If it is lost, a new one serves new pools. If a file misses a bar or does not come, whoever its maker is, another file is made. Nobody deals again for want of a file, and nobody chooses $`\rho`$ to reuse a file.

**Rate** is the *public test of the file*. It plays 4,096 attempts with public noise, counts those that pass the hints and the box on column 0, which are all that a file can move, and hashes the picks.

```text
Rate(file, row):   for r = 0..4095, with D = H_glaze/rate(bd, row name, r as 2 bytes):
 1  mu = 64 bytes;   x = 256 k values: 2 bytes each, mod 2^bits;   t0' = 256 k values: 2 bytes each, mod 8192, less 4095
 2  pick = SteerC(mu, x) with t0' in place of t0;   pick_r = its ctilde, or as many zero bytes if it is void
    the trial fails if it is void;   V = W + A U mod q, as in its step 4
 3  noise(dev) = 256 values m(dev, g), for the values g of 128 calls of pair(D), in order
 4  y = noise(dev1);   the trial fails if max |y + U_0| >= gamma1 - beta
 5  for each row i in order:  e_i = noise(dev0 if i = 0, else dev2);   r_i = V_i - e_i + c t0'_i mod q
                              h_i = 1 where HighBits(r_i) differs from the pick's w1_i
 6  the trial passes if UseHint(h, r) = w1 everywhere and h has at most omega ones
    the file passes if at least bar trials pass;   pd = H_glaze/rate-picks(pick_0 || ... || pick_4095)

Install(file, row):   (B1) the application approves the call;   (B2) the file has 619,072 bytes
                      (B3) row is a centred row of the key's list;   bd = H_glaze/basis(rho, file), from the bytes
                      (B4) Rate passes, unless this build has passed it on this bd and row and kept pd
                      sn = the row's number (1 byte) || H_glaze/steer-name(row record, bd, pd)
                      keep the tables, built from these bytes and the key's A and t0, under this key (its tr and t0) and sn
```

One file serves all centred rows of a key, and each row has its own run of Rate. A maker can draw the trials again for free, so a pass bounds progress only. A party may keep the verdict and pd, under bd, the row and the name of its build, in the store that guards its key. Where a build picks its kernel at run time (with AVX-512, with AVX2 or with neither), the name includes the kernel in use. A false pair shows no secret, but it can [let two builds that differ into one pool](../code/experiments/attacks-glaze/variants/centred-name.toml). The party computes bd from the bytes at each load, and runs Rate again when its build or kernel changes.

## 7. Naming the file in a pool

The *steering name* sn has 65 bytes. A pool on a plain row leaves it out everywhere, so the vectors of section G12 stay, and the two forms never share an input, since parts carry their lengths.

```text
request    = the set, the count B of blocks and sn;   the row is the one that sn numbers, or with no sn the plain row of the set's size
             (B0) in this order, before the engine starts, else refuse:  the set rises, lies below N and holds the party, as in (V1);
                  B5 holds for this set and sn;  B6 holds
             the party builds the attempts B K_b, the chain n, far and the task from the row
task name  = H_glaze/pool-task(B K_b, n, far, sn)
coins      carry the pool id, the set, the member, g, the chain, far and sn (take_coins, and a dealer's coins too)
Pool1:     (V1), with the row that the coins name;   the coins' g is the key's and their chain and far are the row's, else refuse
           (B5) the coins' sn is one that the party installed for this key, and its row has the size of the set;
                or there is no sn, and the list holds a plain row of this size
           (B6) the party holds tested values for this key, this set and this row (in place of (V1)'s test on the set of the key)
           the pool takes the row, the tables kept under this key and sn and these tested values, and keeps them until it ends
toss seed  = H_glaze/toss(tr, sn, pool id, then the members as before)
Prove:     on a centred row the view begins with H_glaze/pick-view(content, the kept ctilde of attempt k) in place of the content
Answer:    (V13') compares this field with the party's own;   the statement and the masks read the content, as before
```

Each later step reads the row from the pool: the share, the rest, the variances, $`\kappa`$, $`\kappa^{-1}`$ and $`\varphi`$ of the party's own nonce, score and response, b, half_b2 and m0 in each proof that it makes or checks, and level and window in (V12). The coordinator holds the same file and sends sn once, with the request. The name stays out of g, the digest of the group.

Install refuses at B1 to B4 and changes nothing. Members with two files, two records of the row, or builds that pick differently in Rate hold two tasks, so the engine's session ends at its first step, or by its first echo if the coordinator sends each member its own name and task. With dealt coins, a member that has not installed the named sn refuses at B5, and two names give two toss seeds, so (V3d) ends the pool. Builds that pass Rate with one pd and still pick differently on a called attempt hold two views, so [(V13') ends the block](../code/experiments/attacks-glaze/variants/centred-view.toml). Plain rows keep Glaze's view, and no hostile bytes reach Steer. None of these refusals names a party or reads a secret. No name reads the argument's set of parameters (see section 8).<sup>[measured](../code/experiments/attacks-glaze/tests/centred.rs)</sup>

## 8. What the caller must ensure

The rules of section G11 apply, together with those below. [The proof](../proofs/glaze-centred.md#5-what-fails-without-each-rule) shows what fails without most of them.

- The list and the sets come from the dealer or the description, before any seed of a deal, run or piece is drawn, and are kept with the key. So are the argument's set of parameters and the forms and fields of section 5: no name reads the argument's set of parameters, so members that hold unlike sets of the argument's parameters name an honest party when they read a reply to Prove, since the salts differ in length (limit (2) of section G11).<sup>[measured](../code/experiments/attacks-glaze/tests/centred.rs)</sup>
- The dealer, key generation, Recover and each load run this one KeyCheck, on one integer rest. Under a dealt key with $`N \gt T`$ only the dealer forms rests, for sets that were listed before the deal.
- Entries, pair keys with the own key, the list and the sets travel and are stored unchanged, the first two in secret, under a tag whose key the adversary lacks, and the digests are tested at each load. A writer who sees whether a load passes [reads the store byte by byte](../code/experiments/attacks-glaze/tests/loads_store.rs), under a tag too, so nobody else writes it.
- Tested values, the share among them, serve their own key, set and row only, and tables their own key and sn, since two keys on one $`\rho`$ give one sn for one file and row.
- Tables hold the $`\mathbf{t}_0`$ of the record under which they were installed, and sn does not read it. The code compares it with the $`\mathbf{t}_0`$ of the group, which a host that installs and builds under one false record passes. So a host installs under the dealer's record only and drops the tables with the key. Tables of a false record changed 234 picks of 256 under the true key, and ended the block with no name.<sup>[measured](../code/experiments/attacks-glaze/tests/centred.rs)</sup>
- Coins reach Pool1 with the set, g, chain, far and sn of the request that the engine ran.
- A pool keeps the row, tables and tested values that it took at Pool1. A later Install serves later pools.
- An attempt has one pick, which Score keeps.
- The digest bd comes from the bytes, at each load. A kept pass of Rate serves the build and kernel that ran it. The code's pass does not name them, so the host keeps their name beside it, as section 6 asks.
- A pool takes its samplers and $`K_b`$ from its row.
- The draw, $`\mathbf{w}`$ and the $`\Gamma`$ behind $`\varphi`$ read the same three variances, and $`\mathbf{w}`$ reads the final $`\mathbf{n}_0`$.
- No sum saturates, and a build passes section 9 on each of its kernels before it deals, generates, takes, loads or recovers a key.
- A centred row is never steered by Steer. That is safe, and it passes the format 3 to 59 times in 100 ([all 28 rows, 600 attempts each](../code/glaze/centred/runs/whole.txt), errors up to 2).

## 9. Test vectors

[A reference in Python](reference/glaze_centred.py), in exact integers but for the reals of the nonce, prints all lines but the last block, and reads [the file *reduced*](reference/glaze-centred-reduced.bin). [Glaze's crate](../code/glaze/core/tests/lines/printed.rs) gives the lines of Centre, SteerC and Rate too (its test forms the score of the kept offset from section 5, and of the picks inside Rate it gives only ctilde), and [a program in C](../code/glaze/core/reference/centred.c) written from this text gives all lines of Centre, SteerC and Rate. Here rho is 32 bytes of value 1. A *digest* of a list is the first 16 bytes of H_glaze/test-digest on one part, its values joined as 4 bytes each. The digest of g covers all 512 values after step 3. As a control, a saturating sum in step 3 changes y on the files stream, least, most and leastM.

```text
stream   the first 619,072 bytes of H_glaze/test-file() (it begins e20e2fe046b13a54)        ones   every byte ff
least    stream with every entry of Mu = -2^15, and entry i of Y || v0 = -2^23 unless i mod 3 = 2
most     the same with 2^15 - 1 and 2^23 - 1            leastM   stream with every entry of Mu = -2^15
unit     zero bytes but byte 618,304 = 1                reduced  a true file, SHA-256 c401dd37a5b3176d3c9ede8949467ec751d7f67f0149e65ac432dfc81cdf9a00
w        256 values u64 mod q of H_glaze/test-w():  2790154 2359714 7256113 5648329 ...;   f = 5 8 14 13 12 4 13 11 7 8 10 12 8 11 13 4 ...
noise(50000) on H_glaze/test-noise():  78194 -14076 4289 33064 40694 -67851 ...

Centre(w)  bd (16 bytes)                     g after 2 [0..5]    g [0..3]                      y [0..3]                        digest of g, digest of y
stream     63087a7b4f7b0a96c6844d8849393c5d  0 -6 -6 -7 -2 6     22064 19114 -15926 -15015     370052 159761 30256 -424681     072832b45e0b2863d858ff3826fba42b 3f641920c108920e943eb013ec0baacd
ones       78d6a3d21bffeb77433de862bf8ee38f  2 2 2 2 2 2         2 2 2 2                       -64 -64 -64 -64                 ef092819e6d75d47e38cb1730d4a46a9 dedc479f1de3557f1b01214304800add
least      c4c1cb7e6a967801e037eac012fd7012  0 -6 -6 -7 -2 6     -20864 -20486 20858 -31943    -484116 -389951 16006 11493     79b607d8f72227f948eff7caf3d39ae5 898a71bd2df0f32f76d82e40ae317d10
most       eacf314500ce0e6468c06600adefee82  0 -6 -6 -7 -2 6     16640 7018 -24038 -16263      -77999 281176 203022 -342711    28b3c9769df9eeb88683b158d14947dd 6c19cb98b89f948a2a09b7dc9a62e0b3
leastM     6d6f6767087de2d2fe3e866cea610cc5  0 -6 -6 -7 -2 6     -20864 -20486 20858 -31943    505329 321798 -388645 371231    79b607d8f72227f948eff7caf3d39ae5 bfa55cfa41af821841d3d488830b530c
unit       4594f569fbf0e948ee986d39ff234fb2  0 0 0 0 0 0         0 0 0 0                       0 0 0 0                         e9f0079972d0374b5f9b6e3bed63aac2 97160070bc0529112bb0fbb4c71b2d46
reduced    b5c9770b62e04372e81795b1ebe2ac93  -2 -1 -3 3 3 -5     158 -97 -211 -29              -14194 -19129 -30558 -27107     7c2ef3ac5a0f91df258acad894ecb07c d7dcdc6242f36b50ead10ab87d825f62
ones       every w_p = 491040, so f = 15:  g = 0 and y = 0 everywhere (a step 2 that saturates gives g = -1, y = 32)
```

For SteerC, t is 256 k draws below(q) of H_glaze/test-t on the ASCII byte "1", with t0 by Power2Round. H_glaze/test-x(the format as one byte) gives mu (64 bytes) and then each cell as u64 mod 2^bits. Places are numbered 256 row + coefficient. The last column holds the verdicts of trials 0 to 15 of Rate, trial r in bit r (the reference prints it with the argument 16). Row C is a name for tests only: 65, bits 10, T' 8, dev 115000 24000 50000.

```text
row file     b e    score   U_0 [0..2]                  digest of U_0                     near                           choice ctilde (16 bytes)                 trials
12  stream   2 208  196660  -1062971 -1170822 3213971   4e0e50a39d8c47b3de6ad78c921a0f06  1489 797 722 1065 812 934      16  68006434f49195bc928ca4e8ae2b93f5  0000
12  most     4 269  192552  -938037 379456 -61580       6105df80dfd919bf967153c15b3c6e92  518 703 732 1479 149 374       48  c2d66128cfd4981d5cec2c3ea68292e0  0000
12  least    3 273  193115  431480 -3592966 207432      ff64bc09760a383c84dd3251b6a1dab7  618 1386 161 557 346 1455      30  5553710a64ecd77b03cc9a7a440de282  0000
12  unit     0 77   190725  0 0 0                       2aafcc059358148c34b721575621e57a  1485 786 1029 571 1283 518     6   742b44a355d3f10185601971014faf3d  0040
12  reduced  4 220  162069  -18601 -39652 -49257        e6f07b6400f97ae9738eff10734a2113  714 587 691 1047 703 1157      32  384571f311722e8372d4aa9cb392f31a  ffff
26  stream   4 34   190154  2451431 -2459324 -1187188   d8030762729e0966fbbbecb1eb72a270  2018 1253 1472 71 1003 1050    41  3f3fbddb5143d93ca5fac6cb85b2e1df  0000
26  most     7 369  185320  -508847 1959102 523741      da4e525343b04e803fa714156ca757ee  793 1763 47 985 516 1147       60  c2fef40a37427cf3e17f82b62278762a  0000
26  least    7 358  177133  44011 -49411 -3311456       5d405d52a638150cade3f35498030d8d  1312 1751 464 642 1145 290     29  cbee173cfa4be12f3f3fd6222f961b7a  0000
26  unit     2 510  187592  0 0 0                       2ca1fe27ee18bb9d4df2f306cffadc04  407 961 547 1595 557 35        63  fa012994f9f0d6d63f07fcea418855ed  0ec8
26  reduced  0 30   159984  -12604 23182 -67903         855b4fe30dba268316c1a5cec65e4380  810 845 342 1315 1877 1967     26  6ec76067d88f37f14aff2ec6be68a901  ffff
C   stream   1 498  121858  1778961 1600584 -4055565    b10b546b9bc3795078e53fd588010c97  916 939 316 1492 350 944       17  9e08e15279b3ec3fc792c03a2bcf568f  0000
C   most     6 265  125897  -490436 379079 2917811      4c9d365086d64b62993aaa00bbb311d7  695 5 193 238 134 627          9   8d02750324f70f3b31378316d7d1a8f3  0000
C   least    2 51   123689  194405 311814 -120424       4650170dd29741cef3355cddf72c3320  657 1424 82 430 925 755        42  14c089cdf1226309ac71df986e0a03a4  0000
C   unit     1 473  127162  0 0 0                       0f5d1b8ae15608877f32a352551526c6  1509 1335 1262 601 1374 1214   57  d71ce4ee582cc3e56cc80588fd7efd4d  4080
C   reduced  5 230  101565  -24076 7785 21322           6d32be6c483447816240c38666669273  607 347 1219 548 814 1061      17  6fa561efe3e3c5b704cba204430c3167  ffff
12  reduced    the same x, with mu = 322642 in 64 bytes:  void

picks inside Rate on the file reduced                        b e    choice ctilde (16 bytes)
row 12, trial 3        the first admissible challenge        3 96   3   1be40e2731f6ac6527b6bb1f6311be25
row 12, trial 15       the same                              4 490  8   9821866d83b294009c64c181f71319c8
row 12, trial 629      the form of c1                        2 46   51  b4846ae3050f72ecba53a38ae7082022
row 12, trial 2157     a tie among places                    0 425  36  b524825ff6fcb834cfc31e920b4f9b8d
row 24, trial 2779     a tie among offsets                   4 489  23  3e964c8818ae08e8f1c1da671ec45bbe
row 26, trial 2373     Decompose in the top half-interval    5 252  5   fe19abacd5f292be6478cd1b0c00d018
```

No vector reaches a tie between the scores of two challenges. The next block covers section 3 and the names. Glaze's crate gives these lines too, but for the controls, the bytes of lists and sets, kappa on the line that fails (K3) and the task names, which [the engine's test](../code/glaze/engine/tests/refusals.rs) gives. [A second program in C](../code/glaze/core/reference/key_check.c), written from section 3 and sections G2 to G5, gives all 11 lines of KeyCheck and both controls, and each of 14 faults planted in it fails one line or more. The first draw of n_0 reads its 64 strings in turn from the stream, 680 bytes each on 65 and 952 on 87. A rest for KeyCheck takes each coefficient as below(2a + 1) - a from H_glaze/test-rest(the format as one byte), with the two values of a on the two parts. On 87, coefficient i of each polynomial of the second part is then set to 0 if i mod 3 = 2. The rest *tie* is the third one with 1, 3 and 1,500 taken off coefficients 37, 205 and 234 of polynomials 0, 1 and 6. There the real kappa_5 lies within $`2 \cdot 10^{-13}`$ of 21.5: [two programs in double precision](../code/calc/variants/glaze_centred_check_errors.py) give 21 and 22, and KeyCheck gives 22. The rest *spike* is 100 (1 + X) on polynomial 0 and zero elsewhere, and meets the cut and the floor. The last two failures are on the spread, and the first of them would pass (K3). The digests cover the 128 values of target and the 256 of kappa.

```text
n_0 on H_glaze/test-n0()   var0                  polynomial 0 [0..2]     l, first draw       l, Sample1          digest of n_0
row 12                     (42915344112, 204)    -49413 -23307 -36451    10485 4727 15942    -16166 5166 17841   064eb1335a4037227d0e86ccc34f0fa3
row 26                     (24015344112, 204)    -28185 35451 21130      2150 3948 -3800     15987 18282 22243   e83e4977d39a2da717d82c3cf441dd75

KeyCheck
row  D     a             verdict  G_0               room                isqrt of step 2   digest of target                  kappa [0..3]      digest of kappa
20   1     12, 2         pass     2534027050301349  67571601893667320   814253180115878   542c1a1f3a719b6cd3c384102cd964f0  6835 28 -16 24    2bd16c598e0cb04e890b77b2a511d245
28   1     1, 1          pass     567889832748036   17005023569951569   200694199641157   61c200f18961f832e08e200fee39f7c3  6459 52 79 -76    9d66a6ca20cdd605c212d6740c74c508
12   2520  47000, 9500   pass     5075005462901205  180108207984982390  1557709408305110  838e955fa418f3a587214c2dd6f50156  7017 73 -55 64    e789d7187a3612938510f9452f7d81db
12   2520  tie           pass     5076099729950114  180054588899585849  1557314903018244  0d5be3049042ced3ea84c0490252fba5  7016 72 -55 64    6829ae48c7ac40a13e4343f722d603dd
20   1     spike         pass     401401262845410   172070265479008331  283833554934833   e7eb3804f3e834d6f8261d8e79b371fb  3377 364 -140 46  d1430a965f98333dc3195e05d25e96e8
112  1     12, 2         pass     1949830623542659  45848527409924502   646175578342914   bee6c4efffb3046618ec142ba1c188ae  6789 14 -10 -1    9f616721f4be1dfc41786f2548398221
101  6     85, 15        pass     1397445428271457  79559431700527604   451628061722547   e7f4889430f2da496f7a162fa3922320  5713 -74 -28 -114 7fc457dafd003462dfebb8ede436c85a
120  2520  6000, 4500    pass     994035310057691   87718540063477201   296350871774522   befb700e7cfb8769d74df7860dc9696d  4907 4 -5 29      f544e24e33604271d069284d879cb2f5
12   2520  47000, 12500  K3       6882539096367156  91539059945150791   2000479844155814  515970b4574107d5063ed38cfd5f5d25  8171 88 -27 58    bfe92894a496fa85b63ee353d5a2ab12
28   100   100, 150      K4       624141782384286   13629906591776569   268789716634584
20   1     12, 3         K4       3717722989564645  9570500869765816    1212952558587055
control, var2 on polynomial l, on the first three rests:  kappa begins 7110 21 -12 -4, 6740 58 80 -108 and 7265 78 -58 70
control, the cell of 11 bits on row 112:  kappa begins 6602 15 -10 -2

seed of the deal from 32 bytes 07, first 32 bytes
list 050c0d106e6f   sets 00000000                   0aa2b74ae75a062cacb423f28d35eb5bb36358b2947fd88f3d5c348275112738
list 041a1b7879     sets 02000000ffff0100ffffff01   f279f5fe246f836357f0ae2ba08b4f3fd39f9a10962b6efc88fcdd1cf1d49f07
the deal at 8 of 8 from this seed, at 192 bits, with no sets (16 bytes of each digest)
list 021170   g 22b513ad061c053958d2d09a82c5c5c6   entry of party 1 on row 17 a1302418eb6d273d830074d2ec15de6e
an entry with g = 64 bytes 06, version 1, party 2, row 101, S = parties 0 to 4, D = 6, the rest (85, 15) above with its kappa,
the share one more in each value, and 32 bytes 40 + j (hex) as the key at the place of party j, the own key among them
entry 8058f740e79ab5526bd82eef4c0d148ae59c764ff907825af8f46190897c800f112c595e254c370226945b703fca41ccccb24eac980c23a1eed3cf415d6cddf8

file reduced; 40 blocks; tr = 64 bytes 02, pool id = 32 bytes 03; members i = 0, 1 (2 bytes),
each with a root of 64 bytes 10 + i, a commit of 64 bytes 20 + i and a secret of 32 bytes 30 + i (hex)
row  sn (17 bytes)                       task name (16 bytes)              toss seed (16 bytes)
12   0c22b2b516dc200ac7e65b2fcb2df35ce8  f39ce829f9868b97dbe2a2367cb4c09c  78d7550492bb61d85a61162360496a13
26   1a8d7c1e86dbc180d1850d7fa3aaf68deb  081b5f94d5ba23767179b01637c32fc9  6297d470084ecd7635d0ab2d15e09fd4
control, the row name in place of the record:  sn = 0cee367d909d270ef9a6c3f0962e16865a on row 12
pick-view of 64 bytes 04 and 48 or 64 bytes 05 (16 bytes):  6555cb3fb2ee789a4b1226c2a95944d4  2514ffcbfa49ef8267c140ffb491244e
```

The next block pins the tables, and Steer on two plain rows of 11 bits. The crate's tests give it and the names above: `records_lists_and_names` in [printed.rs](../code/glaze/core/tests/lines/printed.rs) gives the records, the seeds of the deal, pick-view and Steer, [centred.rs](../code/glaze/core/tests/centred.rs) gives sn and the toss seed, and [the engine's test](../code/glaze/engine/tests/refusals.rs) gives the task names. The digest of all records is the first 16 bytes of H_glaze/test-rows on 50 parts, by rising number, and that of one record is the first 4 bytes on one part. Steer reads t0, mu and the cells as SteerC does above. Its column on the next 16 picks is the first 16 bytes of H_glaze/rate-picks over the next 16 attempts of the same stream (the reference prints it with the argument 16).

```text
row  m0  b      half_b2     level          far
12   11  64110  6989576615  3527445614497  12806713849322
26   6   61796  1932133700  1888640780106  11167909014931

all records      e03d94c2cc85d3f12819025aed5217fe        control, B of row 12 one more:  a052aab2aefbde165871a0b52338bb99
rows 1 to 10     0e181919 e34227c7 82b860a9 413a5b7a b1eac8b3 7448d3f4 8bb970a4 ad65ad40 8f1660f7 e50b6ecb
rows 11 to 20    83d4d857 fdfd7d66 17c3848e 09c3b1b9 33f0fccd 9e856e55 24eac7ed 485b61f8 2764a431 988b1fb2
rows 21 to 28    b89d4796 edd65be0 8033fbf9 7bc66b09 d8825474 16b8b4f4 67406a89 f81cc801
rows 101 to 111  3d8e67bb e3d67489 77a39c8b d592d972 d0bdb441 b2162832 12d44bb6 48cf4425 d2f8e3b5 d9bf49e8 f90ed054
rows 112 to 122  6b7a22af 57eca207 275c2baa b56977c4 808b85a9 0dc12956 32be1b98 ad69dedd 899c1c7e 662540bd 8fb1b38a

Steer    b e    choice ctilde (16 bytes)                 the next 16 picks                 control, half a cell of 10 bits in W
row 110  0 77   52  6b492ca9d0f4e78d1801fc4bc6a6f418  aa65d40f4259fc7d91bbf1ff17dcae98  3 424
row 120  2 510  63  fa012994f9f0d6d63f07fcea418855ed  4f3bb7f27a34886293055e2f75e7498c  0 46
```

The next block pins steps 4 and 5 of the nonce and the score. It takes the first three rests of KeyCheck above, with their $`\kappa`$ (on row 12 the rest at $`D = 2{,}520`$), and n_0 from H_glaze/test-n0() at the row's variances. The latent g is the first 257 values of pair on H_glaze/test-g(), each over $`2^{48}`$. The challenge c is SampleInBall of the first admissible ctilde among those read in turn from H_glaze/test-c(the format as one byte), which is the 12th on 65 and the 8th on 87. Values are rounded to the nearest unit: w and the score $`\hat\theta`$ (in nats, with no dither) to $`2^{-40}`$ and $`2^{-48}`$, the centres and the constant coefficient of $`\varphi`$ (without the factor $`1/D`$) to $`2^{-24}`$. Digests read them mod $`2^{32}`$. No centre lies within $`2^{-39}`$ of a tie and no other value within $`2^{-52}`$, so a build that meets section G2 prints these centres and scores, and w and $`\varphi`$ help to find a fault. The reference forms them at 70 digits from the values at the roots, and Glaze's crate gives the draws, w, $`\varphi`$, the centres and the scores too.

```text
g [0], [1], [256] times 2^48:  20985635954352 72940887532190 -28190484488831
row  digest of n_0                     w [0..1]                 digest of w                       phi [0]       score
20   03675fdfbe6b5d8a19b441570dd14ab2  1512197191 17259882233   4d79f91c7d403e4a17401973bfba143f  104203113772  -25458273838224
28   35b8472039303ec1f58dbb14e2352716  -8115078108 -2300968079  75e0c005f93ea5c0710887798eed3fec  475874390681  807779888172
12   064eb1335a4037227d0e86ccc34f0fa3  26324514436 7782573745   957ee0c9107e839ca71222f2709daaec  53001736825   -47075306668640

row  centre [0] of polynomials 0, l and l + 1          digest of all centres
20   -1037837907320 -248752051476 -124922292010        5dad73bee21be7ba81f33cb33a3c6dfa
28   -354873243883 268889365533 33055272358            9d513da9845362b6acdba296e4ff8d65
12   -441438227292 -264470834266 -83479494888          fb30f4c86ef77a8386594f7cebcf552d

controls on row 12, centre [0] of polynomial l:   var2 on polynomial l in w  -238422270743;   w from the first draw  -274232565387
    var2 in the Gamma behind phi  -270073312681;   no 16^2 taken off in w  -264470707864, in that Gamma  -264470681918
```

Each control changes the digest of the centres on all three rows. The code of Commit must also pass one test as a whole: the nonce that steps 4 to 6 build on this stream, rest and latent lies within 225 of these centres in each coefficient. A few hundred draws do not show a table that keeps the $`16^2`$, so a build also compares the tables that its samplers hold (256 thresholds, then 256 aliases, for the first part, polynomial $`\ell`$ and the others). These digests read the low 32 of the 96 bits of a threshold. The crate's test digests tables that it makes anew from the three variances, and [another test](../code/glaze/core/tests/ties.rs) holds a row's samplers to their variances within 12%, on stand-in values of 257 and 600.

```text
tables, row 12   3f06d973167297b4306c4468468e1301 daeddba022fee7c67f74acb6acfe7d76 ad18e538f34bd1a04258cdf742ac8edb
tables, row 26   06960307bfb3895350dfab490d00bf29 445b88bac27a9ca9837561c2ec5bde28 8eb073e04a1ed8e9bcb9374acb01cbcb
```

The last block is over all 4,096 trials on the file reduced. [Glaze's crate](../code/glaze/core/tests/centred.rs) gives all 28 counts and both digests in the test `the_counts_of_all_rows_on_the_reduced_file`, which is ignored by default, and [the program in C](../code/glaze/core/reference/centred.c) gives them too.

```text
counts, rows 1 to 14    4061 4017 4018 3974 3941 3825 3644 3854 3984 4003 3619 3338 3621 3738
counts, rows 15 to 28   3893 3952 4055 3975 3914 3865 3745 3843 3466 3975 4039 3917 4080 4056
pd, row 12   b2339da27fe8006071f23fc4c4917212375dd7063e781b7e7b27a28ec3d87eeb3ac8cb55caf769a74b6a50ba8718182385876b13cf2e97dcfe36b949d61b49ea
pd, row 26   dbc11fe7c7045220988cf947c59592691e92b1197c3db96930a40dd3e3bd40529a73427508af6319dd42e90c1b80c231d4fc627e5416cb57384533c8a45584f1
```
