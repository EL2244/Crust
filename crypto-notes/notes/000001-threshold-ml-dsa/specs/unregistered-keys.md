# Moraine for unregistered keys: specification

This file specifies the form of two-layer Moraine that aggregates ML-DSA-65 signatures under unregistered keys. The keys and the messages are inputs to the verifier, as they are to AggregateVerify for BLS. The form underlies [the proof of the aggregate](../proofs/aggregate.md), [the bound with precomputation](../proofs/aggregate-precomputation.md) and [the proof for simplex lists](../proofs/simplex-lists.md). Those proofs call on the aggregate and its verification `VerifyAny` (section 7), the built form on the ring digest with lists of up to 1,008 records (`nu = 10`), the check with a salt for each list, the identifier and the fold's salt (sections 2 and 6), and the one constant salt of the tree over the pair table (section 2, and item 1 of section 8). The remaining sections define what these rely on.

The form has the same two layers as [two-layer Moraine](moraine-two-layer.md) with [the ring digest](two-layer-variants.md#1-the-ring-digest), and this file states only where the form departs from that design. Three changes lead. The matrices of the digest, in this case pairs of ring elements, are constants assigned to slots. ExpandA is computed inside the circuit. Keys and message hashes enter a proof through one table, which the verifier evaluates.

## 1. Interface and classes

| Call | Input | Output |
|-|-|-|
| `VerifyAny` | entries, aggregate | accept, or a refusal |
| `ProveInner` | the class `nu`, and 1 to `Hmax` entries with signatures | an inner proof |
| `CheckInner` | exactly the proof's entries, in any order, and the proof | accept, or a refusal |
| `Aggregate` | one to four checked inner proofs of one class, and a parameter set | an aggregate |

An *entry* is a key (any 1,952 bytes) with a message $`M'`$ in one of the two forms of [the scheme, section 4](moraine-two-layer.md#4-messages-and-the-verification-predicate). The pure form has any length, and the pre-hashed form keeps its shape: one of three identifiers and a 64-byte digest. There is no header, index, shard, weight or need. Acceptance means that each entry's key signed its message or is corrupt. It shows no count of signers, since entries and keys may repeat.

The version byte is `0x79`. An inner proof has `S = 2^nu` slots, of which 16 are spare.

| `nu` | `Hmax` | system bytes, one proof | four proofs | `CZ`; words of the accumulator |
|-|-|-|-|-|
| 6 | 48 | 109, 111 | none | 20; 176 |
| 8 | 240 | 13, 15 | 29, 31 | 20; 176 |
| 10 | 1,008 | 141, 143 | 169, 171 | 21; 180 |

## 2. The constant set-up

Each call is framed as in [the scheme, section 3](moraine-two-layer.md#3-hash-functions), with no key. `cleared(x)` clears the low five bits of word 5 of a salt `x` of seven words.

| Value | Label | Head | Body | Output read |
|-|-|-|-|-|
| `salt0`, a constant | `aggregate/any-salt` | u64 0 | empty | 7 words |
| the stream of slot `x`, block `j` | `aggregate/any-pair` | u32 `j`, u32 8 | `salt0`, then `x` as one word | 51,600 bytes in all |
| `salt_c` of list `c` | `aggregate/salt` | u32 count of words, u16 0, u8 `0x79`, u8 0 | $`tr`$ of each record of the list, in order | 7 words |
| $`\mathsf{id}`$ | `aggregate/any-id` | u64 `7 k` | `salt_0`, ..., `salt_(k-1)` | 8 words |

- *Salts of* $`H_{\mathrm{in}}`$. The pair table's tree and `top` are hashed under `cleared(salt0)`. An inner proof on list `c` runs its transcript and its other trees under `cleared(salt_c)`, and so do its `kd` and `md`. The fold runs under `cleared` of the first seven words of $`\mathsf{id}`$.
- *The pair of slot* `x`, for `16 <= x < S`, is read from its stream as the ring digest reads a pair. Slots below 16 have `a = b = 0`. No pair is short.
- *The pair table* is the ring digest's key table with no key rows. A half lists the 128 columns `(c, h)` of rows 37 to 68, then the `np` power columns, and half 0 ends in four zero values. So a position's row has `130 + np` words, of which `66 + np/2` are half 0's. The domains are `0x9800a + 2^8 nu` for rows and `0x9800b + 2^8 nu` for nodes, and the first word of `com` is `S`.
- `top = Hash((nu, 3, par) || com, 0x1d, 0)`, one for each class.

A verifier holds the three values of `top` as constants (section 9). These values are trusted: under a false pair table a prover can forge <sup>[sketch](../proofs/aggregate-precomputation.md)</sup> (Proposition 8.3, with [a model of the test on the table](../code/calc/security/recursion-table-row.py)). They involve no secret and anyone can rebuild them from this section. A prover rebuilds them when it starts. The circuits hold `cleared(salt0)` as constants, and `vk` names it.

## 3. Records and lists

- A key's 244 *words*: words 0 to 3 are $`\rho`$, and bit `u` of word `4 + 40 k + 10 y + e` is bit `e` of coefficient `64 y + u` of $`\mathbf{t}_1[k]`$ (`k < 6`, `y < 4`, `e < 10`). `kd = Hash(words, 0x2b, 1)`, under the salt of the list that holds the key.
- An entry's *record* is the key's words and then $`\mu = H(tr \Vert M', 64)`$, with $`tr = H(pk, 64)`$: 252 words.
- *Order.* Records rise by the words of $`\mu`$ and then by the key's words, each from its first word on, as unsigned numbers.
- A *list* is 1 to `Hmax` records in that order. Slot `16 + i` takes record `i`, and `s = 16 +` the list's length. No equation ties `s` to the list, so the party that states `s` sets it from the list. `md = HashCounted(kd_0 || mu_0 || kd_1 || mu_1 || ..., 0x2a, 1)`.
- *The cap.* An entry counts `16 + floor((64 + |M'|) / 136)` blocks. A call refuses entries whose blocks sum past `2^17`, before it hashes a message.

$`\mathsf{Vf}^-(pk, \mu, sig)`$ takes $`\mu`$ as given and cuts SampleInBall at 264 bytes. It also refuses if one of ExpandA's 30 calls of RejNTTPoly rejects more than 24 draws before its 256th kept one. This cut at 280 draws is below the least limit of FIPS 204's Appendix C, 298. An honest key overruns it with chance under $`2^{-127.4}`$ <sup>[computed](../code/calc/aggregate/any-keys-numbers.py)</sup>, and no aggregate then holds its signatures.

*The inner relation.* The statement is `com`, `s`, the list and the 2,928 digest words. Each slot `16 <= j < s` holds a signature that $`\mathsf{Vf}^-`$ accepts on its record, and the digest takes slot `j`'s pair for it.

## 4. Slots

A slot has `2^17` words `z_j`, `j = 4096 lane + 128 b + t`, with 32 lanes, 32 *blocks* `b = k + 8 y` (`k < 8`) and 128 steps. Each block holds five units, at steps `24 i`. Two circuits fill a slot, and neither has a public constant.

*The block circuit* runs in each block `b < 30` and numbers its words `128 lane + t`. It computes $`\hat{\mathbf{A}}[r][c]`$, with `(r, c) = (k, y)` for `k < 6` and `(k - 6 + 2 y, 4)` else. Its inputs are $`\rho`$ at lane 30, steps 120 to 123, and `D` at lane 30, step 124. Bit `u` of its output word at lane 31, step `h + 4 e`, is bit `e` of coefficient `64 h + u` (`h < 4`, `e < 23`). It must mean: at `D = D_b = c + 256 r` a solution exists exactly if the cut holds for that polynomial, and the output is then that of RejNTTPoly. It tests 280 draws against $`q`$, counts rejections in five bit planes, and closes the gaps by five conditional shifts, by 1, 2, 4, 8 and 16 places in this order.

*The signature circuit* runs in blocks 30 and 31, and its word `256 lane + t` is `z_(4096 lane + 3840 + t)`. It is the slot circuit of [the inner proof](aggregate-inner-proof.md#2-slots) with unit `u` at step `128 floor(u/5) + 24 (u mod 5)`. The base circuit's words `(lane, 240 + i)` move out of the units' way: those with `0 < lane < 25`, and the words `(25, i)` for `i < 16` with them, go to `(lane - 1, 120 + i)` if `i < 8` and to `(lane - 1, 240 + i)` if `8 <= i < 16`; and `(0, 240 + i)` to `(25, i)`. It has $`\mu`$ in the place of $`tr`$ in block 63 of the plane block, and zero for the 27 message constants. Unit 2 reads $`\mu`$ there, and unit 0 reaches no accepted value. Words 8 to 15 of block 63, and each other committed word that no unit, no entry of tables 8 and 9, no factor of `omega` and no address of `Pub` or `Dst` names, are free and reach no accepted value.

*Addresses.* `a = t + 128 b + 4096 (lane - 30)` names a word of lane 30 or 31. The set `Pub` has 560 addresses, each with a value `P[a]` from the slot's record. The set `Dst` has 552 copies, each with a source.

| Set | Lane; blocks | `t` | Word |
|-|-|-|-|
| `Pub` | 30; `b < 30` | `120 + i` (`i < 4`); 124; 125 to 127 | word `i` of $`\rho`$; `D_b`; zero |
| `Pub` | 31; `k < 6` | `92 + e` (`e < 4`), `115 + e` (`4 <= e < 10`); 125 to 127 | record word `4 + 40 k + 10 y + e`; zero |
| `Pub` | 31; `b = 31` | `112 + i` (`i < 8`) | word `i` of $`\mu`$ |
| `Dst` | 31; `k < 6` | `96 + e` (`e < 23`) | source: lane 31, block `6 + (k mod 2) + 8 floor(k/2)`, step `y + 4 e` |

Slots with no record have `P = 0`, also at `D_b`. The *record table* of a list is `RT(cs, cw) = sum_j eq(cs, j) sum_(a in Pub) eq(cw, a) P_j[a]`, with words read in $`\mathbb{K}`$.

## 5. The inner verifier

It is the ring digest's, with these parameters and changes. The nonces have 17, 21, 13, 16, 13 and 22 bits, and `KB = 36`.

| | `nu = 6` | 8 | 10 |
|-|-|-|-|
| `t`, `gk`, `cap` | 20, 19, 4 | 25, 19, 4 | 34, 17, 5 |
| `lr = le = lc`; `lv`; `hc` | 13; 15; 11 | 14; 16; 12 | 15; 17; 14 |
| `MULT`; `MC`; first row of `CK` | (4096, 10); (4096, 11); 4612 | (4096, 10); (4096, 11); 4660 | (20480, 10); (20480, 12); 21116 |
| `WE`, `wec` | (6656, 8), 512 | (8192, 10), 2048 | (16384, 12), 8192 |
| `WK`, `wkc` | (3328, 6), 768 | (3328, 8), 3072 | (24576, 10), 12288 |
| `WA`, `wac` | (6144, 9), 0 | (6144, 11), 0 | (8192, 13), 0 |
| `nclear`; coordinates of `zeta` | 6981; 13 | 7813; 13 | 9157; 14 |
| columns of `O2`, `O3` | 7, 60 | 14, 60 | 14, 34 |
| row bits of groups 0, 1 | 16, 12 | 18, 13 | 20, 15 |
| levels (fold, rate, queries) | (4,6,72) (4,8,52) | (5,6,72) (4,8,52) | (5,7,64) (5,10,44) |
| `pow_0, pow_1, pow_2` | 16, 12, 13 | 18, 14, 14 | 23, 17, 17 |
| proof words; bytes <sup>[computed](../code/calc/aggregate/any-keys-numbers.py)</sup> | 81,134; 673,401 | 94,599; 781,121 | 107,296; 883,593 |

`Kw` has 1,395 pairs a half. An inner proof's bytes are the byte `nu`, `com`, the digest words and the proof.

*Start.* `st = (3 + 2^17 + 2^18) || par || com || s || md`, with seven zero words as pad, so the length word is `|st| + 7 + 2,928`. A native verifier requires `16 < s <= S` here. With R7 gone, a circuit holds the `nu + 1` bits of `s` to 0 or 1 and requires `sum_i 2^i s_i` to be the word `s`, for the clear items and again for `sel`. `p1w` has 17 coordinates.

*Oracles.* Column `k < 128` of `O1`, row `i + S jl` (`jl < 1024`), is word `1024 k + jl` of slot `i`. Its 119 columns are 0 to 99, 103, 107 and 111 to 127. With `nc = 2^(hc - nu)`, bit `b` of coordinate `v` of `f[x][l]` is, for `pi = 24 v + b`, bit `x mod 64` of word `((pi mod nc) 64 + l) S/64 + x div 64` of column `pi div nc` of `O2`. Columns `(g, w, h)` of `O3` have `h < 2^(le - hc)`. It sends TAU (`w < 5`), all of KP, CLEAR at `h = 0`, and no column of EH.

*Ring check.* The values after the slot rounds are `A_0..A_10 = Both(11, 11)`, so a half has `9 nu + 292 + t` clear items. `TR`, $`tr`$, the terms in `wr_6` and segment 13 leave. For `j >= 16` the key rows in `g_j` come from the planes of lane 31.
- Row `WA + 8 j + k` holds `ea[8 j + k] = wr_k e[j][0]` for `j >= 16` and `k < 6`, else zero, with the one cell `wac + 8 j + k`. So `WA` joins `WE` and `WK` as a block with cells outside `MC`.
- In half 0, link row `l + 64 (28 + 4 a + h)` is `LA[a][64 h + l] = sum_(j,k) ea[8 j + k]` times coefficient `64 h + l` of $`\hat{\mathbf{A}}_j[k][a]`$, or of $`\mathbf{t}_{1,j}[k]`$ at `a = 5`. In half 1 it is zero.
- Check 1 reads `a_a = sum_u Lg_u LA[a][u]` (`a < 5`) and `a_5 = -2^13 sum_u r^u LA[5][u]`, where `Lg_u = on 256^-1 prod_(i<8) (1 + (r / zt_u)^(2^i))` and `zt_u = 1753^(2 brv8(u) + 1)`. So the inverse transform is an interpolation at `r`.
- Checks 2 to 4 read the 32 pair rows alone and `phi_i` for `i < 11`. Check 3 is `us = sum_(x<s) eq(xk, x) eq(xs, x)`.

*Arithmetic table.* The link block has `2^12` rows, so `eL` runs over `12 <= i < lr`. In R2, `W1 = blk(WE, wec) + blk(WK, wkc) + blk(WA, wac)`. R5 sums over `i = 1 to 6`, with `val_6 = Ua + 1`, `N_6 = (ap, WA)` and `y_6 = 0`. R0 keeps its 14 draws and its tests. R7 does not run, so group 1 has seven claims: the two samples, the link's, R6's two, R4 and R8.

*The link.* A class has seven bits (`m < 64`), and a side has two, `s0` and `s1`. Side 0 is the plane block and side 1 is `O2`. Sides 2 and 3 are lane 31, with plane `pa = pi + 256 (side - 2) = t + 128 y` and, for `Ab[x] = Rt(WA + x)`, `PL[side][l + 64 pi] = prod_(j, k<8) Ab[8 j + k]^(bit l of slot j's word at lane 31, block k + 8 y, step t)`. Rows `m = 28 + 4 a + h` have L factors `(pa, e)`: `(h + 4 e + 128 a, e)` for `a < 4` and `(96 + e + 128 h, e)` for `a = 4`, with `e < 23`; for `a = 5`, `(92 + e + 128 h, e)` for `e < 4` and `(115 + e + 128 h, e)` for `4 <= e < 10`. `omega` has 998 ones.

```text
 2  Dense(5; xi'[0..6], xi'[6..10] || w || xi'_10 || xi'_11 || xi'.h); pr = row || pos[5..13]
 5  d_0..d_28 = 29 Plain; pt[PW_i] = d_i (i < 14), PW = (5, 4, 3, 2, 1, 0, 6, ..., 13); o2 = (d_18, ..., d_14)
    pp[PO_i] = d_(19+i) (i < 10), PO = (3, 2, 1, 0, 4, ..., 9)
 6  Dense(nu + 1; pt[0..6] || pp[0..4], pp[4..10] || pt_13), whose pos is (nib: 4, low: nu - 3, seg: 4, s0, s1, half)
    Bottom(nu + 4), with word coordinates (low, seg, s0, s1, half) at each nu
 7  VL, VK, VA = 3 ReadE; Boundary; require value* = Mix(VL, VK, VA) at the bit claim's point, where
    Mix(x, y, z) = (1 + s1) ((1 + s0) eq(low[nu-4..], 0) x + s0 eq(low[nu-6..], 0) y) + s1 (1 + half) z
 8  as before on nu + 8 coordinates; p = (nib', low', s0', s1', half'); Gv, Kv, Ua = 3 ReadE
    the last test has Mix(Gv, Kv, Ua) at p on its right side
```

On sides 2 and 3, bit `k + 8 (j mod 8)` of word `low = j div 8` has the leaf `Ab[8 j + k]` in half 0. On each side, the words to which `Mix` gives no weight are zero and have the leaf 0. Link 0's slot point is `bit*[2..6] || low*[0..nu-4]`, `gp` ends with `low'[0..nu-4]`, and `ap = (nu_0, nu_1) || nib' || low'`. With `pa* = row*[6..14] || s0*`, the claim `VA` has slot point `bit*[3..6] || low*`, word point `pa*[0..7] || bit*[0..3] || pa*[7..9]` and bit point `row*[0..6]`. The claim on `omega` has row point `o2 || pt[6..13]` and column point `pp`.

*Links on* `O1`. After link 1's `u`, draw `u' = ChalE`, and put `cw'_i = u'^(2^i)` for `i < 13` and `cs'_i = u'^(2^(13+i))` for `i < nu`. Put `Pv = RT(cs', cw')`, `F = pj_8 pj_9 pj_10 pj_11`, `word = prod_(k<6) (1 + ps_k (1 + X^(2^k)))`, and let `om[a]` be `eq(cw', a)` for `a` in `Pub` or `Dst`, plus `eq(cw', d)` for each `d` in `Dst` with source `a`. Link 3 says that `Pub` holds the records and that copies equal their sources. For example, the copy at address `4192` (lane 31, block 0, step 96) has its source at `4864` (block 6, step 0).

| Link | Base; word coordinates | Slot point; value | Weight at `ps` and these coordinates of `pj` |
|-|-|-|-|
| 0 | 114,688; 14 | link 0's; `VL` | `eq` at the bit point, and at (word point[0..8], 1, 1, 1, 1, word point[8..10]) |
| 1 | 114,688; 13 | link 1's | `F` times link 1's weight at `pj[0..8]`, `pj_12` |
| 2 | 126,976; 12 | `VA`'s | `eq` at its bit point and word point |
| 3 | 122,880; 13 | `cs'`; `Pv` | `word sum_a eq(pj[0..13], a) om[a]` |

*The Boolean half.* Each link absorbs its base, its count of word coordinates, its value and its slot point. Five claims are carried (the links, then the sample of `O1`), so `ub` and `mv` have five entries, `lw` has four, and `a_5` weighs `mv_4`. `rt = r0 || 11 ChalE`, there are 12 step rounds, and the linear check has 23 rounds, `(pj: 17, ps: 6)`. In `known`, link `q` takes the factor `eq(pj[len_q..17], base_q >> len_q)`. Put `r_0 = rt` and `r_1 = zt`, and call the part of `RR` or `wrow` with `a_4` *side* 0 and the rest side 1.

```text
for x < 2:  pi_x = prod_(8 <= i < 12) r_x[i];  eh_x = eq(r_x[7..12], pj[7..12]);  bs_x = eh_x + pi_x F eq(r_x[7], pj_7)
RR, Kr: for five units at 24 i, with qx on r_x[0..7], et on pj[0..7], el on pj[12..17]; side x of RR is multiplied by eh_x, and Kr by nothing
require 1 <= s <= S;  e = sel eq(p, 0);  claim += (RR + known) v + e Kr;  zc = 20 Plain
wb_x = side x of wrow for the block circuit (five units, qx on r_x[0..7])
ws_x = side x of wrow for the signature circuit (unit u < 10 at step 128 floor(u/5) + 24 (u mod 5), qx on r_x[0..8])
Tb, Kb, Ts, Ks = 4 ReadE
require claim = sum_x [ wb_x (v bs_x Tb + e (1 + pi_x) Kb) + ws_x pi_x (v F Ts + e Ks) ]
lb = ChalE
```

*Opening.* Group 0 has 7 column bits and the claim `(eq(pj[10..17]), eq(ps), zo || pj[0..10], v)`.

*Claims that leave,* in order:
1. Column part `qs || 0`, `qs = ps || pj[0..8] || pj[12..17]`, value `(1 + lb) Ts + lb eq(qs, 0) Ks`.
2. Column part `qb || 0 || 1`, `qb = ps || pj[0..7] || pj[12..17]`, value `(1 + lb) Tb + lb eq(qb, 0) Kb`. Both take the row part, selector and table coordinates of the two-layer form's first claim. So tables 8 and 9 hold the signature circuit below column `2^19` and the block circuit from there on.
3. `gamma`, `beta`, `alpha`, `omega`.

The value `Pv = RT(cs', cw')` is no claim of the fold. A native verifier computes it. A circuit draws `u'` from the transcript as always, and its rows require this draw and the value that link 3 takes to equal the statement's `u'_c` and `Pv_c`.

## 6. The outer relation and the fold

Words 0 to 31 of the statement are two-layer Moraine's, with the class's `top` and the fold's salt. After the accumulator come 23 words for each `c < k`: `s_c`, `md_c` (7), `cleared(salt_c)` (7), the point `u'_c` (4) and `Pv_c` (4). The circuit states that word 1 is 65535, that `Hash((nu, 3, par) || com_c, 0x1d, 0) = top`, with no path, that the inner verifier accepts on `com_c`, the statement's `s_c` and `md_c` and the digest words, under the statement's `cleared(salt_c)`, that it draws `u'_c` and takes `Pv_c` at link 3, and that the accumulator is the fold of the other claims. So each list is tested at its own point. The fold takes `J = 6 k` claims. It absorbs `J`, the system's key and the claims as in the base form, but no `md`. The verifier requires `Tab(A) = v`. A key's label is `0x79 + 2^8 nu + 2^16 nu + 2^24 + 2^48 (system byte)`.

| Bytes | `MU, MR` | `mu, nb, na, m, sl, cut` | `gm` | Levels, small | fast | Most words after the bitmaps |
|-|-|-|-|-|-|-|
| 109, 111 | 20, 19 | 20, 134, 1, 19, 8, 376832 | 401 | (6,11,411,21) (5,15,86,16) | (6,8,342,30) (5,13,402,19) | 7,538; 8,481 |
| 13, 15 | 20, 19 | 20, 152, 1, 19, 8, 294912 | 401 | as 109 | as 111 | 7,643; 8,631 |
| 141, 143 | 21, 19 | 20, 172, 1, 19, 8, 212992 | 401 | (6,11,214,22) (5,16,86,15) | (6,8,342,30) (5,12,86,20) | 7,801; 8,831 |
| 29, 31 | 22, 21 | 22, 605, 2, 21, 9, 1245184 | 465 | (6,9,218,26) (4,12,86,20) (4,16,150,15) | (6,8,87,30) (4,10,86,24) (4,13,402,19) | 9,482; 10,254 |
| 169, 171 | 22, 21 | 22, 686, 2, 21, 9, 851968 | 465 | (6,9,469,27) (4,12,86,20) (4,16,150,15) | (6,7,471,34) (4,11,85,22) (4,15,150,16) | 9,769; 10,540 |

Each round meets its target, $`2^{-142}`$ or $`2^{-218}`$ <sup>[computed](../proofs/aggregate-rounds.md#12-the-other-forms)</sup>.

## 7. An aggregate and its verification

For `ne` entries put `bw = ceil(ne / 8)`. An aggregate is the system byte, `k` bitmaps of `bw` bytes, the points `u'_0..u'_(k-1)` (four words each), the accumulator's free words and the proof. Bit `i` of a bitmap names record `i` of the sorted entries.

```text
VerifyAny(entries, bytes):
 0  when an entry is made: KeyLength, a key of another length than 1,952; TooLong, a context of more than 255 bytes
    (a message is made from its form, context and body, so it has one of the two forms)
 1  Unsupported: no entry, more than 4,032, or the cap on blocks
 2  Length: no byte, or more than 84,321 + 4 bw.  Proof: the first byte is no system byte. It fixes nu and k.
 3  Length: the rest does not hold k bitmaps and whole words
 4  Bitmap, for any bitmap: a bit from ne on is set, no bit is set, or more than Hmax bits are set
 5  Cover, unless each place below ne is set in some bitmap
 6  Proof: fewer words than the points and the accumulator take
 7  compute and sort the records; list c holds the records that bitmap c sets; compute salt_c, s_c, md_c and Pv_c
 8  compute id; build the statement of section 6
 9  Proof unless OuterVerify(system, id, statement, proof) accepts and Tab(A) = v
```

This `id` takes the place of a list's identifier in the outer proof. No check takes $`\mu`$ or a record from outside. `CheckInner` refuses Unsupported (the cap), Length (no byte), Proof (the first byte is no `nu`), Length, Bitmap (no entry, or more than `Hmax`), then Proof unless `com` hashes to `top`, the verifier accepts and all claims hold. `Aggregate` refuses proofs of two classes, more than one proof at `nu = 6`, and entries past the cap. It repeats the last proof up to `k`. Its list of entries holds each record as often as the inner proof that holds it most often.

## 8. What the caller must know

Items 4 and 6 to 13 of [the scheme's section 11](moraine-two-layer.md#11-what-the-caller-must-ensure) apply here as well, with entries in place of indices, with the keys and digests of this file's section 9 at loading, and with the changes below. Provers choose the class as well as the system byte, so callers whose verdicts must agree make no check until they hold all ten systems. The caller identifies a certificate by the set of its entries, unordered and without repeats, and not by `id`, which depends on how the entries are split into lists and on their order.

1. All lists share one constant salt for the tree of the pair table. The theorem counts precomputation against this salt as the attacker's work, and [the page on unregistered keys](../ideas/aggregate/unregistered-keys.md) says what this leaves open.
2. The caller picks each key and message by its own rule, and only its own call of `VerifyAny` counts, never a verdict taken from the sender. A key that anyone can sign for shows nothing, and the caller refuses a [blank key](definitions.md#blank-keys), which no call tests. Where an aggregate stands for a quorum of one list and a key may serve several lists or thresholds, messages name the list as in the two-layer form, by the 64-byte hash of item 4 there. No trusted identifier ties keys to this hash here, so the caller holds the list with its weights, threshold, group and term (item 13 there) and forms the hash from them. With or without the hash, a quorum counts only keys of the caller's list, each once with its weight (or places, as item 4 below allows). A key on two lines has two weights, so a caller that counts keys refuses a list that repeats one. A repeat then stops the list, so the intake of its keys gives no key a second line. A copy of another's key that is listed first then keeps the owner out, unless intake asks each key to sign as item 3 of the scheme's section 11 says. Without the owner the list has a lower total, and a threshold that follows the total can fall to the weight of corrupt members. An aggregate shows a quorum for one message only if each counted key has an entry on this message ([Table B of the flat forms](../proofs/aggregate-flat-forms.md#5-inputs)) or, where messages name places, if they agree in all else. `VerifyAny` tests none of this.
3. A missing, changed or new entry refuses the whole call.
4. No proof binds the count of repeats. Where two of the `k` lists hold an entry, as when inner proofs overlap or the last one is repeated, anyone can add or drop repeats of it by rewriting the bitmaps: [14 entries become 15 under the same keys](../code/experiments/attacks-moraine/tests/unregistered.rs)<sup>measured</sup>. A caller that counts signers counts distinct keys, since one key may also stand with several messages. It may count places of its own list if it forms one entry for each place that it counts, on the key of this place and a message that names the place, as [the client with keys](proved-lists.md#6-limits) does. A key at several places then counts at each, so bounds count members and not keys, and a member that lists another's key counts as corrupt.
5. Unforgeability needs no proof of possession, and equal messages pass.
6. The cap on blocks holds for each call. An inner proof on very long messages can pass `CheckInner` and still fit with no other in one aggregate ([played with one message of 17.8 MB](../code/experiments/attacks-moraine/tests/unregistered.rs)), so an aggregator bounds the messages that it takes.

## 9. Known answers

- `salt0` has word 0 `61cfff9516c302be`. The values of `top` are these words.

```text
nu =  6: 8cd2b4b232dacc94 ee79ee88330dba8d f4d776ef1ac657d1 b913dae79ee966cf b14b3bd979b69c0e 1467054bd1345289 0825f2b1e14d4ec9
nu =  8: efc47a6f0a0841b9 de67be67f59c9962 e1034933a32b2fb5 825521f107483f88 ec532af5efa418f0 62afb5e96acc875d 1ae5c77b1f6999f2
nu = 10: e420c9fa6bf5a96a 27d6a75b86a2fecf c625f2901aaaedda defd2dbfd7ab02e3 4479e5b3dda6a40c 3fb26fd80189a3ef 42b448efee6780f3
```

- [The pinned values](aggregate-pinned-values.md#4-unregistered-keys) give all keys, `vk` and the digests of `Kw` and `clear_at` in full.
- The key from 32 zero seed bytes has word 4 `0x363af06772565371`. As a list of one record on `M' = 0000`, its `salt_0` begins with the bytes `94aa7550f871a46f`, `kd` `2fd509b7164e904e`, `md` `f81c273cc970abd2` and $`\mathsf{id}`$ (`k = 1`) `07dcd57782f5dc03`. At `nu = 6` and `u'` with limbs 2, 3, 4, 5, `Pv` has limb 0 `0xfe3842ece6c287bc`.
- The cap admits 4,032 messages of 2,247 bytes, and not of 2,248.
