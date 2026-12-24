# The inner proof: specification

An inner proof certifies, for up to $`2^\nu - 64`$ signatures, the inner relation of [the scheme](moraine-two-layer.md#6-the-inner-relation). Its verifier is run natively at the aggregator and again inside the outer circuit. For conventions, fields, the inner hash and code it relies on [the shared tools](aggregate-proof-system.md). Challenges lie in $`\mathbb{E}_4`$. The transcript begins as `Init(1)` under the list's salt.

Each signature sits, bit by bit, in the *slot oracle* `O1` (section 2). Then a ring check over two primes reduces every ring equation to claims on those bits and on the key table (sections 3 to 5). The arithmetic that the verifier does for this check is in turn committed as a table and checked in the exponent (section 6), while a link connects that table to the bits (section 7). The Boolean circuit is handled by a zerocheck (section 8), one opening resolves all claims on oracles (section 9), and six claims on tables exit the proof (section 10). Section 11 bounds the error round by round, and the pinned values are listed in section 12.

The quotient at a random point is handled as in [Policharla et al., 2023](https://eprint.iacr.org/2023/414), and checks in the exponent use the approach of [Irreducible, 2024](https://www.irreducible.com/posts/integer-multiplication-in-binius), [BitZ](https://eprint.iacr.org/2026/2141) and [edaBitE](https://eprint.iacr.org/2026/2473). The Boolean half is structured like [Flock](https://eprint.iacr.org/2026/1329). It adds the univariate skip of [Gruen, 2024](https://eprint.iacr.org/2024/108) and the fixed challenges of [Dao and Thaler, 2024](https://eprint.iacr.org/2024/1038), and, as in [Binius64](https://www.binius.xyz/blueprint/backend/ands), it is joined over the byte field of AES. [Ligerito](https://eprint.iacr.org/2025/1187) provides the opening, and its analysis is done at the Johnson radius, as in [WHIR](https://eprint.iacr.org/2024/1586).

## 1. Parameters and round forms

A *half* `hf` is 0 or 1. The primes are `q_0 = q` and `q_1 = q' = 8,257,537`, the generators are `gen = 10, 5`, and `on = 1 - hf`. `F_hf` is the field of polynomials over the integers modulo `q_hf`, reduced by $`X^9 - 2`$. Put `S = 2^nu` and `RX = 67,083,712`.

| | $`\nu = 8`$ | 10 | 12 |
|-|-|-|-|
| `par` = (nu, 512, `t`, `gk`, `cap`, 2, 1) | 25, 19, 4 | 34, 17, 5 | 50, 19, 5 |
| `lr, le, lc` | 12, 12, 13 | 13, 13, 14 | 15, 15, 15 |
| `MULT = (mult, lm)`; `ONE = mult` | 3072, 9 | 3072, 9 | 2048, 10 |
| `WE`, `wec` | (2048, 10), 0 | (4096, 12), 0 | (16384, 14), 0 |
| `WK`, `wkc` | (1792, 8), 1024 | (2048, 10), in `MC` | (4096, 12), in `MC` |
| `CK`; `MC` | (3416, 2); (3072, 10) | (1792, 2); (0, 12) | (1792, 2); (0, 13) |
| `nclear`, `lv` | 9077, 14 | 11445, 15 | 15861, 17 |
| `hc`; `KB`; `g0` | 11; 36; 22 | 12; 36; 22 | 14; 37; 23 |
| group 0: row bits; group 1: row bits, columns of `O2` | 15; 12, 28 | 17; 13, 56 | 19; 15, 56 |
| levels (fold, rate, queries) | (3,6,72) (4,8,52) | (4,6,72) (4,8,52) | (4,7,64) (5,9,48) |
| `pow_0, pow_1, pow_2` | 16, 12, 13 | 16, 12, 14 | 20, 16, 16 |
| proof words <sup>[computed](../code/calc/aggregate/spec-numbers.py)</sup> | 76,670 | 91,975 | 114,597 |

A block `(first, len)` is the `2^len` rows starting at `first`. Each class also fixes data that the circuit crate generates: a 7-word key `vk`, a hash under `dom` `0x2d` of the version byte, `par`, the slot circuit, the parameters of the opening, the shapes above (except `KB`, `g0` and the counts 18, 21, 13 and 16 that `Grind` takes in section 5, which an outer system's key pins through its matrices) and all data below, so that the transcript names them before its first challenge (section 12); one offset `clear_at` for each clear item (a file of one word per item); 105 pairs (offset, word) `Kw` for each half (a file of two words per pair); and six tables, which are tables 8 to 13 of the class's term lists (section 10).

Each round form updates `claim` and returns its challenge.

```text
Plain:      c0, c2 = 2 ReadE; y = ChalE; claim = c0 + y (claim + c2 + y c2)
Poly_d:     c0, c2, ..., cd = d ReadE; y = ChalE; c1 = claim + c2 + ... + cd; claim = sum_i c_i y^i
EqR_d(p):   c1..cd = d ReadE; y = ChalE; claim += p (c1 + ... + cd) + sum_i c_i y^i
            "EqR_d over p": p_i = EqR_d(p_i) for i = |p| - 1 down to 0
EqDiff(p):  d0, d1 = 2 ReadE; y = ChalE; claim += p d0 + y (d0 + d1 + y d1)
End2:       a, b = 2 ReadE; y = ChalE; require a b = claim; claim = a + y (a + b); return y
End4:       v_0..v_3 = 4 ReadE; y0, y1 = 2 ChalE; require v_0 v_1 v_2 v_3 = claim; claim = sum_j eq((y0, y1), j) v_j

Dense(h; row, pos):     # product trees of height h, one for each row index; takes a claim on the roots to the leaves
    h mod 2 layers of arity A = 2, then floor(h / 2) of arity A = 4. Each: c = EqR_A(c) over the coordinates
    row |row|-1 down to 3, pos 0 up, row 2, 1, 0; then End_A; pos = (y) || pos or (y0, y1) || pos

Bottom(w; row, pos):    # leaves are bits of words data[j][i], j < 2^w, i < 2^nr: a set bit l of word j gives lf(64 j + l), else 1
                        # pos has 4 nibble coordinates, then w word coordinates; nr = |row|
 1  claim += 1; r_0..r_(w+7) = w + 8 Plain; rb = r[0..4]; rv = r[4..w+5]
    nib = (r_(w+5), r_(w+6), r_(w+7), rv_0); word = rv[1..]
 2  dv, mv = 2 ReadE; require mv dv = claim
 3  p = row[3..] || word[2..] || nib || word[0..2] || row[0..3]; g = nr - 3; e = nr + w - 5; claim = mv + prod_(b<4) (1 + rb_b)
 4  p_i = EqDiff(p_i) for i rising; y = End2; p_i = EqDiff(p_i) for i rising again
 5  x_0..x_3 = 4 ReadE; f_b = 1 + rb_b + rb_b x_b; require y (f_0 f_1 + f_2 f_3) = claim + f_0 f_1
 6  nu_0, nu_1 = 2 ChalE; value' = sum_b eq((nu_0, nu_1), b) x_b
    bit claim:   sum eq(row', i) eq(word', j) eq(bit', l) bit_l(data[j][i]) = value', with
                 row' = p[e+6..] || p[0..g], word' = p[e+4..e+6] || p[g..e], bit' = (nu_0, nu_1) || p[e..e+4]
    table claim: sum_(x < 2^(w+4)) eq(tp, x) eq(rt, x) prod_(b<4) (1 + rb_b lf(4 x + b)) = dv, tp = the input pos, rt = nib || word
```

*Values in `F_hf`.* An element takes five words: coordinate `i` is the *limb* (the low 23 bits) of the 32-bit half-word `i mod 2` of word `i div 2`, taken modulo `q_hf`. No other bit has weight. `ReadF` is five `ReadK`. `Both(a, b)` reads `a` values for half 0, runs `Boundary`, and then reads `b` values for half 1, whose other `a - b` values are zero. `ChalF` is `Squeeze(7)` then `Squeeze(2)`: coordinate `i` is `(lo + 2^23 hi) mod q_hf`, where `lo` and `hi` are the limbs of the two half-words of word `i`.

## 2. Slots

A slot is `2^13` words `z_j`, indexed by `j = 256 lane + step`. Put `s = 64 +` the bitmap's weight. Slots below 64 are spare and have zero key rows. Slot `j` with `64 <= j < s` holds the set offset of rank `j - 64`. Later slots also have zero key rows, and are zero if the prover is honest.

*The plane block* is words 7,168 to 8,191: 64 blocks of 16 words. Bit `4 i + d` of word `16 b + y` is plane `4 b + d` of coefficient `16 y + i`. For polynomial `k < 6` of $`\mathbf{w} = \mathbf{A}\mathbf{z} - c\mathbf{t}_1 2^{13}`$, write `32 w - 1 mod q = k' + 32 (v' + x)`, with `k' < 32`, a bit `x`, and `v' = sum_(e<17) 2^e v'_e + 130,816 v'_17`.

| Block | Planes |
|-|-|
| `5 a + d` (`a, d < 5`) | bits `4 d..4 d + 4` of `Z(a) = z_a + 524,091 = sum_(e<19) 2^e Z_e + 523,895 Z_19` |
| `25 + 6 k + d` (`d < 4`) | bits `4 d..4 d + 4` of `v'` |
| `25 + 6 k + 4` | bits 1 to 4 of `k'` |
| `25 + 6 k + 5` | bit 0 of `k'`, `x`, `h_k`, bit 16 of `v'` |
| 61; 62 | `v'_17` of polynomials 0 to 3; of 4 and 5, then `pos`, `neg` (coefficients of $`c`$ equal to 1, to $`-1`$) |
| 63 | words 0 to 7: $`tr`$, as 128 four-bit coefficients; words 8 to 15: zero |

The weights give the ranges: `Z <= 1,048,182` is the standard's bound on $`\mathbf{z}`$, and `k' + 32 (v' + x) < q` once `x = 1` forces `k' = 0`.

*Digits.* The digits are `dg_a = lo_a = sum_(e<10) 2^e Z_e + 631 Z_19` and `dg_(5+a) = hi_a = sum_(e<9) 2^e Z_(10+e) + 511 Z_19` for `a < 5`, so that `Z(a) = lo_a + 1,024 hi_a`, and `dg_10 = sum_k 2^k h_k + 64 pos + 128 neg`. Digit `i` lies in group `i mod 6`, at column `i div 6` of the key's matrix `G`, which has 18 rows.

*The digest.* Row `a < 16` of group `gp` names entry `16 gp + a`. Row `a >= 16` names entry `96 + gp + 6 (a - 16)`, if that is at most 106. Spare slot `x` holds `el_(2x) = lo_0 + 64 Z(1) + RX Z(2)` and `el_(2x+1) = hi_0 + 64 Z(3) + RX Z(4)`. For each of the 107 entries, `el` equals, modulo $`P`$ and $`X^{256}+1`$, the sum over slots `64 <= j < s` and digits `i = gp + 6 cl <= 10` (`cl < 2`) of `G_j[row][cl] dg_(j,i)`. For entries 0 to 106 in order, the digest words are words `144..240` (even entry) or `304..400` (odd entry) of the spare slot's plane block, that is, blocks `CB = 9 to 14` and `19 to 24`. These blocks are zero for entries 107 to 127.

*The slot circuit.* A term is `rotl(z_j AND mask, r)`, or `mask` if a given bit of `z_j` is set. An expression is a constant XOR terms.
- Unit `u < 10` has 25 input expressions and requires `z_(256 l + 24 u + i)` to equal lane `l` after round `i` of Keccak-<i>f</i>.
- Generic row `g < 519` has expressions `(a1, b1, c1, a2, b2, c2)` and requires `a1 AND b1 = c1` and `a2 AND b2 = c2`.
- Row `j` of the message table gives the constants of inputs 8 to 16 of unit 0 (`W_0..W_8`), inputs 0 to 16 of unit 1 (`W_9..W_25`) and `c1` of generic row 0 (`W_26`). All other constants of slot `j`, Keccak's round constants among them, are multiplied by `[j < s]`.
- The committed words are `0..249`, `256..6989` and `7168..8192`.

On each slot below `s` the circuit must mean the following. The message, $`tr`$ and the bits `k'`, `x`, `h` fix every other bit that an equation weighs, except 32 bits of word 6,551 (mask `0x3333...33`); these stand only beside a factor zero and change no accepted value. The planes of `Z` and `v'`, which the ring check reads, words 8 to 15 of block 63 and some unread bits of other words stand in no equation. A solution exists exactly when `x = 1` occurs only where `k' = 0`, $`\mathbf{h}`$ has at most 55 ones, and SampleInBall ends within its cut on $`\tilde{c} = H(\mu \Vert \mathsf{w1Encode}(\mathsf{UseHint}(\mathbf{h}, \mathbf{w})), 48)`$ with $`\mu = H(tr \Vert M', 64)`$. Then `pos` and `neg` are the masks of $`c`$. One of the three tests that are run on the term lists ([the shared tools, section 5](aggregate-proof-system.md#5-the-constraint-system)) compares tables 8 and 9 with Lean's copy of the circuit. `Aggregate.Circuit.slot` <sup>[Lean](../lean/Aggregate/Circuit/Main.lean)</sup> states that words which meet this copy hold these hashes, hints and masks. Units 0 and 1 compute $`\mu`$, units 2 to 8 compute $`\tilde{c}`$, and unit 9 (with unit 1 for short messages) gives SampleInBall's stream.

## 3. The key table

A key has 73 rows of 256 coefficients in each half. In half 0, `R[5 k + a]` is $`\mathsf{NTT}^{-1}(\hat{\mathbf{A}}[k][a])`$, `R[30 + k]` is $`-2^{13}\mathbf{t}_1[k] \bmod q`$, and `R[36][u]` is nibble `u` of $`tr`$ (low nibble first) for `u < 128`, else 0. In half 1 these 37 rows are zero. `R[37 + 2 a + cl] = G[a][cl] mod q_hf`. Offsets from `n_sh` on hold the *absent key*: rows 0 to 35 of the key whose bytes are the first 1,952 bytes of SHAKE256 of the ASCII string `aggregate/absent-key`, `R[36][u] = 16` for `u < 128` (a value that no nibble takes) and 0 above, and `G = 0`.

Column `(c, h)`, `h < 4`, is the polynomial `sum_(i < S, l < 64) R_i[c][64 h + l] x^(64 i + l)`, where `R_i` are the rows of the key at offset `i`. The `np = 14 + 2 (2^(nu/2) - 1)` *power columns* are `x^(j 2^o)`, `j = 1 to count`, for `(o, count) = (0, 7), (3, 7), (6, 2^(nu/2) - 1), (6 + nu/2, 2^(nu/2) - 1)`. A half lists `(c, h)` for `c = 37..73` with `h` innermost, then the power columns, then `(c, h)` for `c < 37`.

Position `(k < 512, y < 8192)` is the point `gen^(k + brv13(y) (q_hf - 1) / 8192)`, where `brv13` reverses 13 bits. Each half evaluates its columns at its own point modulo `q_hf`, as least residues. The position's row holds the `292 + np` values of half 0, then the first `144 + np` values of half 1, two to a word (low half-word first): `218 + np` words. Its index is `((y >> rr) << (9 + rr)) | (k << rr) | (y mod 2^rr)`, with `rr = 13 - cap`. The tree has `2^22` rows and is hashed under the list's salt, with tag 1 and the two domains of [the scheme, section 3](moraine-two-layer.md#3-hash-functions). From the rows up, a step hashes four consecutive digests in index order, or two at the last step if `22 - cap` is odd, until `2^cap` digests are left. `com` is `n_sh`, then these digests. An opening is the row, then the siblings of each step in index order.

## 4. Oracles and the start

- `O1`: in column `k` of 64, row `i + S jl` (`jl < 128`) is word `128 k + jl` of slot `i`. The 63 columns that meet a committed word are sent.
- `O2` holds `f[key][l] = sum_(c<73, h<4) r^(64 h) wc[c] R_key[c][64 h + l]` (section 5) in bits. For `pi = 24 v + b`, bit `key mod 64` of word `((pi mod 16) 64 + l) S/64 + key div 64` of long column `pi div 16 < 14` is bit `b` of coordinate `v` of `f[key][l]`. With `dd = nu + 4 - hc`, column `col 2^dd + e` is words `e 2^hc..(e + 1) 2^hc` of long column `col`.
- `O3` is the arithmetic table of section 6.

`O2` and `O3` exist in each half, and row `2 k + hf` of a column is row `k` in half `hf`. `Sample(o)` reads the oracle's cap (128 digests), draws `pt = (hc + 1) + 6 + 6` `ChalE` (row, bit, column) and reads `v`. It is the claim that `v` is the extension of the oracle's bits at `pt`, over the column numbers of section 9, with a seventh column coordinate that is 0 for `O2` and 1 for `O3`. Caps of oracles are sent in the order of section 9.

```text
st = (3 + 2^17) || par || com || bitmap || s || md;  pad = (16 - (8 + |st|) mod 16) mod 16
Absorb vk, |st| + pad + 10,272, st, pad zeros, the digest words
4 ReadK (a salt); cap of O1 = ReadDigests(128); p1s = nu ChalE; p1w = 13 ChalE; v1 = ReadE
     # claim: sum_(i,j) eq(p1s, i) eq(p1w, j) (word j of slot i) = v1
```

## 5. The ring check

The verifier reads, draws and checks paths. It does no arithmetic in `F_hf`.

```text
Grind(18); wr = ChalF; tf = nu ChalF, slot bit nu-1 first
quot[0..256] = Both(256, 256); Grind(21); r = ChalF
per slot bit, nu-1 first: (d0, d2, d3) = Both(3, 2); Grind(13); x = ChalF                 # xs
(A_0..A_10, a_0..a_5, TR) = Both(18, 11); Grind(16); phi = ChalF
Sample(O2); Grind(gk)
for f = cap down to 0 with bit f of t set, for y' < 2^f:
    wd = ChalW; k = (wd >> 16) mod 512; y = (y' << (13 - f)) | (wd mod 2^(13 - f))
mq = ChalF; per query, in order: take its opening by Hint and require its path to com
per round (bits 5 down to 0 of l, then bits nu-1 down to 0 of key): (m0, m2) = Both(2, 2); Grind(13); x = ChalF      # xl, xk
(fs, us) = Both(2, 2)
```

The *clear items* of a half are, in order: the `nu + 1` bits of `s` (top bit first, five words each, with the bit in word 0), then each `ChalF` and each value of `Both` above, with the opened rows after `mq`: `9 nu + 299 + t` items. A draw gives its nine words to both halves. A read value or a row gives the words of its half, filled with zeros to the length of half 0.

*The four checks.* The table of section 6 states them in each half. Here `eq` is over `F_hf` (`1 - a - b + 2 a b`), `wr_k = wr^k`, `phi_i = phi^i`, `o_en = wr^(7 + en)` for entry `en < 107`, `o(gp, a)` is the weight of the entry that row `a` of group `gp` names (0 if none), `e[j][h] = eq(xs, j) r^(64 h)`, `et = on eq(tf, xs)`, `Sr = sum_(u<256) r^u` and `sel = sum_(j<s) eq(xs, j)`.

For slot `j` with key rows `R`, put `g_j = sum_(k<6) wr_k (sum_a R[5 k + a] z_a + R[30 + k] c - w_k) + wr_6 (R[36] - tr)` and `A_i = sum_(a<18) o(gp, a) R[37 + 2 a + cl]` for `i = gp + 6 cl`. An honest `quot` is `(on sum_(j<s) eq(tf, j) g_j + sum_(j<s) sum_i A_i dg_(j,i) - sum_en o_en el_en) / (X^256 + 1)`. The 18 values are `A_i`, `a_a = sum_k wr_k R[5 k + a]`, `a_5 = sum_k wr_k R[30 + k]` and `R[36]`, at `(xs, r)`.

1. From `claim = (r^256 + 1) quot(r)`, each slot round sets `d1 = claim - 2 d0 - d2 - d3` and `claim = d0 + x (d1 + x (d2 + x d3))`. Then `claim = sum_(l<64) r^l sum_(m<19) ws_m LS[m][l] + et (wr_6 TR - sel Sr (524,091 sum_(a<5) a_a + sum_(k<6) wr_k / 32))`.
2. Put `wc[5 k + a] = phi_(11+a) wr_k`, `wc[30 + k] = phi_16 wr_k`, `wc[36] = phi_17`, `wc[37 + 2 a + cl] = sum phi_(gp + 6 cl) o(gp, a)` over `gp < 6` with `gp + 6 cl <= 10`, and `y_q = sum_(c,h) r^(64 h) wc[c] row_q[(c, h)]` for query `q < t`. From `claim = sum_i phi_i A_i + sum_(a<6) phi_(11+a) a_a + phi_17 TR + sum_q mq^(t-q) y_q`, each round sets `claim = m0 + x (claim - 2 m0 - m2 + x m2)`. Then `claim = fs (us R6 + sum_q mq^(t-q) X_q)`, with `R6 = prod_(k<6) (1 - xl_k + xl_k r^(2^k))` and `X_q = sum_(key,l) eq(xk, key) eq(xl, l) x_q^(64 key + l)`, read from the power columns, where `x_q` is the point of query `q` in this half (section 3).
3. `us = sum_key eq(xk, key) eh[key]`, with `eh[key] = eq(xs, j)` if slot `j` holds `key`, else 0.
4. `fs = sum_l eq(xl, l) sum_(v<9) X^v LK[l][v]`.

The *link rows* are `LS[m][l] = sum_(j<S, h<4) e[j][h] X_m[j][64 h + l]` and `LK[l][v] = sum_key eq(xk, key) f_v[key][l]`. In the table below, `sw1 = sum_(x<54) o_(2x) e[x][0]`, `sw2 = sum_(x<53) o_(2x+1) e[x][0]`, `(sl_0..sl_4) = (sw1, 64 sw1, RX sw1, 64 sw2, RX sw2)`, `sh_0 = sw2` and `sh_i = 1,024 sl_i` for `i > 0`.

| `m` | segment `X_m` | `ws_m` | L factors (plane, `e`) | N factors |
|-|-|-|-|-|
| `i < 5` | `lo_i` | `et a_i + A_i - sl_i` | (20 i + e, e), e < 10; (20 i + 19, 10) | (20 i + 19, e), e = 8, 7, 3, 0 |
| 5 | `pos + (q - 1) neg` | `et a_5` | (250, 0), (251, 23) | (251, 13) |
| 6 | `dg_10` | `A_10` | (122 + 24 k, k), k < 6; (250, 6); (251, 7) | none |
| `7 + k` | `k' + 32 (v' + x)` | `-et wr_k / 32` | (100 + 24 k + i, 5 + i), i < 16; (116 + 24 k + d, d + 1), d < 4; (120 + 24 k, 0); (121 + 24 k, 5); (123 + 24 k, 21); (244 + k, 22) | (244 + k, 13) |
| 13 | nibbles of $`tr`$ | `-et wr_6` | (252 + d, d), d < 4 | none |
| `14 + i` | `hi_i` | `1,024 et a_i + A_(5+i) - sh_i` | (20 i + 10 + e, e), e < 10 | (20 i + 19, 0) |
| `19 + v` | `LK[.][v]` | | on `O2`: (24 v + b, b), b < 23 | none |

The integer weight of a plane is the sum of `2^e` over its L factors less the sum of `2^e` over its N factors.

## 6. The arithmetic table

In each half, `O3` has four regions `TAU, KP, EH, CLEAR` (0 to 3) of `2^le` entries of 8 words: word `w` of entry `en` of region `g` has address `(g 2^le + en) 8 + w`. Row `rho < 2^lr` has `tau_i` = limb `i` of TAU entry `rho`, `k_i` = bits `40 i..40 i + KB` of KP entry `rho` (`i < 9`), and the value `V = tau + q_hf k` in $`\mathbb{Z}^9`$. EH entries have the form of TAU entries. CLEAR word `j` is word `j mod 8` of entry `j div 8`. As an oracle, column `(g, w, h)`, `h < 2`, row `k < 2^hc` is word `w` of entry `h 2^hc + k`. The 39 columns sent are TAU (`w < 5`), KP, EH (`w < 5`, `h = 0`) and CLEAR (`h = 0`), with `g` outermost and `h` innermost.

*Exponents.* For random `eta_0..eta_8`, `Rt(rho) = prod eta_i^tau_i` and `Rk(rho) = prod (eta_i^q_hf)^k_i`. `B_v(a) = prod_u zb(v, u)^tau_u(a)`, with `zb(v, u) = eta_(u+v)` if `u + v < 9`, else `eta_(u+v-9)^2`, is `Rt` of `X^v tau(a)`. The table `V1` of `2^lv` bases holds `Rt(x)` at `x`, `Rk(x)` at `2^lr + x`, `B_v(mult + a)` at `a + 2^lm (2^(hb+1) + v - 1)` for `1 <= v < 9`, where `hb = lr - lm`, and 1 elsewhere. A *cell* is a product of up to 16 powers `V1[beta]^limb(alpha)`, and `LT(rho)` is the product of the cells of row `rho`, up to 32, named by `gamma`. The three *wirings* have 32-bit entries, all ones for empty: `gamma[32 rho + i]` is a cell, `beta[16 c + j]` an index of `V1`, and `alpha[16 c + j]` a half-word of `O3` (twice the address, plus 1 for the upper 32 bits).

Block names stand for their first rows, and `len(.)` for their lengths. A row with cells has `V` equal to the sum of its cells' vectors. The four rows of `CK` also have `tau = 0`, so their sums vanish modulo `q_hf`. `ONE` has `V = (1, 0, ...)`. Row `l + 64 m < 2^11` with factors in the table of section 5 is a link row. Other rows have `V = 0`. Row `WE + 4 j + h` holds `e[j][h]`, with the one cell `wec + 4 j + h`. Row `WK + key` holds `eq(xk, key)`, with the one cell `wkc + key` if `WK` lies outside `MC`. The wirings, `Kw` and `clear_at` are right if the rows, read as a straight-line program, make exactly the checks of section 5. The inputs of that program are limbs 0 to 8 of rows, of the `2^nu` entries of EH and of read values, the other clear items, the constants and the link rows. So `alpha` names only limbs 0 to 8 of TAU entries and of EH entries below `2^nu`, and half-words of CLEAR that hold a limb of a clear item or of a word of `Kw`. Some other words of `O3` are free for the prover, so `alpha` must not name them. `ONE` and the link rows have no cells, and outside `WE` and `WK` only rows of `MC` have cells. No cell takes an `Rk` as its base, no wiring has an entry past the coordinates of its claim (section 10), and no two clear items or words of `Kw` share a word of CLEAR. All of these lie below word `nclear <= 2^14`, in the part that R8 reads. In the pinned wirings, rows 3, 0, 1 and 2 of `CK` are checks 1 to 4, up to sign, as [a test on random inputs](../code/aggregate/reference/tests/meaning.rs) finds. Both halves share the wirings and `clear_at`, and differ in the words of `Kw`.

A point `x^` below has one more coordinate, placed last, for the half. `x.h` is that coordinate alone, and `x` is the point without it. `Region(g0, p, ww; y)` is the claim on `O3` with column weights `[g = g0] ww_w eq(p[hc..], h)` and row point `(y) || p[..hc]`, where `p` is filled with zeros to `le` coordinates. `Hor_g(x_0, ..., x_k) = x_0 + g Hor_g(x_1, ..., x_k)^2`.

```text
R0  Sample(O3); Grind(g0); eta_0..eta_8, chi, chi', eta', u0, u1 = 14 ChalE; require each eta_i != 0 and chi != 1
    zeta^ = (u0, u0^2, u0^4, ...), 14 + 1 coordinates; xi^ = (u1, u1^2, u1^4, ...), lr + 1
R1  claim = 0; xi'^ = lr + 1 Poly_4, lowest first; LT, LL0, NL0, Rt, Rk = 5 ReadE
    eL = prod_(11 <= i < lr) (1 + xi'_i); LL = eL LL0 + 1 + eL; NL = eL NL0 + 1 + eL
    require claim = eq(xi^, xi'^) (LT + LL + 1 + eq(xi', ONE) (eta_0 + 1) + Rt Rk NL)
    run section 7 on (xi'[..11], xi'.h, LL0, NL0), giving (gp^, Gv) and (kp^, Kv)
R2  LM = ReadE; claim = LM; (row^, pos) = Dense(5; xi'[..len(MC)] || xi'.h, ()); value = claim; lb = ChalE
    claim = LT + 1 + eq(xi'[len(MC)..lr], MC >> len(MC)) (LM + 1) + lb (value + 1)
    pc^ = lc + 1 Plain, lowest first; wm, u = 2 ReadE
    require (eq(xi'.h, pc.h) W1 + lb eq(row.h, pc.h) wm) u = claim
      W1 = blk(WE, wec) + [WK outside MC] blk(WK, wkc)
      blk((f, l), c0) = eq(xi'[l..lr], f >> l) eq(pc[l..lc], c0 >> l) eq(xi'[..l], pc[..l])
R3  claim = u + 1; pr = pc^; pl = ()
    for arity a in (2, 4, 4, 4, 4): EqR_a over pl, then over pr; m_0..m_(a-1) = a ReadE; require prod m = claim
        log2 a times: y = ChalE; m = (m_2i + y (m_2i + m_(2i+1)))_i; pl = pl || y.   claim = m_0
    claim += 1; rs = EqR_2 over pl[..4]; rr = EqR_2 over pr; pa* = rr || rs; b_0..b_22, u_0..u_22 = 46 ReadE
    require sum_(k<23) eq(pl[4..], k) b_k u_k = claim
    g = ChalE; claim = Hor_g(u_22, ..., u_0); pt = lc + 5 Plain, highest first; v = ReadE
    o = pt + 1; tw_0 = prod_k (o_k + pa*_k); for i = 1 to 22: o = sqrt(o); tw_i = prod_k (o_k + pa*_k)
    require Hor_g(tw_0, ..., tw_22) v^(2^22) = claim; xp* = o + 1
    coordinate lc of pa* and xp* is the half (pa.h, xp.h); pa and xp are the other lc + 4 coordinates
    ml = ChalE; claim = sum_k ml^k b_k; lp^ = le + 7 Plain, highest first; va, d_0..d_63 = 65 ReadE
    require eq(pa.h, lp.h) va sum_(k<23) ml^k (d_k + lp_0 (d_k + d_(k+32))) = claim
R4  pb = 6 ChalE; claim on O3 at the address point lp[1..] (3 word, le entry, 2 region coordinates), half lp.h,
    bit weights eq(pb, .), value sum_l eq(pb, l) d_l
R5  pk^ = 3 ChalE; lb = ChalE; claim = v + sum_(i = 1 to 5) lb^i val_i, val = (Rt + 1, Rk + 1, Gv + 1, Kv + 1, 0)
    px^ = lv + 1 Plain, lowest first; wb, uv = 2 ReadE
    require (eq(xp.h, px.h) wb + sum_i lb^i eq(y_i, px.h) eq(N_i, px)) uv = claim
      N = ((xi', 0), (xi', 2^lr), (gp, WE), (kp, WK), (pk, CK)), (p, c) = p || bits |p|..lv of c; y = (xi'.h, xi'.h, gp.h, kp.h, pk.h)
R6  ng = 2^(lv - lm); claim = uv + 1; Dense(7; px[..lm], px[lm..] || px.h); then Bottom(lv - lm + 4) on its output
      in row a, word w' + 8 (g + ng hf) is word w' of half hf's entry: TAU g 2^lm + a (g < 2^hb), KP (g - 2^hb) 2^lm + a
      (g < 2^(hb+1)), TAU mult + a for B_v (g = 2^(hb+1) + v - 1), none else
      lf at bit l of that word: eta_i^(2^e) or zb(v, i)^(2^e), (i, e) = (2 w' + l div 32, l mod 32), if i < 9 and e < 23;
      for KP (eta_i^q_hf)^(2^e), (i, e) = divmod(64 w' + l, 40), if i < 9 and e < KB; else 1
    require the table claim, by its sum; vt, vp, vm = 3 ReadE; y = ChalE
    with the bit claim (row, word, bit, value): wp = word[..3]; pg^ = word[3..]
    require vt prod_(j>=hb) (1 + pg_j) + vp pg_hb prod_(j>hb) (1 + pg_j) + vm sum_(v = 1 to 8) eq(pg, 2^(hb+1) + v - 1) = value
    claims on O3, bit weights eq(bit, .), ww = eq(wp, .), e1 = row || pg[..hb]:
      Region(TAU, e1, ww; pg.h) + y Region(KP, e1, ww; pg.h) = vt + y vp;   Region(TAU, row || bits of mult >> lm, ww; pg.h) = vm
R7  require s_nu s_i = 0 for i < nu; p_0 = chi^64; p_(x+1) = p_x (1 + b_x (chi + 1))       # s_i bits of s, b_x bits of the bitmap
    require p_S = prod_(i<=nu) (1 + s_i (chi^(2^i) + 1))
    claim = 0; pt = nu Poly_2, lowest first; B, D = 2 ReadE
    cL = (chi + 1)^-1 sum_x eq(pt, x) (p_x + p_(x+1)) + chi' sum_x eq(pt, x) chi'^x (1 + b_x); cR = sum_(64 <= x < s) eq(pt, x) chi^x
    require cL B + cR D = claim
    claims on O3, ww_w = eta'^w (w < 5), bit weights X^l:
      Region(EH, pt, ww; eta'^5) = B;   Region(TAU, (0, 0) || pt || bits of WE >> len(WE), ww; eta'^5) = D
R8  CLEAR_hf = the clear items at clear_at, Kw's words at their offsets, zero elsewhere
    claim on O3: Region(CLEAR, zeta[3..], eq(zeta[..3], .); zeta.h), bit weights X^l,
    value sum_hf eq(zeta.h, hf) sum_j eq(zeta, j) CLEAR_hf[j]
```

R1 is one zerocheck of all row equations. R2 and R3 open rows into cells and cells into bits of exponents and Frobenius powers of bases, which the twist folds into one claim. R5 and R6 open bases into bits of `O3`. R7 checks that the bitmap has weight `s - 64`, which is what ties `s` to the statement in a circuit (its bits are held to 0 or 1, and `sum_i 2^i s_i` is the word `s`), and that EH copies `e[j][0]` to the key of rank `j - 64`. R8 ties CLEAR to the transcript. Six claims on `O3` result (the two of R6, R4, R8, the two of R7), and three on wirings: `gamma` at `(row || pos, pc)` with value `wm`, `beta` at `(xp, px)` with value `wb`, and `alpha` at `(pa, lp)` with value `va`.

## 7. The link

With `Gb[4 j + h] = Rt(WE + 4 j + h)` and `Kb[key] = Rt(WK + key)`, the *plane roots* of a half are `PL[0][l + 64 pi] = prod_(j, h) Gb[4 j + h]^(plane pi of coefficient 64 h + l of slot j)` and `PL[1][l + 64 pi] = prod_key Kb[key]^(bit (key, l, pi) of O2)`. Link row `l + 64 m` has `LL = prod frob^e(PL)` over its L factors and `NL`, the same product, over its N factors, so honest data give `LL = NL prod eta_i^V_i`. List `k0` (0 for L, 1 for N) of segment `m` has class `cs = (m mod 16) + 16 k0 + 32 (m div 16)`. A factor sits at position `o = e`, except `(121 + 24 k, 5)`, which sits at `o = 24`: `ex(o) = o` for `o < 24` and `ex(24) = 5`. The table `omega` is 1 at row `o + 32 cs`, column `pi + 256 side`, wherever such a factor sits (502 ones).

```text
 1  w = ChalE; claim = LL0 + w (LL0 + NL0)
 2  (row, pos) = Dense(5; xi'[0..6], xi'[6..10] || w || xi'_10 || xi'.h); o1 = pos[0..5]; pr = row || pos[5..12]
 3  fv_0..fv_24 = 25 ReadE; require claim + 1 = sum_(o<25) eq(o1, o) fv_o
 4  g, h = 2 ChalE; fv_5 += h^32 fv_24; claim = fv_23; for i = 22 down to 0: claim = fv_i + g sqrt(claim)
    gw_o = prod_(i<o) sqrt^i(g) for o < 24; gw_24 = gw_5 h
 5  d_0..d_26 = 27 Plain; pt[PW_i] = d_i (i < 13), PW = (5, 4, 3, 2, 1, 0, 6, ..., 12); o2 = (d_17, ..., d_13)
    pp[PO_i] = d_(18+i) (i < 9), PO = (3, 2, 1, 0, 4, ..., 8); P0, Av = 2 ReadE; Boundary
    require claim = Av (P0 + 1) sum_(o<25) eq(o2, o) gw_o eq(sqrt^ex(o)(pr), pt)
 6  claim = P0; Dense(nu; pt[0..6] || pp[0..4], pp[4..9] || pt_12), whose pos is (nib: 4, low: nu - 4, seg: 4, side, half)
    Bottom(nu + 2), with word coordinates in the order (seg_0, seg_1, low, seg_2, seg_3, side, half) at nu = 8,
    else (low, seg, side, half); put its claims back in the order (low, seg, side, half)
    bit claim (row', (low*, seg*, side*, half*), bit*, value*); row* = row' || seg*
 7  VL, VK = 2 ReadE; Boundary; require value* = (1 + side*) VL + side* (1 + low*_(nu-6)) (1 + low*_(nu-5)) VK
 8  table claim (rb, tp, rt, dv) over (nib, low, seg, side, half): dn_k = 1 + tp_k + rt_k; require prod dn_k != 0
    tp'_k = tp_k rt_k / dn_k; claim = dv / prod dn_k; p = tp' without seg; p_i = EqR_4(p_i) for i rising: (nib', low', side', half')
    x_0..x_3 = 4 ReadE; require prod_b (1 + rb_b x_b) = claim; nu_0, nu_1 = 2 ChalE; Gv, Kv = 2 ReadE
    require sum_b eq((nu_0, nu_1), b) x_b = (1 + side') Gv + side' (1 + low'_(nu-6)) (1 + low'_(nu-5)) Kv
```

In step 6, on side 0, bit `4 k + h` of word `low` is plane `pi` of coefficient `64 h + l` of slot `16 low + k`. On side 1, bit `k` of word `low < 2^(nu-6)` is the bit of `O2` at key `64 low + k`, and the other words of side 1 are zero. At each `seg`, the leaf `lf` of bit `i` of word `low` is `Gb[64 low + i]` on side 0 and `Kb[64 low + i]` on side 1, and at those other words of side 1 it is 0, not 1. Rows are `(l, pi mod 16)`, and `seg = pi div 16`. Four claims result.

- *Link 0*, on the plane block: slot point `bit*[2..6] || low*`, word point `row*[4..6] || bit*[0..2] || row*[8..14]`, bit point `row*[6..8] || row*[0..4]`, value `VL`. Its weight on a bit is `eq` at the word point times `eq` at the bit point.
- On `O2`, half `half*`: key point `bit* || low*[0..nu-6]`, `l` at `row*[0..6]`, `pi` at `row*[6..14]`, value `VK`.
- To R5: `gp = (nu_0, nu_1) || nib' || low'` and `kp = (nu_0, nu_1) || nib' || low'[0..nu-6]`, both with half `half'`.
- On `omega`: row point `o2 || pt[6..12]`, column point `pp`, value `Av`.

*Link 1* ties the digest words to `O1` and is drawn after R8. `u = ChalE`, `cw_i = u^(2^i)` for `i < 9` and `cs_i = u^(2^(9+i))` for `i < 6`. Its slot point is `cs` filled with zeros, and its value is `sum_(x<64, y<512) eq(cs, x) eq(cw, y) clear_x[y]`, where `clear_x[y]` is the digest word at word `y` of slot `x`'s plane block, or zero. Its weight on bit `b` of word `y` is `eq(cw, y) X^b` if `y div 16` is in `CB`, else zero.

## 8. The Boolean half

*Constants.* Among the roots of `x^8 + x^4 + x^3 + x + 1` in the span of `cb_0..cb_7`, `al` is the one with the least word. The sum `f8(v) = sum al^i` runs over the set bits of the byte `v`, and byte products are taken in that field. `t1, t2, t3 = cb_8, cb_16, cb_32`; `tw(y) = t1^(bit 0 of y) t2^(bit 1 of y)`. Taking `x` to be the byte 2, define `g_k = f8(x^k)`, `d_k = f8(x^5 / (x^k x^((k+2) mod 5)))` and `ax = f8(x)`. The table `zk` has `zk[y] = tw(y)` for `y < 4`, `zk[4] = f8(0x20) + f8(0x08) t1` and `zk[16 + 4 a + b] = Y tw(a) f8(4^b)` for `a, b < 4`. Below 32, it is 0 at any other index. The Lagrange weight at `z` of the point `f8(i)`, among `f8(0..64)`, is `lag[i]`. Finally, `r0 = t3 / (1 + t3)`.

```text
for links 0, 1: absorb 7168, the count of word coordinates (10, 9), then the limbs of the value and of the slot point's
    nu coordinates, lowest first
ro = nu ChalE; rt = r0 || 7 ChalE; gs = ReadList(63); z = ChalE
claim = G(z), G of degree <= 126, zero at f8(0..64), and gs[k] at f8(64 + k)
ub = 3 ChalE; h = ub_0 value_0 + ub_1 value_1 + ub_2 v1
for k = nu-1 down to 0: d, e, h0, h2 = 4 ReadE; x = ChalE; zo_k = x
    claim += ro_k d + x (d + e + x e); h = h0 + x (h + h2 + x h2)
cb = ReadE; claim += cb; mv_0..mv_2 = 3 ReadE; require h = sum_c ub_c eq(slot point of c, zo) mv_c      # p1s for c = 2
for k = 7 down to 0: d, e = 2 ReadE; x = ChalE; zt_k = x; claim += rt_k d + x (d + e + x e)
for k = 4 down to 0: c0, c2, c3 = 3 ReadE; x = ChalE; zy_k = x; claim = c0 + x (claim + c2 + c3 + x (c2 + x c3))
p_0..p_3 = 4 ReadE; require zk~(zy) (p_0 p_1 + p_2 p_3) = claim
# the linear check
a = 6 ChalE; lw = 2 ChalE; claim = sum_(i<4) a_i p_i + a_4 cb + a_5 mv_2 + lw_0 mv_0 + lw_1 mv_1
p = (pj: 13, ps: 6) = 19 Plain, lowest first; v = ReadE                   # the bits of O1 at (zo, pj, ps)
known = sum_q lw_q (link q's weight at (ps, pj[..len_q])) eq(pj[len_q..13], 7168 >> len_q)
        + a_5 eq(p1w, pj) prod_(k<6) (1 + ps_k (1 + X^(2^k)))
# the closing rounds
require 1 <= s <= S; e0 = eq(p, 0); sel = sum_(j<s) eq(zo, j)
claim += (RR + known) v + sel e0 Kr
zc = (b': 6, c, idx: 13) = 20 Plain, lowest first; Tv, Kv = 2 ReadE; Mv = MM(zo, zc)      # in a circuit a hint, which leaves as a claim
require claim = wrow (v Tv + e0 (sel Kv + Mv))
lb = ChalE; leave (zc, p, lb; (1 + lb) Tv + lb e0 Kv) and (zo, zc; Mv)
```

`RHO` and `pi(i)`, the lane that lane `i` moves to, are defined in [the shared tools, section 7.1](aggregate-proof-system.md#71-keccak-by-layers), and `MM` in [their section 8](aggregate-proof-system.md#8-the-fold-of-claims). `len_q` is the number of word coordinates in link `q`. Here `et` and `el` are the `eq` tables of `pj[0..8]` and `pj[8..13]`; `q0[t] = eq(rt, t)`; `q1[t] = eq(zt, t)`; `Cr_y(d) = sum_b eq(y, b) lag[(b + d) mod 64]`; and for lane `i = k + 5 y < 25`:

```text
wb0[i] = zk[y] (g_k + g_((k+3) mod 5) + [k = 1] d_1^2);  wo[i] = zk[y] g_k;  wb1[i] = eq(zy, y) qa_k d_k
qa = (a_1 + a_3, a_2 + a_3, a_0 + a_2, a_1, a_0)
for lane weights w: cs[k] = sum_y w[k + 5 y]
   P_y(w)[i] = Cr_y(RHO[i]) (w[i] + cs[(k+4) mod 5]) + Cr_y(RHO[i] + 1) cs[(k+1) mod 5]
   S0_y(w) = sum_i P_y(w)[i] wb0[pi(i)];  S1_y(w) the same with wb1
SH = {24 u + j: u < 10, 1 <= j < 24};  SM = {24 u + j: u < 10, j < 24}
RR = a_4 (S0_ps(el) sum_SH q0[t] et[t-1] + (sum_l el[l] wo[l]) Cr_ps(0) sum_SM q0[t] et[t]) + S1_ps(el) sum_SH q1[t] et[t-1]
Kr = a_4 wo[0] sum_(u<10, j<24) q0[24 u + j] sum over set bits b of Keccak's constant j of lag[b]
se_e = eq(idx[0..3], e); yb = idx[3..7]; Qk = sum_(t<64) eq(idx[7..13], t) qk[t]
Bk = sum_(u<10) eq(idx[5..13], u) qk[24 u]; elo[l] = eq(idx[0..5], l)
gen = Cr_b'(0) [ a_4 (se_2 + ax se_5) (sum_(y<16) eq(yb, y) zk[16 + y]) Q0
               + (a_0 se_0 + a_1 se_1 + ax a_2 se_3 + a_3 se_4) (sum_(y<16) eq(yb, y) eq(zy, 16 + y)) Q1 ]
wrow = (1 + c) gen + c (a_4 S0_b'(elo) B0 + S1_b'(elo) B1)
```

Rows of the table `T` are indexed by `(b', c, idx)` and its columns by `(j, b)`. When `c = 0`, with `idx = 8 g + e`, `T` has a 1 where an odd number of the terms of expression `e` in generic row `g` place bit `b` of word `j` on bit `b'`. When `c = 1`, with `idx = 32 u + l`, the rule is the same, applied to input `l` of unit `u`. `Kc` has the value of bit `b'` of the expression's constant, and 0 at the 27 message positions.

## 9. The opening

A claim `(wcol, wbit, prow, value)` states `sum wcol(c) wbit(b) eq(prow, k) bit_b(word k of column c) = value`. *Group 0* is `O1` (6 column bits, columns keeping their numbers of 64, rate 4, 104 queries), with the one claim `(eq(pj[7..13]), eq(ps), zo || pj[0..7], v)`. *Group 1* is `O2` (columns numbered from 0) and `O3` (its 39 sent columns numbered 64 to 102, in section 6's order), with 7 column bits, rate 6 and 72 queries. Its nine claims are the samples of `O2` and `O3`, the link's claim on `O2`, and section 6's six: the two of R6, R4, R8 and the two of R7. These six put their weights on the sent columns alone, while the first three keep `eq` on all 128 column numbers. The link's claim has bit weights `eq` on the key point's low 6 coordinates, row point (half, the key point's other coordinates, `l`, the low `hc - nu` coordinates of `pi`), and column weights `eq` on `pi`'s other coordinates, filled with zeros.

A row of an oracle is `Enc(column)(x)` over its sent columns, hashed with `dom` 1, and nodes are binary, with `dom` 2. The *families* of a set of `t` queries are the set bits `f` of `t`, from the largest, `f0`, down. The set's tree stops at a cap of `2^(f0+1)` digests, sent in pairs: the pair sent `j`-th holds entries `2 rev(j)` and `2 rev(j) + 1`, where `rev` reverses `f0` bits. Each query opens on its own: the row, then one sibling for each height below the cap. `Rounds(k)` is `k` `Plain` rounds that update the claim in hand (`h` or `h_grp`), highest variable first, returned lowest first.

```text
for group 0, then group 1:
   u = ChalE; h = sum_(i >= 0) u^i value_i
   group 0: sl = ReadList(64); require sum_b wbit(b) sl_b = h; pr = prow; pc = pj[7..13]
   group 1: pr = Rounds(row bits); pc = Rounds(7); pb = Rounds(6); sl = ReadList(64)
            require h = (sum_i u^i eq(prow_i, pr) wcol_i~(pc) wbit_i~(pb)) sl~(pb)
   ch_0, ch_1 = 2 ChalE; xi_0 = 1; xi_(i+1) = xi_i ch_(i div 32)^(2^i)
   h_grp = sum_(i<64) xi_i sum_z X^z frob^i(sl_z); cp = Rounds(column bits) on h_grp
h = h_grp(0); size = group 0's row bits; terms = [Ring(0)]
for l = 0, 1, 2:
   join = (l = 1); tot = size + [join]
   if join: zj = ChalE; h += zj h_grp(1); add zj Ring(1), in block 1
   l < 2: next = ReadDigests(cap of level l); zd = ChalE; vd = ReadE.    l = 2: fin = ReadList(2^tot)
   Grind(pow_l); iw = ceil(t / 3) ChalW; gq = ChalE          # t counts the running set's queries, then group 1's if it joins
   query q (from 0, running on into group 1's set) of family f, member j, in a set of depth dp = size + its rate:
       x_q = ((iw_(q mod |iw|) >> 21 floor(q / |iw|)) mod 2^(dp - f)) + 2^(dp - f) rev_f(j)
   for each set, oracle and query: take the row and its siblings by Hint; require the path to the cap
       y_q = sum over the set's oracles and columns c of eq(cp, c) word_c (a group), or sum_j eq(pt, j) element_j (level l - 1)
   h += gq vd (l < 2) + sum_q gq^(t + 1 - q) y_q
   add Ood(zd, gq) over tot variables (l < 2), and Rows of each set over size variables, group 1's in block 1
   pt = Rounds(fold_l, or tot at l = 2); at the join require the first challenge != 1
   for each challenge, at positions tot - 1 down: a term whose top unbound variable lies there binds it (r_b);
       any other term is multiplied by the challenge if it lies in block 1, else by 1 + the challenge
   size = tot - |pt|
require every challenge of the Rounds at l = 0, 1, 2 to be != 0, fin~(pt) != 0, (sum of terms) fin~(pt) = h, and no word left, where
   Ring = sum_(i<64) xi_i eq(frob^i(pr || pc), r || cp)
   Ood  = gq prod_(b<tot) (1 + r_b + r_b zd^(2^(tot-1-b)))
   Rows = sum over the set's queries of gq^(t + 1 - q) prod_(b<size) (1 + r_b + r_b cm(x_q >> b))
```

The running set is group 0 at `l = 0`, and level `l - 1` after that. Level `l` commits the running table of `tot` variables as `2^fold_l` columns, so a row is `2^fold_l` elements in turn, four words each.

## 10. The claims that leave

| Table | Holds | Entry | Column part; row part; selector of the point |
|-|-|-|-|
| 8, 9 | `T`, `Kc` (in column 0) | section 8 | `ps`, `pj`; `b'[0..4]`, `c`, `idx`; `b'[4..6]` |
| 10 | `gamma` | cell, at (row of `MC`, position) | `C = row \|\| pos`, `R = pc` |
| 11 | `beta` | index of `V1`, at (cell, slot) | `R = xp[lc..lc+4] \|\| xp[..lc]`, `C = px[lm..lm+3] \|\| px[..lm] \|\| px[lm+3..]` |
| 12 | `alpha` | half-word, at (cell, slot) | `R = pa[lc..lc+4] \|\| pa[..lc]`, `C = lp` |
| 13 | `omega` | section 7 | `R` = row point, `C` = column point |

A wiring's extension at `(pr, pc)` sums `eq(pr, place) eq(pc, entry)` over non-empty entries. In the stack, a wiring claim has column part `C`, row part `R[0..4] || 0 || R[6..]` and selector `R[4..6]`, with points read without their half and filled with zeros. The first claim takes the table coordinates `(lb, 0, 0, 1)`, so that it weighs tables 8 and 9. The order is: this claim, `gamma`, `beta`, `alpha`, `omega`, then the message table. A native verifier evaluates all six.

## 11. Round errors

`e_hf` is the largest mass of a `ChalF` value ($`2^{-206.98}`$, $`2^{-206.79}`$). Samples pin one codeword of each oracle's list. `L` is a list size at the Johnson radius, and `X` is the count $`8M^2(m' + 1/2)^3/(3D)`$ of bad fold challenges for a code of length $`M`$ and degree $`D`$, at a multiplicity $`m' \ge 3`$ and an agreement of at least $`(1 + 1/(2m'))\sqrt{MD}`$ ([Dao, Kominers and Thaler, 2026](https://eprint.iacr.org/2026/2056), Theorem 5.12 and Corollary 7.7). The bits given are the least over the three classes, after grinding <sup>[computed](../code/calc/aggregate/round-errors.py)</sup>.

| Round | Error before its nonce | Bits |
|-|-|-|
| `wr`, `tf` | `max(113 e_0, 107 e_1)` | 218.05 |
| `r`; a slot round; `phi`; a round on keys | `511 e_1`; `3 e_0`; `17 e_0`; `2 e_1` | 218.79; 218.40; 218.89; 218.79 |
| queries to the key table, `mq` | `((64 S - 1) / 2^22)^t + t e_1` | 218.44 |
| R0 | about `2^(23 + KB) / 2^256`; a false `s` passes R7 for at most `2^(nu+1)` values of `chi` | 218.99 |
| the twists of R3 and of the link | degree `2^22`, `2^23`, times both lists | 222 |
| samples; the point of link 1 | two codewords of a list agree; degree `2^15` | 240; 241 |
| other rounds of sections 6 to 9 | degree at most 127, times the lists from section 8 on | 238 |
| ring switch | `(2^32 + 2^31) L / 2^256` | 218.09 |
| folds and `zj`; `zd` | `(X + 2 L) / 2^256`, plus `9 L_1 / 2^256` where group 1's `u` follows a fold and `L L_1 / 2^256` where `zj` does, with `L_1` the list size of group 1; `L^2 2^(tot-1) / 2^256`, with `L` the list size of level `l` | 218.31; 227.91 |
| queries of the opening, `gq` | the largest (agreement)^queries of a queried set, plus `L (t + 1) / 2^256` for all `t` queries of the round, with `L` the list size of level `l` (1 at `l = 2`) | 218.10 |

An inner proof has at most 911 rounds <sup>[Lean](../lean/Aggregate/Inner/Statement/Game.lean)</sup>, each with error at most $`2^{-218}`$ (`Aggregate.InnerProof.rounds`, with [the table of reasons](../proofs/aggregate-rounds.md)) <sup>[Lean](../lean/Aggregate/Inner/Main.lean)</sup>.

## 12. Pinned values

A verifier takes `vk` as the constant below and does not form it. The order in which `vk` hashes its data is that of `names` and `for_version` in [the circuit crate](../code/aggregate/circuits/src/lattice/inner/system.rs). A verifier pins tables 8 to 13 by a system's key, and the three small files (`Kw` for each half and `clear_at`) by their SHA-256 digests. The files are `kw0-{nu}.dat`, `kw1-{nu}.dat` and `clear-at-{nu}.dat`, for nu = 8, 10 and 12, in [the vectors](../code/aggregate/vectors/data/two-layer), in little-endian words.

```text
nu = 8
  vk        17b26cfd5798ae11 b74ff390b4580816 8dc379845d861b93 548d180900fa10c9 0e31417b72db5085 29147f2b6828a201 c7e9786fa8683d00
  Kw, half 0 d36beb3036a28209a16876d0ea5fe915cad91aa60051c12b733ea4c37d99dae0
  Kw, half 1 cbf3e9e9af6653901174c6e423139532447e8731cceee19e2c9a802f97da03b1
  clear_at   ca47803393b11c216342a63df298cde3bcca58a7d35d26f4370c568e8b5f2859
nu = 10
  vk        1fdd4c8d4c8b5603 959fd5da5575ce94 13afb988aaa6fa74 edccf0c164859eef 8b19b0a4e023dddf d2c14845ec0cdadb 86ae4d3748988b5f
  Kw, half 0 cc390f65e156bb7801106d879c5755f2958ae04b57a80ae3af13e271138cd8b5
  Kw, half 1 a9f69169e84579baf816e7f59e7ec82469f64ae643a9efbe292f8ca69915866b
  clear_at   f3570c26f9f7e03c5c6d7582e0d22cff707a517aa7797986b0910a2f6002ebde
nu = 12
  vk        e7ee83c3d685b470 8705986d89b8ff63 efc0ed0563ceeecd 38ade15569d7f17e 3587257df7162f1b 33b424deeecdea21 e02edef31593da01
  Kw, half 0 e51c31db0bc4fe90bc26a437b110197015e02245eaa3a93b874d2fe199848728
  Kw, half 1 bfc3645480e1681a113c399fda2977fff7a3806b735240e6935480330cef445c
  clear_at   e6c3e470e6416081ffd3965d0224b0cbd666bad9337397a5ade2cf9a582b4d95
```
