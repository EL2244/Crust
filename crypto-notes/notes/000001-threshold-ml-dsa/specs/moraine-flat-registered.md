# Flat Moraine on registered keys: the steps after the ring rounds

With this file, [the registered form](moraine-flat.md#8-the-registered-form) of flat Moraine is complete. The file sets down the checks on the header, the records that carry the ring rows, the product trees over the leaves and the tree of powers, and does so in the notation of [the flat forms](moraine-flat.md#5-the-verifier). Steps 1 to 3 are taken over from the flat forms and use the digest of section 1. `Om`, `Om*`, `J`, `Pub`, `Om'`, `U` and `Er` are computed as in steps 4 and 5 of those forms. In `Er`, `f < 16 nt |wl|`, and `wl` and `fr` are as in section 1. The parameter sets are in section 4.

## 1. Sizes, digest and header

`r` and `top` are listed with the parameter sets in section 4, and `jr = n - 2`, `hb = 2`, `w = 8`, `ne = 16 ceil(s' / 2^jr) <= 64`, `e = n + 6 - r` and `hx = e - 4`. Coefficient `ul + 16 uh` of slot `jl + 2^jr jh` lies in row `y0 = uh + 16 jl < 2^(n+2)` and entry `x = ul + 16 jh < 64`. Steps 9 to 11 index rows by `y < 2^r`.

*The digest* is made of `nt` ciphertexts whose digits have `bd` bits each, so a digit is at most `2^bd - 1`. Every class is decoded with the $`\Lambda`$ of the flat forms.

| `n` | `nt`; `bd` | `(o1, o2)` if rounded | error weights `wl`: half 1; half 2 | `fr`; `es` |
|-|-|-|-|-|
| 6, 8, 10 | 1; 7 | 19, 33 | 1, 2^7, 4,000; 1, 2^7, 2^14, 2^21, 65,523,616 | 14; 10 |
| 12 | 1; 7 | 17, 30 | 1, 2^7, 904; 1, 2^7, 2^14, 2^21, 6,340,996 | 14; 10 |
| 14 | 2; 4 | 19, 32 | 1, 2^4, 2^8, 2^12, 30,584; 2^(4 i) for i = 0 to 7 | 25; 17 |

Place `t < 108` is place `t` of the flat whole form; its digit is `floor(t / bd)` and its weight `2^(t mod bd)`. There are `16 nt` digits, and digit `g + 16 ci` belongs to ciphertext `ci`. For ciphertext `ci`, `(Y1[ci], Y2[ci]) = sum_(j<s) (a_j d_j[ci], b_j d_j[ci])`. An honest `ct` holds `c_h[ci] = floor(Y_h[ci] / 2^o_h)` in 4,096 `nt` fields of `k1 + k2` bits, field `v + 4,096 ci` being `c1[ci][v] + 2^k1 c2[ci][v]`. In a rounded digest the error digits are `f = g' + 16 k`, with `g' < 16` and `k < nt |wl|`. Error digit `f` belongs to ciphertext `floor(k / |wl|)` and has weight `wl[k mod |wl|]`; its half is 1 for the first part of `wl` and 2 for the second; and it is digit `f mod fr` of slot `s + floor(f / fr)`. At each coefficient `u`, the weighted error digits that share `ci`, `h` and `g'` sum to `Y_h[ci][16 u + g'] - 2^o_h c_h[ci][16 u + g']` modulo `p`. The relation allows such a sum up to `2^bd - 1` times the sum of that half's weights in `wl`, and the range of the decoder's noise counts this bound (`ρ` and `ρ'` in [the tail bound](../lean/Aggregate/Statement/Tail.lean)). In step 2, `cl' = sum_(ci<nt) X^(2 ci) sum_v rho'^v (2^o1 c1[ci][v] + X 2^o2 c2[ci][v])`. At `nt = 2`, step 3 binds five digit bits, `Om'` reads `y' = (yg[0..4], yu)`, and `Er` sums `eq(ys, s + floor(f/fr)) eq(yg, f mod fr) wt_f X^(h_f - 1 + 2 ci_f) rho'^(f mod 16)`.

*The header* `cb` is refused as Header unless its first word is `nk + 2^32 fl` with `nk` in 1 to 16,384 and `fl` in {0, 1}, its length is `72 + 8 HW` bytes plus, at `fl = 1`, the words of the labels, and the identifier call on its words gives the identifier. Verify checks nothing else in `cb`. Two set indices with one label give Address.

## 2. Records

For row `y0`, the true value `V_y0[t]` (`t < 14`) is the integer sum, over the planes of row `y0` and its entries `x < ne`, of bit times weight times exponent. For `t < 9` the weight is `Wt` and the exponent `f[t]` of `G_m(x)`; from 9 on they are the weight of the place and `f[t - 9]` of `G'_g(x)`. The *record* of row `y0` is an integer of 16 words with `md_t = q` for `t < 9` and `p` from 9 on, and fields `rm_t` (23 bits at bit `23 t` for `t < 9`, 41 bits at bit `207 + 41 (t - 9)`) and `qt_t` (35 bits at bit `448 + 35 t` for `t < 9`, 26 bits at bit `763 + 26 (t - 9)`). In an honest record, `rm_t = V_y0[t] mod md_t` and `qt_t = floor(V_y0[t] / md_t)`. `Rq_y0` in `F` has the coordinates `rm_t mod q`, and `Rp_y0` in `F'` has `rm_(9+t) mod p`.

## 3. Steps 4 to 13

```text
 4  A_0..A_6 = 7 ReadF; SK = ReadF'; phi_0..phi_6 = 7 separate ChalF; cr = sum_m phi_m A_m; cr' = SK
    S = xc SK - U Er, xc = 1 (nt = 1) or 1 - yg_4 + yg_4 X^2 (nt = 2)
    cv = cl + 524,091 sel~(xs) sum_(m<5) A_m - Pub' and cv' = cl', where Pub' is the whole form's Pub plus X^6 eq(xu, 0) A_6
    pq = (xu[4..8], xs[0..jr]); pp = (yu[4..8], ys[0..jr])
 5  six rounds on cr' bind bits 11 to 6 of the index of Om' (the first four in F' alone; the last two also run on cr,
    for bits 7 and 6 of the index of Om): points ph' (6) and ph (2);
    pairs (m0, m2), reads and draws as in step 3, no nonce; coordinate b of ph and ph' is the challenge of bit 6 + b
    fw[4 c + h] = u_c eq(ph, h): u_(5k+m) = phi_m X^k, u_(30+k) = phi_5 X^k, u_36 = phi_6
    fw'[h] = eq(ph', h); fw'[64 + h] = X fw'[h]
 6  C2: entry z < 2^(n+6) has 8 words. Words 0 to 6 are an integer with nine 23-bit fields (f[z] in F) and then five
    41-bit fields (f'[z] in F'): the coefficients at x^z of fo = sum_c fw[c] column c and fo' = sum_c fw'[c] column 148 + c.
    Word 7 of entry i + 16 y0 (i < 16) is word i of record y0. Word c of entry z lies in row z mod 2^m1 of column
    c + 8 floor(z / 2^m1). Tree 2 lists all columns. root2 = ReadRoot; p2 = n + 9 ChalE
 7  v2 = ReadE; GRIND(gr); wd = tq ChalW; ga = ChalF; ga' = ChalF'
    query i < tq: k = floor(wd_i / 2^13) mod 1,023, y = wd_i mod 2^13, position 8,192 k + y, points x_i (mod q), x'_i (mod p)
    open tree 0 to rg (rows, then siblings, as in the opening); leaf_i[c] is field c, read modulo q or p
    cr += sum_i ga^(i+1) sum_c fw[c] leaf_i[c] + ga^(tq+1) cv; cr' += sum_i ga'^(i+1) sum_c fw'[c] leaf_i[148 + c] + ga'^(tq+1) cv'
 8  n + 6 rounds on cr and cr' bind bits n + 5 to 0 of z, at xz and yz (pairs (m0, m2) as in step 3)
 9  for y < 2^r: Vc_y = 14 ReadK; then an integer of 5 2^r (top - 64) / 64 ReadK, whose field 5 y + t of top - 64 bits
    is bits 64 to top - 1 of Vc_y[9 + t]; Vq_y, Vp_y as in the flat step 6
    require cr = sum_y eq(xz[e..], y) Vq_y and cr' = sum_y eq(yz[e..], y) Vp_y
    GRIND(top - 49 at category 1, top - 52 at category 3); eta = 14 ChalE; tau = r ChalE
    be0 = Om~(xz[0..6], ph) sum_(j<s) eq(xs, j) eq(xz[6..], i_j) (i_j the set index of rank j) + sum_i ga^(i+1) prod_(b<n+6) (1 - xz_b + xz_b x_i^(2^b))
    be0' the same over F' with Om', yz, ph', ys, ga', x'_i
    be1 = ga^(tq+1) eq(pq, xz[4..n+6]) prod_(b<4) (1 - xz_b); be1' = ga'^(tq+1) S eq(pp, yz[4..n+6]) prod_(b<4) (1 - yz_b)
10  leaves: the tree has 2^r rows of 2^(hx+10) words; word j = loc + 2^8 xh + 2^(hx+8) sd (loc < 2^8, xh < 2^hx, side sd < 4);
    in row y put y0 = xh + 2^hx y; index b + 64 j of H1 and H2 is bit b of word j; data 0 and H = 1 where nothing is named
    side 0: loc = jh + 4 bk, y0 = uh + 16 jl; data = word 16 bk + uh of slot jl + 2^jr jh's plane block;
            H1, H2 as the flat step 7 at index b + 64 loc, for each xh, with the segment for tr and section 1's digits
    side 1 (loc = i + 16 c < 128, x = i + 16 xh): data = word c of C2's entry x + 2^e y;
            c < 7: bit b is field bit k = b + 64 c, and H1 is the field leaf at (be0 eq(xz[0..e], x), be0' eq(yz[0..e], x));
            c = 7: k = b + 64 i, field leaf at (be1 eq(xz[4..e], xh), be1' eq(yz[4..e], xh))
    side 2 (loc < 16): data = word 7 of C2's entry loc + 16 y0; bit k = b + 64 loc has H1 = eta_t^(2^a) if k is bit a of rm_t,
            eta_t^(md_t 2^a) if k is bit a of qt_t, else 1
    a field leaf at (fa, fa') for bit k = k(g, a) is Gb_g^(2^a) (bases of a place, below), and 1 for k >= 412
11  (row, pos, val) = Dense(hx; tau, (), sum_y eq(tau, y) prod_(t<14) eta_t^(Vc_y[t])); va = ReadE; sg = 2 ChalE
    Dense(12; row, pos || sg, (eq(sg, 0) + eq(sg, 2)) va + eq(sg, 1) val + eq(sg, 3)); Bottom(hx + 10; its output) with H = H1 H2
    V_L, V_K, V_P = 3 ReadE; ry = (word'[8..hx+8], row'); wsd = word'[hx+8..hx+10]
    require value' = eq(wsd, 0) V_L + eq(wsd, 1) (1 + word'_7) V_K + eq(wsd, 2) prod_(b=4 to 7) (1 + word'_b) V_P
    link 0: slot point (ry[4..n+2], word'[0..2]), word point (ry[0..4], word'[2..8]), bit point bit', value V_L
    V_K and V_P claim C2's bits at zp = (word'[0..4], ry), bit point bit', and wp = word'[4..7] (V_K) or (1, 1, 1) (V_P)
12  the table claim of Bottom, with the tree of powers:
    run the flat step 9 with hx + 10 for w, without its last require; pt has hx + 16 coordinates;
    px = pt[14..hx+14]; psd = pt[hx+14..hx+16]; A1, A2 = the flat H1~, H2~ at pt[0..14] over side 0 at one xh
    ya_0..ya_22 = 23 ReadE; Bs = sum_(a<23) frob^a(ya_a); Bv = sum_(k<1024) eq(pt[0..10], k) (L_k + 1), L_k side 2's leaf
    require that claim = H1~ H2~ with H2~ = 1 + eq(psd, 0) (A2 + 1) and
            H1~ = 1 + eq(psd, 0) (A1 + 1) + eq(psd, 1) (1 + pt_13) Bs + eq(psd, 2) prod_(b=10 to 13) (1 + pt_b) Bv
    lt = ChalE; claim = sum_(a<23) lt^a ya_a; e + 6 Plain rounds, lowest bit first, give (tx: e + 1, tg: 5); vb = ReadE
    require claim = Mw~(tx, tg) (vb + 1)                                              # Mw below
    (rowP, posP, valP) = Dense(6; tx, tg, vb); Bottom(7; rowP, posP, valP) on dataP with leaves Hp gives the bit claim (rowT, wordT, bitT, valueT)
    run the flat step 9 on this Bottom's table claim with w = 7 through the draw of nu; vT = sum_b eq(nu, b) x_b; ptT = nu || the EqR points
    require valueT = sum_(x, j, l) eq(rowT, x) eq(wordT, j) eq(bitT, l) bit_l(dataP[j][x]), computed from the exponents
    require vT = 1 + sum_(li<2^13) eq(ptT, li) (Hp(li) + 1)
13  the Boolean half of the flat forms' section 5: link 0 and the sample v1 carried (ub and mv of length 2, lw of length 1,
    a_5 on mv_1), Mv from words(M'), and the test on T and Kc
    the opening of their section 6: tree 1 with the Boolean half's claim; C2 (tree 2: its 2^(n+6) entries for slots, so n + 6 for n, lo = m1, lj = kw = 3,
    all columns listed) with three claims: v2 at (p2[0..n+6], p2[n+6..]) with bit weights X^b, then V_K, then V_P
    require that no word is left
```

*Bases of a place.* Steps 10 and 12 give each place 24 bases `g < 24`. Base `g < 9` serves coordinate `v = g` over `F`, with degree `dg = 9`, width `wg = 23` and offset `og = 0`. Base `g = 9 + 3 v + d` serves coordinate `v < 5` of `F'` and piece `d < 3`, with `(dg, wg, og) = (5, 41, 9)`. `zb_g(u)` is `eta_(og+u+v)` if `u + v < dg`, and `eta_(og+u+v-dg)^2` otherwise. The exponent `ex_g` of base `g` is `fa` (`g < 9`) or `2^(14 d) fa'`, its coordinates read as least residues, and `Gb_g = prod_(u<dg) zb_g(u)^(ex_g[u])`. `k(g, a) = 23 v + a` for `g = v`, `a < 23`, and `207 + 41 v + 14 d + a` for `g = 9 + 3 v + d`, `a < min(14, 41 - 14 d)`. Both fields have `X^dg = 2`, so `Gb_g` gives each `eta` an exponent congruent to a coordinate of `X^v ex_g`. This exponent is not reduced, and `top` leaves room for it. All sums below run over the pairs `(g, a)` at which `k(g, a)` is defined.

*The twist.* Index `i = x + 2^(e+1) g`, with `x < 2^(e+1)` and `g < 32`. `Gf_g(x)` and `Gr_g(x)` are `Gb_g` at a place of side 1. `vb` claims the table `Tb`, where `Tb(i)` is `Gf_g(x)` (`c < 7`) for `x < 2^e`, `Gr_g(x - 2^e)` (side 1, `c = 7`) for `2^e <= x < 2^e + 2^hx`, and 1 elsewhere and for `g >= 24`. With `pkf = (pt[0..6], pt[10..13])`, `pvf = (pt[6..10], px)`, `pkr = pt[0..10]`, `pvr = px` and `cR = pt_10 pt_11 pt_12`:

```text
Mw~(tx, tg) = sum_(a<23) lt^a sum_(g<24) eq(tg, g) [ (1 + tx_e) eq(sqrt^a(pkf), k(g, a)) eq(sqrt^a(pvf), tx[0..e])
              + tx_e prod_(b=hx to e-1) (1 + tx_b) sqrt^a(cR) eq(sqrt^a(pkr), k(g, a)) eq(sqrt^a(pvr), tx[0..hx]) ]
```

*The tree of powers.* For `cj < 4`, `g < 32` and `x < 2^(e+1)`, `dataP[cj + 4 g][x]` is word `cj` of `sum_(u<dg) ex_g[u] 2^(wg u)`: at C2's place `x < 2^e` with the exponents of side 1's words `c < 7`, and at the record place `x - 2^e < 2^hx` with those of word 7. It is zero elsewhere. For `g < 24`, `u < dg` and `ax < wg`, `Hp(64 (cj + 4 g) + l) = zb_g(u)^(2^ax)` where `64 cj + l = wg u + ax`, and `Hp` is 1 elsewhere.

*An honest prover* sends `A_0..A_5` as the flat step 4 computes them, `A_6 = sum_(j<s) eq(xs, j) sum_i Om(i) R[36][i]` on row 36 of index `i_j`, with no power of `X`, and, as `SK`, the sum over keys in the flat step 5's `S`. It sends `ya_a = Yf_a + sqrt^a(cR) Yr_a`, with `Yf_a = sum_(g<24) eq(sqrt^a(pkf), k(g, a)) sum_(x<2^e) eq(sqrt^a(pvf), x) (Gf_g(x) + 1)` and `Yr_a` the same with `pkr`, `pvr` and `Gr_g`.

## 4. Parameter sets

Each triple in the levels column is (fold, rate, queries), and `pow_l` runs from boundary 0. C1, the slot oracle (tree 1), has `lo`, rate and `t0` queries; C2 has `m1`, rate and `t1`.

| `n`, category 1 | `r; e; top` | `tq, gr` | C1 | C2 | levels | `pow_l` |
|-|-|-|-|-|-|-|
| 6 | 4; 8; 68 | 11, 22 | 0, 7, 35 | 11, 9, 27 | (4, 9, 27) (3, 12, 21) | 21, 21, 17 |
| 8 | 5; 9; 70 | 14, 17 | 2, 6, 40 | 13, 8, 30 | (4, 9, 27) (4, 12, 21) | 23, 21, 17 |
| 10 | 6; 10; 70 | 17, 24 | 4, 6, 40 | 15, 9, 27 | (4, 9, 27) (4, 12, 20) (3, 14, 18) | 23, 21, 23, 17 |
| 12 | 7; 11; 71 | 24, 23 | 6, 6, 39 | 17, 7, 34 | (5, 8, 30) (4, 12, 20) (4, 14, 17) | 26, 23, 23, 24 |
| 14 | 9; 11; 71 | 39, 26 | 7, 6, 39 | 18, 7, 34 | (5, 9, 26) (4, 12, 20) (4, 15, 16) | 26, 26, 23, 24 |

| `n`, category 3 | `r; e; top` | `tq, gr` | C1 | C2 | levels | `pow_l` |
|-|-|-|-|-|-|-|
| 6 | 4; 8; 68 | 17, 17 | 0, 7, 53 | 10, 10, 37 | (5, 10, 37) | 19, 19 |
| 8 | 5; 9; 70 | 21, 15 | 2, 6, 61 | 13, 8, 46 | (4, 8, 46) (4, 12, 31) | 21, 20, 18 |
| 10 | 6; 10; 70 | 26, 22 | 3, 7, 52 | 14, 8, 46 | (5, 10, 37) (4, 13, 28) | 22, 19, 22 |
| 12 | 7; 11; 71 | 36, 24 | 6, 5, 72 | 16, 8, 45 | (5, 8, 45) (4, 12, 30) (3, 15, 24) | 24, 24, 24, 24 |
| 14 | 9; 11; 71 | 60, 24 | 8, 5, 72 | 18, 7, 52 | (5, 8, 45) (4, 11, 33) (4, 15, 24) | 24, 24, 23, 24 |

Tree 1 has `lj = 13`, `kw = 0` and `nc = 1`. Step 2 grinds 0 bits at category 1 and 11 at category 3, and step 3 grinds none. The least line is 142.06 at category 1 and 203.03 at category 3 <sup>[computed](../proofs/aggregate-rounds.md#13-the-flat-forms-with-scalar-folds)</sup>.
