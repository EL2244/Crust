# Flat Moraine: specification

*Flat Moraine* is one proof that a set of ML-DSA-65 signatures verify, and it contains no inner proof. Its half form shows a weaker relation (section 3). The verifier has the keys at hand, or, in the registered form, a 64-byte identifier. The flat forms reuse three parts of [the inner proof](aggregate-inner-proof.md): its round forms (section 1), its plane block (section 2) and its Boolean half (section 8). This specification is confined to the places where the flat forms depart from that proof. Conventions and the framing of hashes are those of [the shared tools](aggregate-proof-system.md).

## 1. Forms, classes and system bytes

| Form | What the proof shows | Verifier holds | Category 1 (142 bits a round) | Category 3 (203 bits) |
|-|-|-|-|-|
| *whole, with a digest* | each slot holds a signature that $`\mathsf{Vf}^-`$ accepts on its key and message (section 4), and the signatures' digits sum to a shown digest | the keys | `198, 200, 202`; `218` unrounded (one more for the small parameter sets) | `134, 136, 138`; `170` unrounded |
| *whole, no digest* | the first part alone | the keys | `230, 232, 234` (one more for the small parameter sets) | none |
| *half, with a digest* | each slot holds $`(\mathbf{z}, \mathbf{r})`$ with $`\mathbf{A}\mathbf{z} - 2^{13} c \mathbf{t}_1 - 523{,}776 \mathbf{w}_1 = \mathbf{r}`$, both short, for a $`\mathbf{w}_1`$ that travels | the keys | none | `150, 152, 154`; `186` unrounded |
| *registered* | the whole form on keys that a tree opens; one message | an identifier | `140, 142, ..., 148`; `172, ..., 180` unrounded | `214, ..., 222`; `246, ..., 254` unrounded |

`s >= 1` is the count of signers, and `nk` is the count of keys. Of the $`2^n`$ slots of a class, `s'` are in use. A *rounded* digest takes up `es` slots beyond those of the signers (`es = 10`, or 17 at $`n = 14`$): `s' = s + es`. In every other case `s' = s`.
- *Whole and half, with a digest:* the digest is rounded, with $`n`$ the least of 6, 8 and 10 for which `s + 10 <= 2^n`; for `s` from 1,015 to 1,024 it is unrounded, with $`n = 10`$.
- *No digest:* $`n`$ is the least of 6, 8 and 10 for which `s <= 2^n`.
- *Registered:* $`n`$ is the least of 6, 8, 10, 12 and 14 for which `nk <= 2^n`, and the digest is rounded if `s + es <= 2^n`.

The caller chooses the form, the category and the parameter set, and the counts then fix the class. Objects do not carry their system byte, which enters the heads of `st` and of the rounds and nowhere else. Byte 218 is used twice, under different labels.

The whole forms at category 1 follow [section 7](#7-the-whole-forms-at-category-1). With 683 of 1,024 signers, the mean sizes are 212 kB (registered, category 1), 232 kB (whole, category 3) and 356 kB (registered, category 3) <sup>measured: [registered](../benchmarks/designs/agg-flat-registered.md), [whole](../benchmarks/designs/agg-flat-digest.md)</sup>.

## 2. Fields and hashes

| | Category 1 | Category 3 |
|-|-|-|
| $`\mathbb{E}`$, words `ED` | $`\mathbb{K}[Y]/(Y^3+Y+1)`$, 3 (registered form); section 7 for the whole forms | $`\mathbb{E}_4`$, 4 |
| `F`, of degree `DF`; words of `ReadF`; words of `ChalF` | $`\mathbb{F}_q[X]/(X^6-7)`$; 3; 6 | $`\mathbb{F}_q[X]/(X^9-2)`$; 5; 9 |
| `F'`, $`p = 2^{41} - 1{,}318{,}911`$; words of `ReadF'`, `ChalF'` | $`\mathbb{F}_p[X]/(X^4-3)`$; 4 | $`\mathbb{F}_p[X]/(X^5-2)`$; 5 |
| digest words `HW` | 4 | 6 |

The registered form works over category 3's `F` and `F'` in both categories. `ReadF` and `ChalF` are those of [the inner proof, section 1](aggregate-inner-proof.md#1-parameters-and-round-forms), for one prime: `ChalF` draws one word for each coordinate and takes `(lo + 8191 hi) mod q` from its half-words' limbs. In reads and in draws alike, a coordinate of `F'` is one word modulo `p`. Over `F` and `F'`, `eq(u, v) = prod (1 - u - v + 2 u v)` and `sel~(x) = sum_(j<s) eq(x, j)`.

The steps of FIPS 204 keep their own hashes, and $`H`$ is SHAKE256. Each call of the table below is SHA-512, framed as in [the scheme, section 3](moraine-two-layer.md#3-hash-functions). Rows, nodes, rounds and `st` take their heads and bodies from [the shared tools, section 3](aggregate-proof-system.md#3-the-outer-hash), with digests of `HW` words, so the head of a node counts `2 HW`. The body of `st` is the *known words* of message 0, those before the salt. In these rounds `ReadK` and `ChalW` take one word, `ReadE` and `ChalE` take `ED` words, `ReadList(n)` takes `ED n` words, limb-major, and `ReadRoot` takes `HW`. `Boundary` does nothing. `Dense(h; row, pos, c)` is the inner proof's form, with `claim = c` at its start, and `Bottom` goes on from the claim that `Dense` leaves.

| Call | Label | Key | Head; body |
|-|-|-|-|
| row and node; round; `st` | `aggregate/flat-203-tree`, `-round`, `-key` at category 3; `aggregate/flat-142-tree`, `-round`, `-key` for the registered form at category 1; `aggregate/outer-tree`, `-round`, `-key` in section 7 | `st`; `st`; none | as in the shared tools |
| `kd` | `aggregate/flat-keys` | the name | u64 count of words; the keys in index order |
| matrix, block `j` | `aggregate/flat-pair` | none | u32 `j`, u32 1; a key's address |
| name | `aggregate/flat-name` | none | u64 count of words; $`tr`$ of each key in index order |
| rows and nodes of tree 0 (registered) | `aggregate/flat-142-list`, `aggregate/flat-203-list` | the name | as in the shared tools |
| identifier (registered) | `aggregate/flat-id` | none | u64 count of words; the header |

`kd`, the name and the identifier are 8 words each. Tree 1 is the slot oracle, and tree `16 + l` is level `l` of the opening. The registered form adds tree 0 (keys) and tree 2 (C2).

*Nonces.* `GRIND(0)` reads and draws nothing. For `g > 0`, `GRIND(g)` reads and absorbs one proof word, draws one word and requires its `g` low bits to be zero. That word is used up, and later draws read on after it.

*The matrix* of a key is its ring pair `(a, b)` for the digest. Take the first 5,474 words of its stream. Each pair of words, low word first, gives three draws: bits 0 to 40, 41 to 81 and 82 to 122. Keep the draws below `p`. The first 4,096 kept draws are `a[0..4096]`, and the next 4,096 are `b`. If fewer than 8,192 draws are kept, the matrix is *short*.

## 3. Interface and refusals

Each call tests its refusals in the order written.
- `Hold(keys)` takes `nk` keys in index order. KeyLength(i): `i` is the least index whose key is not 1,952 bytes. Unsupported: `nk` outside 1 to 1,024, tables other than the pinned ones, whose lists have the SHA-256 of [section 11](#11-known-answers), or a key whose ExpandA reads more than 1,024 draws of 3 bytes for one entry. It keeps `kd` and each key's $`tr`$, $`\mathbf{t}_1`$, $`\hat{\mathbf{A}}`$ and matrix. A key's *address* is the first 8 bytes of $`tr`$.
- `Verify(form, held, messages, object)` takes one string $`M'`$ for all indices or one for each index, of any length, reads those of set indices alone and returns the bitmap. Length: the bytes are not whole words, are shorter than the bitmap, or set a bit from `nk` on. Unsupported: `s` is 0, or a list of messages has another length than `nk`. Address (with a digest): two set indices have one address, or a set index has a short matrix. Proof: all else, among it an object that ends inside `w1` or `ct`, a read past the end, a word left and (half form) a `c_j` past its limit.
- `Aggregate(form, keys, held, messages, votes)` takes the keys that `Hold` read and pairs (index, signature). Unsupported as above, keys that differ from those of `Hold` in count or at a set index, or an index that is not above the one before or not below `nk`. Address as above. Signature(j): the vote of rank `j` among the pairs, which section 4's $`\mathsf{Vf}^-`$ (whole form) or Verify_internal (half form) refuses. Attempts: `Verify` refuses each of four objects, made in turn with the salt `(i, 0, 0, 0)`, or in section 7 with the prover's counter `i`, for `i` = 0 to 3.
- The registered form's `Derive` and `Verify` are in section 8. Its `Aggregate` takes the keys, the tree 0 and header that `Derive` built on them, one $`M'`$ and the votes. It refuses as the call above does, with Unsupported also for an $`M'`$ over 207 bytes and for keys that differ from those of `Derive` in count or at a set index, and with Signature(j) by the $`\mathsf{Vf}^-`$ of [the scheme, section 4](moraine-two-layer.md#4-messages-and-the-verification-predicate), which has two cuts on SampleInBall.

Acceptance in the half form does not show that a signature exists. Its relation bounds $`\mathbf{r}`$ and does not count hints, so it also holds for attempts that FIPS 204 refuses. An attempt of the signing loop that needs more than 55 hints passes the half form, and stock verifiers refuse it <sup>[measured](../code/experiments/attacks-moraine/tests/flat.rs)</sup>. The half form's unforgeability rests on the lattice problem under ML-DSA, with SHAKE256 as a random oracle. It does not rest on ML-DSA's unforgeability used as a black box. [Section 10, item 8](#10-what-the-caller-must-ensure) gives the assumption and when it holds.

## 4. What the slots and the object hold

*Slots.* There are no spare slots: slot `j < s` serves the set index of rank `j`. In the registered form a slot is [the inner proof's slot](aggregate-inner-proof.md#2-slots) for one prime, with its tables `T` and `Kc`, its meaning and its two cuts on SampleInBall. All `2^13` words are committed, and `T` reads none of words 7,040 to 7,167.

In the whole form, words 0 to 7 of block 63 (slot words 8,176 to 8,183) hold $`\mu_j = H(tr \Vert M', 64)`$ in place of $`tr`$. `Kc` stays, and `T` changes in unit 2 alone: its input `l < 8` (row `c = 1`, `idx = 64 + l`) reads word `8,176 + l`, bit by bit, in place of word `6,496 + l`. The 27 message positions are the constant 0, so the selector of long messages is 0, unit 1 gives bytes 136 to 263 of SampleInBall's stream, and unit 0 reaches no accepted value. The circuit must mean what the inner circuit means from $`\mu`$ on. So here $`\mathsf{Vf}^-`$ takes $`\mu`$ as given and cuts SampleInBall at 264 bytes, whatever the length of $`M'`$.

In the half form, the slot is the plane block alone (2^10 words). Bit `4 ul + d` of word `16 b + uh` of the plane block is plane `d + 4 b` of coefficient `ul + 16 uh`.

*Ring parts.* Each segment `m` has planes with integer weights `Wt`, and a weight `ws_m` in `F`. With $`\Omega^\ast`$ (`Om*`) and `A_m` from section 5, step 4:

| Form | Segment | Planes and `Wt` | `ws_m` |
|-|-|-|-|
| all | `z_m + 524,091`, `m < 5` | `20 m + e`: `2^e` for `e < 19`, 523,895 at `e = 19` | `A_m` |
| whole | $`c`$ | 250: 1; 251: `q - 1` | `A_5` |
| whole | `y_k = 32 w_k - 1 mod q`, `k < 6` | the link's factors of segment `7 + k` ([inner proof, section 5](aggregate-inner-proof.md#5-the-ring-check)), where not 0 | $`-\Omega^\ast X^k / 32`$ |
| registered | the whole form's, and the nibbles of $`tr`$ | `252 + d`: `2^d` for `d < 4` | $`-\Omega^\ast X^6`$ |
| half | `r_k + 523,777`, `k < 6` | `100 + 20 k + e`: `2^e`, and 523,267 at `e = 19` | $`-\Omega^\ast X^k`$ |

*The relation.* The witness is the table of slot words. In each slot `j < s` the words meet the circuit (whole and registered forms), block 63 holds $`\mu_j`$ (whole) or the $`tr`$ of the slot's key (registered), and the segments meet the six ring rows of that key. With a digest, the digits of all slots, and the error digits if the digest is rounded, also meet the two sums below.

*Digest places.* For `t < 100`, place `t` is plane `t`. The whole form adds places 100 to 107, which are planes `122 + 24 k` (`k < 6`), 250 and 251. Place `t` belongs to digit `g = floor(t / 7)` with weight `2^(t mod 7)`. `d_j[16 u + g]` is the weighted sum of digit `g`'s bits at slot `j` and coefficient `u`.

*The digest.* $`(Y_1, Y_2) = \sum_{j \lt s} (a_j d_j, b_j d_j)`$ in $`\mathbb{F}_p[Z]/(Z^{4096}+1)`$, where `(a_j, b_j)` is the matrix of slot `j`'s key. An honest digest has `c_h = floor(Y_h / 2^o_h)`, with `(o_1, o_2) = (19, 33)` if rounded and `(0, 0)` if not. If the digest is rounded, *error digit* `f = g' + 16 k` (`g' < 16`, `k < 8`) is digit `f mod 14` of slot `s + floor(f / 14)`. Its half `h_f` is 1 for `k < 3` and 2 otherwise, and its weight `wt_f` is 1, `2^7`, 4,000, 1, `2^7`, `2^14`, `2^21`, 65,523,616 for `k = 0` to 7. At each `u`, the weighted error digits that share `h` and `g'` sum to `Y_h[16 u + g'] - 2^o_h c_h[16 u + g']` modulo `p`, which for an honest digest is the dropped part. The relation allows such a sum up to 127 times the sum of these digits' weights: 524,383 for `h = 1` and 8,589,934,687 for `h = 2`. The range of the noise below counts these bounds, or, at $`n = 12`$ and 14, those of [the appendix's section 1](moraine-flat-registered.md#1-sizes-digest-and-header).

*Decoding*, which only a reduction runs. It draws a short secret `sv` and programs `b = a sv + ev` at each address, plus $`\Lambda = \lfloor p/128 \rfloor`$ at one of them. Then `2^o_2 c_2 - sv 2^o_1 c_1` is $`\Lambda`$ times that key's `d_j`, plus noise in a known range. The decoder subtracts the least value of the range, reduces modulo $`p`$ and divides by $`\Lambda`$. One $`\Lambda`$ serves all classes. A digit is at most 127, and digit 15 at most 7; in the half form, digit 14 is at most 3 and digit 15 is empty. At $`n = 14`$ each digit is at most 15. Over `sv` and `ev`, the range is narrower than $`\Lambda`$ but for a chance of $`2^{-276}`$, or three times that in the registered form ([the proof, section 9](../proofs/aggregate.md)). In the whole forms the 108 places give $`\mathbf{z}`$, $`\mathbf{h}`$ and $`c`$, and $`\tilde{c}`$ is computed again as in [Unpack](extractable-digest.md#3-signatures-as-digits).

*The object* is words. It begins with the bitmap (`ceil(nk / 64)` words; bit `b` of word `i` is index `64 i + b`). In the half form, `w1_0..w1_(s-1)` follow, 768 bytes of w1Encode each. Then comes `ct`, one integer of 4,096 fields of `k1 + k2` bits, where `k_h = 41 - o_h` and field `v` is `c1[v] + 2^k1 c2[v]`, with `c1[v]` and `c2[v]` each read modulo `p`. Last comes the proof, which begins with a salt of 4 words and the slot oracle's root. The form with no digest has no `ct`.

## 5. The verifier

*Message 0* is `nk`, the bitmap, `s`, `kd` and `mu_0..mu_(s-1)`; in the half form, `c~_j` and `w1_j` for each `j` in turn; then `ct`, the salt and the root. In the half form the verifier computes `c~_j = H(mu_j || w1_j, 48)` and `c_j = SampleInBall(c~_j)`, and refuses Proof if that reads more than 1,032 bytes. Put `r = 2 + n/2`, `jr = r - 4`, `hb = n - jr`, `w = hb + 6`, `ne = 16 ceil(s' / 2^jr)` and `lj = 13` (whole) or 10 (half). For `j = jl + 2^jr jh`, coefficient `ul + 16 uh` lies in row `uh + 16 jl` and entry `ul + 16 jh`. `brv8` and `brv13` reverse 8 and 13 bits.

```text
 1  absorb message 0; p1s = n ChalE; p1w = lj ChalE
 2  v1 = ReadE; GRIND(g2); tf = n ChalF, tf_0 first; rho = 8 ChalF; rho' = ChalF'
    cl = 0; cl' = sum_(v<4096) rho'^v (2^o1 c1[v] + X 2^o2 c2[v])              # cl' = 0 with no digest
 3  rounds on slot bits n-1 to 0, bits 7 to 0 of u, then bits 3 to 0 of g (the last four in F' alone):
       read 2 ReadF then 2 ReadF', draw ChalF then ChalF'
       at a slot bit F's pair is (m1, m2) and m0 = cl - tf_b (m1 + m2); every other pair is (m0, m2) and m1 = claim - 2 m0 - m2
       a claim becomes m0 + m1 ch + m2 ch^2 at its challenge ch
    points: xs, xu in F; ys, yu, yg in F', bit b's challenge at coordinate b
 4  zeta_i = 1753^(2 brv8(i) + 1) mod q; Om(i) = eq(rho, i) prod_(b<8) (1 - xu_b + xu_b zeta_i^(2^b)); Om* = sum_(i<256) Om(i)
    A_m = sum_(j<s) eq(xs, j) sum_(k<6) X^k sum_i Om(i) Ahat_j[k][m][i] for m < 5; A_5 the same with -NTT(2^13 t1_j[k])[i]
    J = sel~(xs) sum_(k<6) X^k
    Pub = -Om* J / 32 (whole), or A_5 cx + Om* (523,777 J - 523,776 wx) (half), where cx and wx sum eq(xs, j) eq(xu, u)
          times c_j[u], and times sum_k X^k w1_j[k][u], over j < s and u < 256
 5  y' = (yg[0..4], yu); Om'(0) = prod_(b<12) (1 - y'_b + y'_b rho'^(2^b)); Om'(t + 1) = rho' Om'(t) - (rho'^4096 + 1) eq(y', 4095 - t)
    U = prod_(b<8) (1 - yu_b + yu_b rho'^(2^(b+4))); Er = sum_(f<128) eq(ys, s + floor(f/14)) eq(yg, f mod 14) wt_f X^(h_f - 1) rho'^(f mod 16)
    (Er = 0 if unrounded)
    S = sum_(j<s) eq(ys, j) sum_(t<4096) Om'(t) (a_j[t] + X b_j[t]) - U Er
 6  for y < 2^r: V_y = 14 ReadK (10 at category 1 with a digest, 6 with none), as integers
    Vq_y has coordinates V_y[t] mod q (t < DF); Vp_y has V_y[DF + t] mod p
    require cl = sum_y eq((xu[4..8], xs[0..jr]), y) Vq_y - 524,091 sel~(xs) sum_(m<5) A_m + Pub
    require cl' = S sum_y eq((yu[4..8], ys[0..jr]), y) Vp_y
    GRIND(g6); eta = 14 ChalE (as many as V_y has words); tau = r ChalE
 7  leaves: G_m(x) = prod_(t<DF) eta_t^f[t], f = ws_m eq((xu[0..4], xs[jr..n]), x) read as integers in [0, q);
    G'_g(x) = prod_t eta_(DF+t)^f[t], f = eq(yg, g) eq((yu[0..4], ys[jr..n]), x) in [0, p)
    at index d + 4 x + 2^(hb+6) b, plane d + 4 b gives H1 = G_m(x)^Wt and H2 = G'_g(x)^(its place's weight),
    each 1 where the plane has no such part, and for x >= ne
 8  Dense(w + 4; tau, (), sum_y eq(tau, y) prod_t eta_t^V_y[t]); then Bottom(w; its output) with leaves H = H1 H2;
    data[jh + 2^hb b][y] is word 16 b + uh of the plane block of slot j
    link 0: slot point (row'[4..r], word'[0..hb]), word point (row'[0..4], word'[hb..w]), bit point bit', value value'
 9  table claim: Bottom's (rb, tp, rt, dv); for each of the w + 4 coordinates dn_k = 1 + tp_k + rt_k, refuse a zero one;
    tp'_k = tp_k rt_k / dn_k; claim = dv / prod dn_k; EqR_4 over tp' (rising); x_0..x_3 = 4 ReadE;
    require prod_b (1 + rb_b x_b) = claim; nu = 2 ChalE; claim = sum_b eq(nu, b) x_b; pt = nu || the EqR points
    pt_i = EqR_2(pt_i) for i = 0 to w + 5; require claim = H1~(pt) H2~(pt)
10  whole form: cs = n ChalE; cw = 4 ChalE; link 1 has slot point cs, base 8,176, 4 word coordinates, weight eq(cw, i) X^b on bit b
    of word i, and value sum_(j<s) eq(cs, j) sum_(i<8) eq(cw, i) mu_j[i]; run the Boolean half with links 0 and 1
11  run the opening (section 6); require that no word is left
```

*The Boolean half* is [the inner proof's section 8](aggregate-inner-proof.md#8-the-boolean-half) over `E`, on `n` slot coordinates and with `sel = sum_(j<s) eq(zo, j)`. It starts by absorbing, for each link, its base, its count of word coordinates, its value and its slot point: (7168, 10) for link 0 and (8176, 4) for link 1. The carried claims are the links and then the sample `v1` at `(p1s, p1w)`, so `ub` and `mv` each have one entry more than `lw`, and `a_5` weighs the last `mv`. With `word = prod_(k<6) (1 + ps_k (1 + X^(2^k)))`:

```text
known = lw_0 eq(pj[10..13], 7) eq(link 0's word point, pj[0..10]) eq(link 0's bit point, ps)
        + word (lw_1 eq(pj[4..13], 511) eq(cw, pj[0..4]) + a_5 eq(p1w, pj))          # no lw_1 in the registered form
Mv    = 0 (whole), or sel times the value at zc of the one row words(M') (registered)
last: lb = ChalE; require (1 + lb) Tv + lb e0 Kv = (1 + lb) T~(zc; pj, ps) + lb e0 Kc~(zc)
```

The last line is the test on `T` and `Kc`, which every form with a Boolean half makes natively. Without this test `Tv` is free and any message passes. With the test dropped, an object made from public keys alone passes for all 64 keys of a list in the five forms with a Boolean half, and for all 1,024 keys in the form with no digest. With the test in place, the same object is refused <sup>[measured](../code/experiments/attacks-moraine/variants/flat-tables-1.out)</sup>. One claim leaves: slot point `zo`, word point `pj`, bit weights `eq(ps, .)`, value `v`. The half form runs no Boolean half, and two claims leave: first the sample, with bit weights `X^b`, then link 0, with bit weights `eq(bit', .)`.

*Step 9's end, natively.* Write `Wt = 2^e o` with `o` odd. Then `H1~(pt) = 1 + sum_pi eq((pt[0..2], pt[hb+6..w+6]), pi) frob^e(sum_(x<ne) eq(sqrt^e(pt[2..hb+6]), x) (G_m(x)^o + 1))`, summed over the planes `pi` of a segment, and `H2~` has the same form with `G'_g`.

## 6. The opening

The opening serves category 3 and the registered form. `lo`, `kw`, `nc`, rates, queries, folds and `pow_l` are in section 9 or the appendix's section 4, and C2 has `m1` row variables.
- *Columns.* Write slot `j = j0 + 2^lo j1` and word `i = i0 + 2^(lj - kw) i1`, with `j0 < 2^lo` and `i1 < 2^kw`. The word lies in row `j0 + 2^lo i0` of column `i1 + 2^kw j1`, so there are `m0 = lo + lj - kw` row variables and `n - lo + kw` column variables. Tree 1 lists, rising, the columns with `i1 < nc` and `j1 < ceil(s' / 2^lo)`. All other columns are zero. Row `x` holds `Enc` of each listed column at `x`.
- *Claims.* A claim at slot point `sp` and word point `wp` has row point `(sp[0..lo], wp[0..lj - kw])` and column point `(wp[lj - kw..lj], sp[lo..n])`, over all columns, listed or not.
- `Rounds(k)` is `k` `Plain` rounds on `h`, highest variable first, returned lowest first.

```text
Group(claims):          # claim i has a row point, a column point, bit weights wb_i and a value
 1  u = ChalE; h = sum_(i>=0) u^i value_i
 2  one claim: (pr, pc) are its points; sl = ReadList(64); require sum_b wb_0(b) sl_b = h
    more: pr = Rounds(row variables); pc = Rounds(column variables); pb = Rounds(6); sl = ReadList(64)
          require sl~(pb) sum_i u^i eq(row point_i, pr) eq(column point_i, pc) wb_i~(pb) = h
 3  ch_0, ch_1 = 2 ChalE; xi_0 = 1, xi_(i+1) = xi_i frob^i(ch_(i div 32)); h = sum_(i<64) xi_i sum_z X^z frob^i(sl_z)
 4  cp = Rounds(column variables); keep h, cp and RS(p) = sum_(i<64) xi_i eq(frob^i(pr || pc), p || cp)

Open:
 1  Group(tree 1's claims) gives h; size = m0; sets = (tree 1)
    registered: Group(C2's claims) gives h_2; be = ChalE; h += be h_2; size = m0 + 1; sets = (tree 1, tree 2)
 2  for each boundary l = 0, 1, ...:
      not last: root = ReadRoot; zd = ChalE; vd = ReadE.   last: G = ReadList(2^size)
      GRIND(pow_l); t = the sum of the sets' queries; iw = ceil(t / 2) ChalW; gq = ChalE
      query q < t, counted on across the sets, in a set with a row variables:
          x_q = (iw[q mod |iw|] >> 32 floor(q / |iw|)) mod 2^(a + rate)
      for each set in turn: take by Hint the rows of its distinct positions, rising, then its siblings; require its root
      y_q = sum_k eq(cw, k) row[k] over the listed k, with cw = the group's cp, or the challenges of the last fold
      h += sum_q gq^(t + 1 - q) y_q + gq vd                                                    # no vd at the last boundary
      k = fold_l, or size at the last boundary; p[size - k..size] = Rounds(k); size -= k
      sets = (level l: tree 16 + l under root, size row variables, its rate and queries)
 3  b_1 = b_2 = 1, or in the registered form b_1 = 1 + p_m0 and b_2 = p_m0 prod_(m1 <= b < m0) (1 + p_b)
    w = b_1 RS_1(p[0..m0]) + be b_2 RS_2(p[0..m1])                                             # the second term in the registered form alone
        + sum over queries of gq^(t + 1 - q) prod_(b<a) (1 + p_b + p_b cm(x_q >> b)), times b_1 or b_2 for trees 1 and 2
        + sum over boundaries but the last of gq prod_(b<size) (1 + p_b + p_b zd^(2^(size - 1 - b))), size before the fold
 4  require b_1 != 0, each p_b != 0, G~(p) != 0 and w G~(p) = h, with G~ on the last boundary's coordinates
```

Siblings come one height at a time from the rows up, by rising index, for the nodes that the known ones leave open. Repeated positions share one row, and each counts. Rows of trees 1 and 2 are words of $`\mathbb{K}`$. A row of level `l` is `2^fold_l` elements in turn, `ED` words each. In the registered form the table after the join holds tree 1's part at indices below `2^m0`, C2's part at the `2^m1` indices from `2^m0` on, and zeros above. So a row of level 0 lists only its first `2^(fold_0 - 1) + 2^(m1 + fold_0 - m0 - 1)` elements.

## 7. The whole forms at category 1

At category 1 the two whole forms draw their coins from $`\mathbb{E}_2`$ and use the labels, transcript, nonces, ring switch and opening of [the outer proof](aggregate-proof-system.md), with its numbers of trees. So its calls take `aggregate/outer-key`, `-round` and `-tree`. No two systems under these labels share a system byte, and that byte, in the head of `st`, separates them. The object has no salt, and there is no sample `v1`. Slots, ring parts, digest, `F`, `F'` and steps 3 to 5 and 7 are those above. With no digest, all parts in `F'` drop: `rho'`, `ReadF'`, `ChalF'`, the rounds on `g`, step 5 and the second test. An element of $`\mathbb{E}_2`$ stands for its image under `emb`, and all arithmetic is in $`\mathbb{E}_4`$. `Read` and `Chal` take two words, `Read4` and `Chal4` four. Only the link's bases and products lie outside $`\mathbb{E}_2`$. A claim on them is first mapped by `lam_m` for a fresh coin `m`, which halves the messages of its rounds.

*Rounds.* `Plain`, `Poly_d`, `EqR_d`, `EqDiff` and `End2` are the inner proof's forms with `Read` and `Chal`. In steps 7 to 10 below, `Nonce(16)` precedes the first `Chal` after read words, unless a nonce is written there. After message 0 the transcript absorbs only proof words and nonces.

*The commitment.* Put `mu = n + 13` and `lo = n - 6`. Word `i` of slot `j0 + 2^lo j1` (`j0 < 2^lo`) is entry `j0 + 2^lo i + 2^(lo+13) j1` of the table `W`. Level 0 folds 6 variables, so column `j1` holds `2^lo` slots, and the columns from `ceil(s' / 2^lo)` on are zero and not sent.

```text
 1  known = kd || nk || bitmap || s || mu_0..mu_(s-1) || ct; compute st from known
    take the nonce block and require its bits from NB on to be zero; absorb known
    absorb one proof word (the prover's counter); root = ReadRoot
 2  pts = Points; hv = Halves
 3  Nonce(8); tf = n ChalF.  Nonce(8); rho = 8 ChalF; rho' = ChalF' (with a digest); cl and cl' as in section 5, step 2
 4  section 5, step 3, with Nonce(6) before the draws of each round that has an F part; then steps 4 and 5
 5  read the rows V_y and make the two tests of step 6
 6  Nonce(18); eta = 6 Chal4 (10 with a digest); tau = r Chal; claim = sum_y eq(tau, y) prod_t eta_t^V_y[t]
 7  Dense(w + 4; tau, ()). Each layer of arity A:
       m = Chal; claim = lam_m(claim); EqR_A over the coordinates in Dense's order; v_0..v_(A-1) = A Read4; y = log2 A Chal
       require lam_m(prod v_j) = claim; claim = sum_j eq(y, j) v_j
 8  Bottom(w): m = Chal; claim = lam_m(claim + 1); step 1's rounds; dv = Read4; mv = Read; require lam_m(dv mv) = claim
       steps 3 to 6 over E_2 give link 0 and the table claim
 9  m = Chal; dn_k, tp'_k as in section 5, step 9; claim = lam_m(dv / prod dn_k); EqR_4 over tp' (rising); x_0..x_3 = 4 Read4
    require lam_m(prod_b (1 + rb_b x_b)) = claim; nu = 2 Chal; claim = sum_b eq(nu, b) x_b; pt = nu || the EqR points
    no digest: require claim = H1~(pt)
    digest:    m = Chal; claim = lam_m(claim); pt_i = EqR_2(pt_i) for i = 0 to w + 5; require lam_m(H1~(pt) H2~(pt)) = claim
10  Nonce(18); cs = n Chal; cw = 4 Chal; link 1 as in section 5, step 10
    the Boolean half over E_2, with E_2's generator U for Y in zk, no link absorbed, links 0 and 1 alone carried (ub, mv and lw of length 2; a_5 is drawn and unused),
    Nonce(19) before ro, Nonce(21) before z, and the test on T and Kc; it ends in (zo, pj, ps) and v
11  sl = ReadList(64); require sum_z eq(ps, z) sl_z = v; Pow(6); delta = 6 Chal
    rp = zo[0..lo] || pj || zo[lo..n]
    Open(sum_(i<64) eq(delta, i) sum_z X^z frob^i(sl_z), w0, root, pts, hv), w0(y) = sum_(i<64) eq(delta, i) eq(frob^i(rp), y)
12  require that all nonces were taken and no proof word is left
```

A map's coin `m` is drawn in the round of the draws before it. The object is the bitmap, `ct` and the proof.

| `n` | bytes: rounded, unrounded, no digest (fast; small is one more) | `r` | levels `(k, rate, gq, t)`, fast | small |
|-|-|-|-|-|
| 6 | 198, none, 230 | 5 | (6,7,20,35) (4,11,85,22) | (6,10,470,24) (4,12,86,20) |
| 8 | 200, none, 232 | 6 | (6,7,148,35) (4,10,145,25) (3,12,272,21) | (6,8,470,30) (4,12,86,20) (4,15,214,16) |
| 10 | 202, 218, 234 | 7; 6 at byte 235 | (6,7,88,34) (5,11,85,22) (4,15,150,16) | (6,8,279,30) (4,12,86,20) (5,16,150,15) |

`NB` (fast, small) at `n` = 6, 8 and 10 is 6,163, 6,167; 6,789, 6,822; 7,598, 7,598 with a digest, and 5,806, 5,810; 6,411, 6,444; 7,199, 7,220 with none.

With no digest, the mean sizes at 43 of 64, 171 of 256 and 683 of 1,024 signers are 71.2, 88.8 and 101.4 kB (fast) and 64.5, 81.9 and 93.7 kB (small). With a digest they are 92.1, 108.9 and 123.2 kB (fast) and 84.5, 101.9 and 118.3 kB (small) <sup>[computed](../code/calc/aggregate/flat-small.py)</sup>. Each round errs with at most $`2^{-142}`$ <sup>[proof](../proofs/aggregate-rounds.md#11-the-flat-proof-at-category-1)</sup>.

## 8. The registered form

*Derive(keys)* refuses KeyLength(i) as `Hold` does, and Unsupported for `nk` outside 1 to 16,384, tables other than the pinned ones, or a key whose ExpandA reads more than 1,024 draws of 3 bytes for one entry. It sets `n` to the least of 6, 8, 10, 12 and 14 for which `nk <= 2^n`, and builds tree 0.
- *Rows.* Index `i < 2^n` has 37 rows modulo `q`: `R[5 k + m] = Ahat[k][m]`, `R[30 + k] = -NTT(2^13 t1[k])` and `R[36] = NTT(TR)`, where `TR[u]` is nibble `u` of $`tr`$ (low nibble first) for `u < 128` and 0 above. An index from `nk` on, or an index with a short matrix, is *absent*: for it `TR[u] = 16` for `u < 128`, and its other rows are zero, as are `a` and `b`.
- *Columns.* At `x^(l + 64 i)`, column `4 c + h` has `R[c][64 h + l]`, and columns `148 + h`, `212 + h` (`h < 64`) have `a[64 h + l]`, `b[64 h + l]` modulo `p`.
- *Points.* Position `8,192 k + y` (`k < 1,023`) has the points `10^(k + 1,023 brv13(y)) mod q` and `3^(k + brv13(y) (p - 1)/8,192) mod p`.
- *Tree 0* has depth 23 and takes the name as its key. A row is an integer of 136 words: 148 fields of 23 bits (the columns below 148, modulo `q`), then 128 fields of 41 bits (modulo `p`), then zeros. At `k = 1,023` all words are zero.
- *Header.* The *label* of an index is the least index with its address, and `fl = 1` if some label is not its own index. `cb` is the word `nk + 2^32 fl`, the name (8 words), the root `rg` and, if `fl = 1`, an integer of `ceil(n nk / 64)` words that holds the label of index `i` at bit `n i`. The identifier is the call on the words of `cb`.

*Verify(id, cb, M', object)* refuses Header for a `cb` of another shape or identifier, Unsupported for an $`M'`$ over 207 bytes, then as section 3, with Address only for two set indices that have one label. Message 0 is `nk`, the bitmap, `s`, the name, `rg`, `words(M')`, `ct`, the salt and the root. Steps 1 to 3 are those of section 5, with the digest of the appendix's section 1, which differs from that of section 4 at $`n = 12`$ and 14. The verifier holds no key, so the prover sends the sums over keys (step 4), and a second commitment C2, with queries to tree 0, proves them (steps 5 to 9). C2 also carries the link's rows as records, and one product tree on four sides ties these records to the plane blocks (steps 10 to 12). The Boolean half, with its test on `T` and `Kc`, and the opening of both commitments end the check (step 13). [The appendix](moraine-flat-registered.md) gives these steps in full.

## 9. Parameter sets at category 3

Category 3 grinds `g2 = 11` and `g6 = 12`. The registered form grinds `g2 = 0` at category 1 and `g2 = 11` at category 3.

The table gives the whole and half forms at category 3. Levels are (fold, rate, queries), and `pow_l` runs from boundary 0.

| Form, `n` | `lo, kw, nc` | rate, queries | levels | `pow_l` |
|-|-|-|-|-|
| whole, 6 | 0, 0, 1 | 8, 46 | (4, 10, 37) | 20, 19 |
| whole, 8 | 2, 0, 1 | 7, 52 | (4, 9, 41) (3, 12, 31) | 22, 19, 18 |
| whole, 10 | 3, 0, 1 | 7, 52 | (4, 11, 33) (4, 14, 26) | 22, 22, 22 |
| half, 6 | 2, 3, 7 | 12, 31 | none | 18 |
| half, 8 | 5, 3, 7 | 10, 37 | (4, 12, 31) | 19, 18 |
| half, 10 | 6, 3, 7 | 9, 41 | (4, 13, 28) | 19, 22 |

Each round meets its target: the least lines are 203.08 (whole) and 203.04 (half) <sup>[computed](../proofs/aggregate-rounds.md#13-the-flat-forms-with-scalar-folds)</sup>.

## 10. What the caller must ensure

1. The caller forms each $`M'`$ as FIPS 204 does, with a context that names the application, on a message that names chain, epoch and round. No call tests the form of $`M'`$. Where an object stands for a quorum of one list and a key may serve several lists or thresholds (other weights make another list), $`M'`$ also holds 64 bytes of SHAKE256 on a label, the group and term of item 9, the threshold and the list's keys with their weights in the order of the list (positive integers, as is the threshold, with a total weight under $`2^{64}`$), in a one-to-one code. They stand at one fixed place: right after the context in the pure form, and first in the body that is hashed in the pre-hashed form. There the digest is 64 bytes long, and each signer and the caller of `Verify` hash the body themselves. The keys sign nothing else under that context, in either form, in any application and from their birth on. One code serves the context, and no two applications share it. With or without the list's 64 bytes, a signature on $`M'`$ counts as a vote wherever and whenever it was given. Each signer forms them from the list and threshold for which it approves. The caller of `Verify` forms them from its own list and threshold, or takes them with the threshold and the weights from the source of the identifier. For progress, signers, aggregator and verifier take one form of the message and one pre-hash, and the last two one category and parameter set. Identifier, hash, threshold and weights belong to one list and are looked up together, in a record that names the application where a source serves several. [Table B of the proofs](../proofs/aggregate-flat-forms.md#5-inputs) lists these steps with their tests. Without them a vote given for one list counts in each, and a hash that is cut short lets an attacker find two lists with one text. On the form with no digest and on the registered form, fourteen plays with one rule dropped give a certificate with no approval, and a hash of 5 bytes gives two lists one text in $`2^{20.9}`$ hashes <sup>measured: [plays](../code/experiments/attacks-moraine/tests/callers.rs), [runs](../code/experiments/attacks-moraine/variants/callers-duties.out), [hashes](../code/calc/variants/moraine_quorum_inputs.py)</sup>.
2. `Hold` and `Derive` accept equal keys, equal addresses and [blank](definitions.md#blank-keys) keys, which the caller refuses. A party that lists a copy of another's key and casts any vote beside that key's makes `Aggregate` refuse Address in all five forms with a digest, on bytes of zeros and on the copied vote <sup>[measured](../code/experiments/attacks-moraine/tests/flat.rs)</sup>. So the intake of keys refuses a taken address, with the rules on records and repeats of [the scheme, section 11](moraine-two-layer.md#11-what-the-caller-must-ensure), item 3, and an aggregator checks each vote before it calls `Aggregate`. An owner keeps a current key for each intake, and a refusal replaces it for that intake alone. Since a taken address is refused, a copy that is listed first keeps the owner out <sup>[computed](../code/calc/variants/moraine_callers_inputs.py)</sup>, unless intake asks each key to sign the names of its owner and of this intake, in a single one-to-one code, the same at each intake that the key enters, and under a context that serves nothing else from the key's birth.
3. Indices are tied to keys, and not to parties. If a list holds a key twice, an aggregator can credit a signature to either index, in all six forms, and in the form with no digest to both. So a caller that counts a quorum refuses a list that repeats a key or, at unit weights, counts each key once. The weight of a bitmap shows a quorum for one message only if all set indices have this one string $`M'`$: eight indices pass with four votes on each of two messages <sup>[measured](../code/experiments/attacks-moraine/tests/flat.rs)</sup>.
4. The source of an identifier has run `Derive` on the intended list, and the caller picks the identifier by its own rule (item 9), never by the word of the sender. The names of parties and the weights that a caller reads for indices, and its threshold, belong to this list and are looked up together with the identifier. A false identifier passes keys of the attacker, and names, weights or a threshold from another record credit an honest name or pass one corrupt key <sup>measured: [plays](../code/experiments/attacks-moraine/tests/callers.rs), [runs](../code/experiments/attacks-moraine/variants/callers-duties.out)</sup>. A value of `kd` or a name is no identifier: a table of the attacker's keys under the true name passes a caller that trusts the name, and is refused under the identifier <sup>measured: [play](../code/experiments/attacks-moraine/plays/callers_name.rs), [run](../code/experiments/attacks-moraine/variants/callers-name.out)</sup>.
5. One set of parameters and tables serves each form, category and byte in every build, since no message names `T` or `Kc`. `Hold` and `Derive` test the tables against [section 11](#11-known-answers). A verifier of the registered form runs neither call, so its build, or whatever loads its tables, makes this test before the first check.
6. An honest key does nothing but sign, and only a party's own call of `Verify` counts: the verdict of an aggregator that checks under its own list credits honest names <sup>measured: [plays](../code/experiments/attacks-moraine/tests/callers.rs), [runs](../code/experiments/attacks-moraine/variants/callers-duties.out)</sup>.
7. The bytes of an object are not unique: a prover can prove again, and in the forms of section 7 anyone can replace the last nonce at small cost: 11,644 to 20,256 trials on the four forms of section 7 <sup>[measured](../code/experiments/attacks-aggregates/tests/flat.rs)</sup>. A second proof is played on the whole and half forms at category 3 <sup>[measured](../code/experiments/attacks-aggregates/tests/second_proof.rs)</sup>. The caller names a certificate by its list (the keys or the identifier), its bitmap and the messages of its set indices, and never by its bytes.
8. The half form rests on MLWE and SelfTargetMSIS only if its keys serve no form that puts SHAKE in a circuit. Where they do, it rests on relaxed unforgeability for the real SHAKE, an assumption of its own.
9. Items 10 to 13 of [the scheme, section 11](moraine-two-layer.md#11-what-the-caller-must-ensure) bind the callers of all flat forms, with `Hold` and `Derive` in place of Register. These calls take any 1,952 bytes as a key, so the caller refuses a blank key, and an index whose key needs no secret counts as corrupt (item 10). Stored lists, records and lines of intake are read under one chained head, and a failed read stops the step (item 11): with no test, a line filled with bytes 0 or 255 gives a vote under an honest name on the forms with and without a digest and on the registered form, at category 1 <sup>measured: [test](../code/experiments/attacks-moraine/tests/filled_line.rs), [output](../code/experiments/attacks-moraine/variants/callers-stores.out)</sup>. An intake whose store is lost, or may be old or copied, takes a new name (item 12). Neither a held list nor an identifier expires, so a list that stands for a quorum has a group and a term, and the caller of `Verify` serves no term under its floor (item 13).

## 11. Known answers

`K(x)` and the order of bytes are as in [the scheme's answers](moraine-two-layer.md#12-known-answers).
- The list `K(0), K(1)` has a `kd` that begins `bcfe4e1b6666c2f0` and a name that begins `972ba7219aea8b5c`. With this name, `fl = 0` and four zero words as a stand-in for `rg`, the identifier begins `7acc3796b6c64200`.
- At the address `119c7cbe3b3b489f` the matrix stream begins `27f6bfc4cfd1cce9`, `a[0] = 1,991,870,772,775` and `b[0] = 319,143,277,627`.
- `T` has 363,715 entries in both circuits, of which 512 move, and `Kc` has 33,690. All entries are 1. The registered form's `T` and `Kc` are tables 8 and 9 of any term list of the two-layer form, so [a system's key](aggregate-proof-system.md#10-parameters) pins them, and section 4's move gives the whole form's `T`.
- List the ones of the whole form's `T` as `row + 2^20 b + 2^26 j` and those of `Kc` as `row`, where `row = b' + 64 c + 128 idx`, each list rising and after its count, in little-endian words. SHA-256 of the two lists is `1c27669c87f3d6fbeac17696167feaf535400dc636db42966f593a1209a8ab52`. SHA-512 of the two table files begins `6d928f60972e967a` (`T`) and `9eb42bcd78197bfe` (`Kc`). Each file is a decision diagram in little-endian u32 words: the count of levels; for each level, from the lowest, its coordinate and its count of nodes; the top node; then two children for each node, with 0 and 1 the constants. `T` has the coordinates row (20 bits), word (13) and bit (6) ([reader](../code/aggregate/flat-reference/src/tables.rs)).
- Let the seed of key `i` be the first 32 bytes of SHAKE256 on `harness/seed`, eight zero bytes and `vectors/flat/key/i` in turn (`i` in decimal). The list of 12 such keys of [the published vectors](../code/aggregate/flat-verify-registered/vectors/registered-12.txt), whose last key repeats the first and whose indices from 12 on are absent, has an identifier at category 1 that begins `efa8af9cd934e46a`.
