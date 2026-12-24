# The outer proof and the shared tools: specification

This specification starts by fixing the fields, the two hash framings and the codes shared by the inner and outer proofs. The rest of it specifies the outer proof, with its constraint system, its verifier round by round, the fold of claims and the parameters. Statements are built as described in [the scheme](moraine-two-layer.md), and the round errors are proved in [the round errors](../proofs/aggregate-rounds.md).

Conventions. In ranges and slices `a..b` is half-open; "a to b" is inclusive. In a list such as `h_1..h_n`, both ends are members. Addition in a binary field is XOR. `eq(a, b) = prod_i (1 + a_i + b_i)` when `a` and `b` are points, and if `j` is an integer, `eq(a, j)` pairs `a_i` with bit `i` of `j`. A table `f` with `2^n` entries has the extension `f~(a) = sum_j eq(a, j) f_j`. Points list their lowest coordinate first, `a || b` is concatenation, and in a run of draws coordinate 0 is filled first. "Require" refuses when its test fails. Reading past the end of a proof causes a refusal.

## 1. Fields

| Field | Definition | Words | Use |
|-|-|-|-|
| $`\mathbb{K}`$ | $`\mathrm{GF}(2)[X]/(X^{64}+X^4+X^3+X+1)`$ | 1 | committed words; bit `i` is the coefficient of $`X^i`$ |
| $`\mathbb{E}_2`$ | $`\mathbb{K}[U]/(U^2+XU+1)`$ | 2 | challenges of the outer proof |
| $`\mathbb{E}_4`$ | $`\mathbb{K}[Y]/(Y^4+Y^3+(X+1)Y+1)`$ | 4 | challenges of the inner proof and the fold; matrix entries |

An element is its limbs in $`\mathbb{K}`$, lowest first. `frob` is squaring in the whole field.

*From* $`\mathbb{E}_4`$ *to* $`\mathbb{E}_2`$. In hexadecimal limbs, the constants are `u = (8e599c5a232d87bc, 2adec2f6fb57d3df, aab608238858a420, c034656ab987bbf2)` in $`\mathbb{E}_4`$, and `a = (18ef95c0b8a653e4, 800000000000000d)`, `b = (c5c2c5b07b6f896c, c034656ab987bbf2)` in $`\mathbb{E}_2`$. The map `emb(z_0 + z_1 U) = z_0 + z_1 u` embeds $`\mathbb{E}_2`$ in $`\mathbb{E}_4`$, and `Y^2 = emb(a) Y + emb(b)`. For `e` with limbs `e_0..e_3` and `rho` in $`\mathbb{E}_2`$, the function

```text
lam_rho(e) = (e_0 + e_2 b + e_3 a b) + rho (e_1 + e_2 a + e_3 (b + a^2))
```

is $`\mathbb{E}_2`$-linear: `lam_rho(emb(z) e) = z lam_rho(e)`.

*Cantor basis.* With `cb_63 = 0x9dc338f8399031b4`, the recurrence `cb_(i-1) = cb_i^2 + cb_i` descends to `cb_0 = 1`. `cm(x)` is the sum of `cb_i` over the bits `i` set in the integer `x`, so `cm(x >> 1) = cm(x)^2 + cm(x)`.

## 2. The inner hash

`p12` is Keccak-<i>p</i>&#91;1600, 12&#93; (rounds 12 to 23 of Keccak-<i>f</i>) on 25 lanes, where lane `x + 5 y` is `A[x][y]`. In an initial state, lanes 0 to 16 are zero, lanes 17 to 22 are the salt words `sg_0..sg_5`, lane 23 is `tag + 2^16 dom + 2^40 len` (with `tag < 2^16`, `dom < 2^24` and `len < 2^24`), and lane 24 is `sg_6`. The salt is zero for keys of systems. The low five bits of `sg_5` are zero, since a transcript counts its buffers there.

```text
Call(s, ws):  lanes 0..|ws| = ws; lanes |ws|..17 = 0; return p12(s)         # |ws| <= 16; lanes 17 to 24 are kept
Hash(ws, dom, tag):  s = initial state (len = |ws|)
    for i in 0..max(1, ceil(|ws| / 16)): s = Call(s, ws[16 i .. 16 i + 16])
    return lanes 0..7
HashCounted(ws, dom, tag):  the same on (|ws|) || ws, from the initial state with len = 0
```

The length alone fixes the sequence of calls, so no padding is needed. A transcript frames no lengths either: they are carried by each verifier's fixed schedule. A transcript keeps `cv`, up to 16 pending words, the last input `inp`, a buffer `buf` of which `sq` words have been read, and a counter `j`.

```text
Init(tag):    cv = initial state (dom = 0x2c, len = 0); pending = []; no call made
Flush:        inp = cv with lanes 0..17 = pending then zeros; cv = buf = p12(inp); sq = j = 0; pending = []
Absorb(w):    if 16 words are pending: Flush.  Append w.
Boundary:     if a word is pending: Flush
Squeeze(n):   if a word is pending, or no call was made: Flush                # n <= 7
              else if sq + n > 7: require j < 31; j += 1; buf = p12(inp with j XORed into lane 22); sq = 0
              return buf[sq .. sq + n]; sq += n
ReadK:        absorb one proof word.       Hint(n): take n proof words, not absorbed
ReadE:        if pending + 4 > 16: Flush.  Absorb four proof words: an element of E_4
ReadList(n):  4 n proof words, limb-major (limb l of element i is word l n + i).
              Boundary; for each limb, absorb its n words 16 at a time, with a Flush after each run
ReadDigests(n): 7 n proof words.  Boundary; absorb two digests at a time, with a Flush after each pair
ChalE = Squeeze(4);  ChalW = Squeeze(1)
Grind(g):     nonce = ReadK; require Squeeze(1) mod 2^g = 0
```

## 3. The outer hash

Each call is SHA-512 in the framing of [the scheme, section 3](moraine-two-layer.md#3-hash-functions). Every proof has its own key `st`, so that work done ahead of time on trees or rounds applies to a single statement.

| Call | Label; key | Head | Body | Output |
|-|-|-|-|-|
| `st` | `aggregate/outer-key`; none | u32 count of words, u16 0, u8 system byte, u8 0 | `id`, a zero word, `stmt[1..]` | 8 words |
| row | `aggregate/outer-tree`; `st` | u32 index, u8 0, u8 tree, u16 count of words | the row's words | first 4 words |
| node | the same | u32 index, u8 height, u8 tree, u16 8 | left, right | first 4 words |
| round `i`, block `j` | `aggregate/outer-round`; `st` | u32 `m`, u16 `i`, u8 system byte, u8 0 | `cv` (8 words), `z` zero words, the `m` words of message `i`, u32 `j` | 8 words |

`z` is 3, 2 or 1 if `(9 + m) mod 16` is 14, 15 or 0, and 0 otherwise. This puts the message's last word and `j` together in the last block, so that a trial of a nonce costs one compression.

*Trees* are binary. Rows have height 0. A node's call holds its own height and its own index within that height. Level 0 of the opening is tree 1, and level `i > 0` is tree `15 + i`.

*Rounds.* `Absorb` appends words to the open message. The first draw after new words starts the next round. Round 0 takes `cv = 0`. Block 0 of a round becomes the next `cv`, and draws read the words of blocks 1, 2, ... in turn until a word is absorbed. `Read` absorbs two proof words as an element of $`\mathbb{E}_2`$, `Read4` absorbs four as an element of $`\mathbb{E}_4`$, `ReadList(n)` absorbs `2 n` words limb-major, and `ReadRoot` absorbs four words. `Chal` draws two words. `Hint(n)` takes `n` words and absorbs none.

*Nonces.* A nonce is a proof of work placed before a challenge, as in [ethSTARK](https://eprint.iacr.org/2021/582), section 3.11.3. A proof starts with a block of `ceil(NB / 64)` words, read as one integer and cut from bit 0 upward. `NB` is the sum of the widths that section 7 takes, so the block has 70 words for one inner proof and 77 for four. A grinding value is `g + 64 e` with `e < 8`, and `thr = (256, 234, 215, 197, 181, 165, 152, 139)`.

```text
Nonce(g + 64 e):  val = the next (g + 5 if e = 0, else g + 6) bits of the block
    Absorb(val); w = the next drawn word
    require w mod 2^g = 0 and (w >> g) mod 256 < thr_e      # passes with chance 2^-g thr_e / 256
Pow(deg) = Nonce(ceil(log2 deg) + 14)
```

## 4. The code

For a table `a` of `2^n` elements and a row `x < 2^(n + rate)`,

```text
Enc(a)(x) = sum_(j < 2^n) a_j prod_(bit i of j set) cm(x >> i)
```

Put `s_0(Z) = Z` and `s_(i+1) = s_i^2 + s_i`. The product for `j` is `bas_j(cm(x))`, where `bas_j` is the product of the `s_i` over the bits set in `j` and has degree `j`. So `Enc` is a Reed-Solomon code of rate `2^-rate` whose evaluation points form a subspace of $`\mathbb{K}`$ ([Lin, Chung and Han, 2014](https://arxiv.org/abs/1404.3458)). As a weight on `a`, row `x` extends to `prod_(i<n) (1 + p_i + p_i cm(x >> i))` at a point `p`.

## 5. The constraint system

The witness `W` has `2^mu` words. The last `cut` of them are zero and not committed, and `top = 2^mu - cut`. An *instance* is 64 words, and a *bank* is 64 instances. Column `c` of instance `u + 64 bk` has the *logical* address `c + 64 (u + 64 bk)` and the *physical* address `u + 64 (c + 64 bk)`. The commitment is in physical order. For a physical point, `logical(p) = p[6..12] || p[0..6] || p[12..mu]`. Banks `0..nb` hold *calls*, banks `nb..nb + na` hold *ANDs*, and the words after them are free. Four matrices `M_0..M_3` over $`\mathbb{E}_4`$ have `2^m` rows `x = xl + 16 xg + 32 xh` (`xl < 16`, `xg < 2`), and their columns are in logical order. `W` is a witness if:
1. `(M_0 W)_x (M_1 W)_x = (M_2 W)_x` for each row with `xg = 0`.
2. The same holds for the sums over the 16 rows with `xg = 1`, for each `xh`.
3. `(M_3 W)_x = 0` for each row.
4. Logical address `top - 2^sl + i` holds word `i` of the statement, and zero from its end to `2^sl`.
5. Each instance of a call bank is one `p12`. Input lanes 0 to 15 are columns 0 to 15, lane 16 is zero, and lane `l` from 17 to 24 is column `l - 1`. After six rounds lane `l` is column `24 + l`. After twelve, lanes `l < 7` are columns `49 + l` and lanes 17 to 24 are columns `39 + l`.
6. Each instance of an AND bank has column `16 + y` equal to column `y` AND column `8 + y`, for `y < 8`.

In the circuit that runs a verifier, the free words are the inner proof's words, `com`, paths, the bits of `s`, digest words, the fold's words and the value `Mv` of the message table, which leaves the circuit as a claim. Each word that no row reads and that items 4 to 6 leave open, such as an input lane of an unused call, is also free. Rows and items 4 to 6 fix every other word. Each call of `p12` is an instance whose input lanes are all tied: to absorbed words, to zero, to the capacity lanes of the state that it continues (for a further buffer of `Squeeze`, those of `inp`, with `j` XORed into lane 22), or to an initial state with the statement's salt words. Challenges and digests are output lanes. Constants are multiples of statement word 0. A bit taken from a word has a Boolean row, and the bits recompose that word under its mask. Each "require" becomes a row, and each inverse or square root is a hint whose value a row fixes. The matrices are generated by the [prover's code](../code/aggregate).

By `Aggregate.Built.fidelity`, for an aggregate under a registered list that passes the scheme's other tests, a witness for these matrices gives each returned pair an inner proof that covers it and that the inner verifier accepts, or else yields a collision of the inner hash or a false fold. The theorem takes as premises [three tests](../lean/Aggregate/Circuit/Statement/Fidelity/Instance.lean) on the term lists (table 0 holds the recorded circuit, the stack holds the fixed tables of the inner proof, and the circuit hashes only short inputs), which [a script](../lean/run/aggregate-kernel.sh) has the kernel run, distinct keys for the twelve systems, and a registration that runs `ExpandA` <sup>[Lean](../lean/Aggregate/Built/Main.lean)</sup>. The theorem does not run the three tests itself: the scripts in [lean/run](../lean/run) check them, as compiled code and in the kernel ([premises](../lean/BOUNDS.md#premises-that-a-program-tests)). The circuit reads [at most 264 bytes](moraine-two-layer.md#4-messages-and-the-verification-predicate) for `SampleInBall`, or 136 for a message of more than 71 bytes.

## 6. Tables

A system stacks sixteen *tables* of four matrices each. Table 0 is the circuit. Tables 8 to 13 are the six fixed tables of the inner proof. A point has `NV = MU + MR + 6` coordinates `(col: MU, row: MR, sel: 2, tab: 4)`, and

```text
Tab(P) = sum over entries (tab, sel, x, y, e) of eq(P.tab, tab) eq(P.sel, sel) eq(P.row, x) eq(P.col, y) e
```

*Term lists.* The entries come in repeated blocks. A *template* has `rb` (5 or 6) and entries `(sel, r < 2^rb, c < 64, e)`. A *term* `(tab, template, R0, sr, C0, sc, len, coef)` stands for the entry `coef e` of matrix `sel` at row `2^rb (R0 + sr i) + r` and column `64 (C0 + sc i) + c`, for each `i < len` and each entry of the template. So `Tab` takes one pass over the templates and one over the runs:

```text
TV[tp] = sum over entries of e eq(sel) eq(row[0..rb], r) eq(col[0..6], c)
Tab(P) = sum over terms of eq(P.tab, tab) coef TV[template] sum_(i<len) eq(row[rb..], R0 + sr i) eq(col[6..], C0 + sc i)
```

*Plain file form* (`MU <= 22`, `MR <= 21` in all systems). The file is the bytes `TRW1`, then minimal unsigned LEB128 integers: `MU, MR, 4`; for each of the 16 tables, its column bits, row bits and `rb`; a count and that many values of four limbs each (value 0 is the element 1, and value `i` the `i`-th listed); a count of templates, each with its `rb`, a count and entries `(2^12 sel + 2^6 r + c, value index)`; and a count of terms, each with its seven integers in the order above and a value index. A loader refuses a file whose first three integers are not its system's, a table with more than `MU` column bits or `MR` row bits, a template whose `rb` is not 5 or 6, an entry with `sel > 3` or `r >= 2^rb`, a template or value index that is not listed, bytes after the last term, and a term that names no listed table, has `len = 0`, or whose last row or column passes its table's bits. It also caps the repeats and entries that the terms stand for, at `2^23` together in the [reference verifier](../code/aggregate/reference).

The other tables are unused. Each has one entry, 1 at row 0 of `M_3` in the column of statement word 0, so that no witness exists there.

*The key* of a system enters the statement as a constant, so each proof names its tables and parameters. It is the unsalted `Hash(prefix || pieces, 0x20, 0)`, and it ties a term list to a system. A verifier that loads the list computes the key from it, or tests it against a digest that its build has tied to the key ([the scheme, section 11](moraine-two-layer.md#11-what-the-caller-must-ensure)).
- The prefix is the label `0x7d + 2^8 (nu + ht) + 2^16 nu + 2^24 + 2^48 (system byte)`; then `4, 7, MU, MR, 4`; then `1`, a count and the words `mu, 6, 0, nb, na, m - 5, sl, cut, 5, gm`, the count of levels, the four parameters of each level, `NV`, the count of statement words after the accumulator and `0`; then, for each table, its kind (2 for the circuit, 1 for tables 8 to 13, else 0) and eight words of layout. These are `(column bits, 3, 0, 0, 0, row bits - 5, 6, 0)` for tables 8 to 13, and the circuit's first eight words above for all others.
- For a list that passes the loader's tests, the key binds the entries and not their split into terms. The pieces are, for each table, the count of its *matrix words* and `Hash(run, 0x20, 0)` for each run of `2^16` of them. The matrix words list the entries (equal places summed, zeros dropped) in rising order of `(sel, x, y)`: the word `sel + 4 x + 2^32 vc + 2^35 y`, then the value. `vc` is 0 for the value 1, and 3, 4 or 5 for `Y`, `Y^2` or `Y^3` (no word follows these four); it is 1 for another element of $`\mathbb{K}`$ (one word follows), and 2 otherwise (four words follow).

## 7. The verifier

Put `lf = ceil(log2(nb + na))` and `fv = 7 + lf`.

```text
OuterVerify(system, id, stmt, proof):
 1  require stmt[0] = 1 and |stmt| <= 2^sl; compute st (section 3); take the nonce block; require its bits from NB on to be zero
    absorb id (8 words), a zero word (the circuit's table number), stmt[1..], then one proof word (the prover's counter); root = ReadRoot
 2  pts = Points; hv = Halves                                   # section 7.3
 3  (rp, s_0..s_63) = Keccak                                    # section 7.1
 4  Pow(m + 7); delta = 6 Chal; tau = m Chal; rho = Chal
    T_bits = sum_(i<64) eq(delta, i) sum_(z<64) X^z frob^i(s_z)
 5  claim = 0
    for k = m-1 down to 5:  ds, c2 = 2 Read; Pow(3); r = Chal; claim += r (r + 1) c2 + (r + tau_k) ds; rx_k = r
    for k = 4 down to 0:    c0, c2, c3 = 3 Read; Pow(4); r = Chal
                            claim = c0 + r (claim + c2 + c3) + r^2 c2 + r^3 c3; rx_k = r
    va, vb, vc = 3 Read4
    wl = (1 + tau_4)(1 + rx_4) eq(tau[0..4], rx[0..4]) + tau_4 rx_4
    require wl lam_rho(va vb + vc) = claim
 6  Nonce(gm); rs = 2 Chal; rh = Chal; ts = sl Chal; m1, m2 = 2 Chal
    T_rows = eq(rs, 0) lam_rh(va) + eq(rs, 1) lam_rh(vb) + eq(rs, 2) lam_rh(vc)
    claim = T_bits + m1 T_rows + m2 sum_i eq(ts, i) stmt[i]
 7  Open(claim, w0, root, pts, hv), where at the final point p, with y = logical(p):
       P = y || 0^(MU - mu) || rx || 0^(MR - m) || rs || 0^4
       w0(p) = sum_(i<64) eq(delta, i) eq(frob^i(rp), p) + m1 lam_rh(Tab(emb(P)))
               + m2 eq(ts, y[0..sl]) eq(y[sl..mu], (top - 2^sl) >> sl)
 8  require that no proof word is left
```

Step 3 reduces items 5 and 6 to 64 claims `s_z` on bit `z` of `W` at one point. Step 4 packs these into one claim on words by the ring switch of [Diamond and Posen, 2024](https://eprint.iacr.org/2024/504). Step 5 reduces items 1 and 2 to three matrix products at the row point. Step 6 batches these, item 3 (a fourth value, which is zero) and item 4 into one linear claim, which step 7 opens.

### 7.1 Keccak by layers

A *front row* is `(u, j, bk)`: instance `u` of bank `bk < 2^lf`, and half `j` of the twelve rounds. States have positions `(x < 5, y < 8, z < 64)`, with the lanes at `y < 5`. Indices `x` are read modulo 5 and `z` modulo 64. `RHO[l]` is the rotation of lane `l`, `pi(x + 5 y) = y + 5 ((2 x + 3 y) mod 5)`, and `RC(j, i)` is the constant of round `12 + 6 j + i` of Keccak-<i>f</i>. Each layer binds `z` (6 coordinates), then `y` (3), then the `fv` coordinates of the front row in the *round order* `u_3, u_4, u_5, j, bk_0, ..., bk_(lf-1), u_0, u_1, u_2`.

```text
Eq_n(o):  h_1..h_n = n Read; Pow(n); r = Chal; claim += o (h_1 + ... + h_n) + sum_i r^i h_i; return r
Cubic:    c0, c2, c3 = 3 Read; Pow(3); r = Chal; claim = c0 + r (claim + (r + 1)(c2 + (r + 1) c3)); return r
Close(w): B_0..B_4 = 5 Read; Pow(5); eta = Chal
          claim += sum_x w_x (B_x + B_(x+2) + B_(x+1) B_(x+2)) + sum_x eta^(x+1) B_x; return eta

Keccak:
  Pow(13 + fv); zeta = Chal; r0 = (9 + fv) Chal; claim = 0                               # top layer, round 5
  r_k = Eq_n(r0_k) for k < 9 + fv, with n = 3 on y, j and bk, and n = 2 on z and u
  rz = r[0..6]; pl_y = eq(r[6..9], y); rt = r[9..]; rj = its coordinate on j; CA = sum_(bk < nb) eq(rt on bk, bk)
  w_x = zeta^x (1 + rj (pl_2 + pl_3 + pl_4 + CA pl_4))                          for x < 2
  w_x = zeta^x (1 + rj (pl_1 + pl_2 + pl_3 + pl_4 + CA (pl_3 + pl_4)))          for x >= 2
  eta = Close(w)
  carry, with origin 5 and cw_l = w_x pl_y for l = x + 5 y < 25:
     (call, j = 0, column 24 + l, cw_l); (call, 1, column 49 + l, cw_l) for l < 7; (call, 1, column 39 + l, cw_l) for l >= 17
     for y < 8: (AND, 0, column y, (w_1 + w_4 + eta^2) pl_y), (AND, 0, column 8 + y, (w_0 + w_2 + eta^3) pl_y),
                (AND, 0, column 16 + y, w_0 pl_y)
     (call, j, constant RC(j, 5), w_0 pl_0) for j = 0, 1
  for i = 4 down to 0:
     g_(x+5y) = eta^(x+1) pl_y
     r_k = Cubic for k < 9; rz' = r[0..6]; pl'_y = eq(r[6..9], y); rt'_k = Eq_2(rt_k) for k < fv
     R(d) = sum_z eq(rz, z + d) eq(rz', z); ps = pl'_0 + ... + pl'_4
     w_x = sum_(y<5) [ pl'_y g_pi(l0) R(RHO[l0]) + ps g_pi(l1) R(RHO[l1]) + ps g_pi(l4) R(RHO[l4] + 1) ]
           with l0 = x + 5 y, l1 = (x + 1) + 5 y, l4 = (x + 4) + 5 y
     eta = Close(w); kf_i = pl'_0 R(0)
     carry (call, j, constant RC(j, i), w_0 pl'_0) with origin i, for j = 0, 1
     rz, pl, rt = rz', pl', rt'
  multiply each carried coefficient of origin i by kf_0 ... kf_(i-1)
  g_(x+5y) = eta^(x+1) pl_y; (ru, rj, rb) = rt's coordinates on u_0..u_5, j and bk; lz_z = eq(rz, z)
  # the linear check
  claim += sum over carried constants (call, j, word, coef) of
           eq(rj, j) (sum_(bk < nb) eq(rb, bk)) coef sum_z lz_z bit_z(word)
  for k < 6 + lf: c0, c2 = 2 Read; Pow(2); r_k = Chal; claim = c0 + r_k (claim + c2 + r_k c2)
  rc = r[0..6]; sb = r[6..]; s = ReadList(64)
  qb(kind, j) = eq(rj, j) sum over banks bk of that kind of eq(rb, bk) eq(sb, bk)
  Rs(d) = sum_z lz_(z + d) s_z; Ga_l = g_pi(l) Rs(RHO[l]); Gb_l = g_pi(l) Rs(RHO[l] + 1)
  Wt_l = Ga_l + sum_(y<5) (Ga_((x+1) + 5y) + Gb_((x+4) + 5y)), x = l mod 5
  V_l = qb(call, 0) eq(rc, input column of lane l; none for l = 16) + qb(call, 1) eq(rc, 24 + l)
  require sum_(l<25) V_l Wt_l + Rs(0) sum over carried columns of qb(kind, j) coef eq(rc, column) = claim
  return rp = ru || rc || sb || zeros to mu coordinates, and s
```

The top layer is a zerocheck of the last $`\chi`$ of each half against the committed outputs, masked to the lanes that are committed. An AND is treated as a $`\chi`$ on a row with two live lanes. `Close` batches the five lanes of a row into one claim on the state below, and each lower layer reduces that claim through one round. Words outside that state are carried down to the linear check.

### 7.2 Levels

Level `i` has parameters `(k_i, rate_i, gq_i, t_i)`. Put `n_(-1) = mu`, `n_i = n_(i-1) - k_i` and `depth_i = n_i + rate_i`. Level 0 commits `W`: column `j < top / 2^n_0` is `W[j 2^n_0 ..][.. 2^n_0]`, and row `x` is the words `Enc(column j)(x)`. Level `i > 0` commits a table of `2^n_(i-1)` elements of $`\mathbb{E}_2`$ as `2^k_i` columns in the same way, so a row is `2^k_i` elements in turn, each with its two limbs side by side.

### 7.3 The opening

It proves `claim = sum_y w0(y) W(y)`. A fold maps columns `j` and `j + 2^c` to `(1 + r) g_0 + (r + beta Z) g_1`, where `Z` is the code's variable. Each fold raises the degree by one, and the `k_i` coefficients above the table travel as `o`.

The recursion on interleaved codes follows [Novakovic and Angeris, 2025](https://eprint.iacr.org/2025/1187), and folding by sumcheck follows [Arnon et al., 2024](https://eprint.iacr.org/2024/1586). The fold is a variant of the affine combiner of [Chiesa et al., 2026](https://arxiv.org/abs/2611.15128). The samples follow Theorem 4.1 of [Ben-Sasson et al., 2019](https://arxiv.org/abs/1903.12243), taken several at a time as in [Bloemen and Garreta, 2026](https://eprint.iacr.org/2026/2930).

```text
Points:  (z_s, y_s) = 2 Chal for s < 5; require the five z_s distinct
Halves:  (b1_s, b2_s) = 2 Read for s < 5      # sum_t y_s^t g_(0,t)(z_s) and the same for g_1, over the pairs of columns
Over(f_0..f_n) = f_n sum_(j < k_i) o_j prod_(bit b of j set) f_b
Fold(x, row) = sum_j row_j prod_(b < k_i) (1 + cf_b if bit b of j is 0, else cf_b + bf_b cm(x))

Open(claim, w0, root, pts, hv):
  for each level i:
   1  merged = []
      for c = k_i - 1 down to 0:
         c0, c2, e0, e1 = 4 Read; Pow(4); r = Chal; beta = Chal; require r != 1
         claim = c0 + r (claim + c2 + r c2) + beta (e0 + r (e0 + e1)); cf_c = r; bf_c = beta
         for each (g, z, y) in merged: g = g (1 + r + r y^(2^c))
         V_s = (1 + r) b1_s + (r + beta z_s) b2_s for s < 5; old = pts
         if c > 0: pts = Points; hv = Halves; Pow(1); eta = 5 Chal
                   claim += sum_s eta_s V_s; append (eta_s, old_s) to merged
   2  not last: next = ReadRoot; o = k_i Read; pts = Points; hv = Halves
      last:     G = ReadList(2^n_i); o = k_i Read
   3  Nonce(gq_i); iw = ceil(t_i / 2) drawn words; ga = 5 Chal; not last: gb = t_i Chal
      x_h = (iw_(h mod |iw|) >> 32 floor(h / |iw|)) mod 2^depth_i for h < t_i
   4  claim += sum_s ga_s V_s; append (ga_s, old_s) to merged
      claim += sum over merged of g Over(s_0(z), ..., s_(n_i)(z))
   5  for each distinct x_h, rising: take its row by Hint, all rows before any sibling. At the last level a row comes without
      its first element, whose weight prod_b (1 + cf_b) is not zero as r != 1. It is set so that
      Fold(x, row) = Enc(G)(x) + Over(x), where Over(x) = Over(cm(x), cm(x >> 1), ..., cm(x >> n_i))
      hash the rows and climb: height by height, by rising index, pair two known siblings or take the other by Hint(4)
      require that the top equals root
   6  not last: claim += sum_h gb_h (Fold(x_h, its row) + Over(x_h)); root = next
  n_last times: c0, c2 = 2 Read; Pow(2); r = Chal; claim = c0 + r (claim + c2 + r c2)
  p = all challenges r, in reverse order of drawing
  w = w0(p) + sum over levels i of [ sum over merged of g prod_(b < n_i) (1 + p_b + p_b s_b(z))
                                   + (not last) sum_h gb_h prod_(b < n_i) (1 + p_b + p_b cm(x_h >> b)) ]
  require w sum_j eq(p[0..n_last], j) G_j = claim
```

At level 0 the words of a row are elements of $`\mathbb{K}`$, and columns past the cut are zero.

On the prover's side, with weights `wa`, `wb` on the parts of degree below `2^n_i` of the two halves (merged samples also weigh the overflow), the prover sends `c0, c2` of `<(1 + r) g_0 + r g_1, (1 + r) wa + r wb>`, then `e0 = <Z g_1, wa>` and `e1 = <Z g_1, wb>`. If a nonce has no solution, if `r = 1` or if two `z` are equal, the prover changes its counter word and starts again. The chance of this is below $`2^{-38}`$ <sup>[computed](../code/calc/aggregate/spec-numbers.py)</sup>.

## 8. The fold of claims

The circuit folds the `J = 6 k` claims `(P_j, v_j)` over $`\mathbb{E}_4`$, proof by proof, into the accumulator `(A, v)`. Put `CZ = 19`, or 21 at $`\nu = 12`$. The *fixed* coordinates are `CZ..MU` and `MU + 18..MU + MR`, with the constant 0, and `NV - 1`, with the constant 1. Every claim has these constants there.

```text
Init(65534) under the salt; absorb J, the system's key, md_0..md_(k-1); Boundary
for each claim: absorb P_j[NV-1], ..., P_j[0], v_j, four elements at a time, with a Boundary after each run
gamma = ChalE; claim = sum_j gamma^j v_j
for i = MU-1 down to 0, then MU+MR-1 down to MU, then NV-1 down to MU+MR:
    fixed: A_i = its constant.   free: c0, c2 = 2 ReadE; r = ChalE; claim = c0 + r (claim + c2 + r c2); A_i = r
v = ReadE; Boundary; require v sum_j gamma^j eq(P_j, A) = claim
```

Deferring such checks to one accumulator follows [Bünz et al., 2020](https://eprint.iacr.org/2020/499). An aggregate carries the `CZ + 23` free coordinates by falling index (`NV - 2` to `MU + MR`, `MU + 17` to `MU`, `CZ - 1` to 0), then `v`. The verifier requires `Tab(A) + Msg(A) = v`. `Msg` is the message tables of all `k` proofs, placed at table 14. For `A = (col, row, sel, tab)`:

```text
Msg(A) = eq(tab, 14) prod_(i >= nu+2) (1 + col_i) prod_(i >= 18) (1 + row_i)
         sum_(c<k) eq(col[0..2], c) MM_c(col[2..nu+2], row[0..4] || sel || row[4..18])
MM(zo, (b: 6, cr, idx: 13)) = sum_j eq(zo, j) sum_(i<27) eq(cr, cr_i) eq(idx, idx_i) sum_z eq(b, z) bit_z(word i of row j)
(cr_i, idx_i) = (1, 8 + i) for i < 9; (1, 23 + i) for 9 <= i < 26; (0, 2) for i = 26
```

For proof `c`, the claim on its message table has the column part (the two bits of `c`, `zo`, zeros), the row part and selector of that proof's first claim, and table 14. The one entry of the unused table 14 lies in column `top - 2^sl`, above the columns of `Msg`.

## 9. Round errors

Put $`Q = 2^{128}`$. Level `i` has length $`M_i = 2^{depth_i}`$ and degree bound $`D_i = 2^{n_i} - 1 + k_i`$. The analysis picks an agreement $`A_i`$ with $`(A_i - 1)^2 \gt M_i D_i`$, and the Johnson bound gives lists of at most $`L_i = \lfloor M_i (A_i - 1 - D_i) / ((A_i - 1)^2 - M_i D_i) \rfloor`$ tuples. For points drawn with `c` folds left after the coming one, put $`\varrho = (D_i + 2^c)/Q`$ and

```math
\varepsilon = \frac{(Q^2 L_i)^3 \varrho^5}{\tfrac{3Q}{2} (\tfrac{3Q}{2} - 1) \tfrac{Q}{2}} + \binom{L_i}{2} \binom{5}{2} \varrho^3 .
```

| Round | Error before its nonce | Nonce |
|-|-|-|
| first points of a level | $`\varepsilon`$ | none |
| top point of Keccak; its other rounds | $`(13 + fv)/Q`$; the round's degree over $`Q`$ | `Pow` |
| `delta, tau, rho` | $`(m + 7)/Q`$ | `Pow` |
| row rounds | $`3/Q`$; $`4/Q`$ | `Pow` |
| step 6 | $`(sl + 5)/Q`$ | `gm` |
| a fold, with the next points | $`(3.5 Q + L_i)/Q^2 + \varepsilon`$ | 16 bits |
| a merge | $`1/Q`$ | 14 bits |
| queries and their coins | $`((A_i + k_i - 2)/M_i)^{t_i} + 1/Q`$ | `gq_i` |
| a last round | $`2/Q`$ | `Pow` |
| the fold of claims: `gamma`; a round | $`(J - 1)/2^{256}`$; $`2/2^{256}`$ | none |

After its nonce, each line of the outer proof has error at most $`2^{-142}`$ (`Aggregate.Outer.rounds`, with [the proof on paper](../proofs/aggregate-rounds.md)) <sup>[Lean](../lean/Aggregate/Outer/Main.lean)</sup>. The extractor list-decodes level 0. [The file on round errors](../proofs/aggregate-rounds.md) credits each step.

## 10. Parameters

The circuit fixes the layout. The target 142 then fixes every nonce except `gq_0`, which is also chosen to keep [the decoder](../proofs/aggregate-rounds.md#6-theorem-1-and-its-proof) under $`2^{95}`$ gates. Each circuit has two lists of levels, one for size (small) and one for proving time (fast). The code reads them from [levels.txt](../code/aggregate/api/levels.txt), and [the round errors](../proofs/aggregate-rounds.md#7-the-pinned-parameters) are computed at them.

| Bytes | `MU, MR` | `mu, nb, na, m, sl, cut` | `gm` | Levels `(k, rate, gq, t)`, small | fast | Most words, with accumulator |
|-|-|-|-|-|-|-|
| 16, 18 | 20, 19 | 20, 136, 1, 19, 8, 360448 | 401 | (6,11,411,21) (5,15,86,16) | (6,8,342,30) (5,13,402,19) | 7,551; 8,503 |
| 24, 26 | 20, 19 | 20, 157, 1, 19, 8, 262144 | 401 | as 16 | as 18 | 7,677; 8,683 |
| 48, 50 | 21, 19 | 20, 187, 1, 19, 9, 98304 | 465 | (6,11,214,22) (5,16,86,15) | (6,9,213,27) (5,14,87,17) | 7,951; 8,549 |
| 20, 22 | 22, 21 | 22, 540, 2, 21, 9, 1441792 | 465 | (6,9,218,26) (4,13,89,18) (4,15,150,16) | F (4,14,151,17) | 9,290; 10,032 |
| 28, 30 | 22, 21 | 22, 624, 2, 21, 9, 1048576 | 465 | (6,9,218,26) (4,12,86,20) (4,16,150,15) | F (4,13,402,19) | 9,540; 10,324 |
| 52, 54 | 22, 21 | 22, 744, 2, 21, 10, 393216 | 18 | (6,9,218,26) (4,13,89,18) (4,16,150,15) | F (4,14,151,17) | 9,672; 10,520 |

F is short for (6,8,87,30) (4,10,86,24). `gm` and `gq` are grinding values: 401 means 17.75 bits, 465 means 17.875 bits and 18 means 18 bits. `NB` lies between 4,453 and 4,897. `NB` and the counts of words follow from section 7 <sup>[computed](../code/calc/aggregate/spec-numbers.py)</sup>.

The keys of the twelve systems are these words.

```text
16: e112c45372965269 e2799896bf20c88e 09346d5cf4dd1e2d 83868aa5e1ab787c 9ec4428e38819d7d e4967bf17ee2405e ffecc79fc4976c3e
18: 7fa14f737659fe3c 4ee769e47d521c93 ca05f9f23d658c20 0b41a97230122a4c 7782baf8cf7a71a4 06a52670c8e88ff9 690c909fd2ae3235
20: 09266d71b1fb16ae 33ebe326fa153067 30167aeee577ac25 46d8d879af3dc35d 82e9d2a61bae5951 9dc2654f273068f7 52d83a9afa7b9f27
22: f364cbadc5ad5598 a3468599d99a4379 930ec097b92b6ba5 98c7e0eb2bcacf4d edd570131b18c725 c210979208092526 a0d6a2073316ec0c
24: 3ba1a64f7e4713b3 4861aed9b54c5e3c 4ce0343066d98375 f0ad105ba49dc937 a2e44445d17a53c0 f4cb7a164f87fa23 85976e0881d62652
26: 78bc87fc19fb89fa bd0c48b28b8d522d 2b1736a6d1bd7e04 3c1b2e6054a67896 f9ed888fb34c6c65 e60995e93e5292fb ac4cc32ac549f0d4
28: 33c37d2159ce1eb0 5022fd412d262e02 52b10721ace58c2c 0c6717d6c307bade 5b98dbbef896edb4 16d56945d5820301 65ce70ca11bc184a
30: d349995ae57217f3 357669442afe5de0 cc50517f2c9b6288 9899dda5bd3beca8 4605e6212cef50ae 949fec867d4b37f3 f081a5f0001f4dbe
48: f557da333a429dad a0b03ae89f46dd49 2dbc0184250bb29a c5db46369a7fa8ca 56f548485b1d77c2 b31845662fcf54ab 60376b9990016ad4
50: 627cb1014fb858e5 4da93d3f916fb591 d6cad0968f9f5508 3dcfe16c0b74a973 163bdf213e2918a8 b90ea24d038bf3f0 ac84caef3f1b4a6d
52: e2c5ceceaf479e1b f2b2e9dfc91864f3 a4f1779435ca6b56 94d1c36f65580a29 455d77df0f716252 785963c4408c50b7 86f588043b39dc0d
54: fdbfdc3c924d6d7b e0b048892d1d8ca4 6a36b7786887dbd0 dd2dcc5b97303c19 ecbe1379b2565199 a143e7ddf795ce10 e9c58c0ef872c92f
```

## 11. Known answers

Digests are written as bytes, byte 0 first, and limbs as words.
- For system 24, with `id` the words 1 to 8 and the statement (1, 65535, 7, 8), `st` begins with `c4f5825f19ac40d6`.
- For system 24 with the words 1 to 18 as the body, `st` begins with `c16f6d98fc70122c`. Under it, row 5 of tree 1 on these words hashes to `cdccc3c5100fe0b2…`, and round 0 on them has a block 0 that begins with `7e2f8224f9e949e3` and a block 1 that begins with `23ae629269acc7fa`.
- `cb_1 = 0x19c9369f278adc02`, `cb_8 = 0x4087b8cbb37a32ec`.
- For `o = ((1, 2), (3, 4), (5, 6))`, `n = 3` and `z = (7, 8)`: `Over(s_0(z), ..., s_3(z)) = (00000213a211be94, 00000568c20ad774)`.
- At $`\nu = 8`$, fill `zo_i` with the limbs `4 i + 2` to `4 i + 5` and coordinate `i` of `(b, cr, idx)` with the limbs `4 i + 82` to `4 i + 85`. Then `MM` of the messages (A, A, B, A) of [the scheme's known answers](moraine-two-layer.md#12-known-answers) has limb 0 equal to `0x938fe11268377fae`.
- Fill each coordinate `i` of `A` that is not fixed with the limbs `4 i + 2` to `4 i + 5`. On `(MU, MR) = (20, 19)` at $`\nu = 10`$ with `k = 1`, 683 times the message `0000` give `Msg(A)` with limb 0 equal to `0xf0848343114ec2d6`.
