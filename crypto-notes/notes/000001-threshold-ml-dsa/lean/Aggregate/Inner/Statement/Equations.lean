import Aggregate.Inner.Statement.LinkMaps
import Aggregate.Inner.Statement.Slots
/-! # The four checks of the ring check, as equations on values

This module reads the clear items of an inner proof as values in the field F_hf of each half. It states the four
checks of section 5 of specs/aggregate-inner-proof.md as equations over a commutative ring, in the form for the ring
digest (section 1 of specs/two-layer-variants.md), with 16 spare slots and 69 rows a key. The equations use the
values of the clear items, the planes of the slot oracle O1 and the bits of the oracle O2. The module also fixes the
order and the word lengths of the clear items other than the bits of s, which the arithmetic table of section 6 reads.
It ends with the predicates `Count`, `Middle` and `Checks`. -/
open Aggregate.Iop.Decode

open Finset
open scoped Classical

namespace Aggregate.Iop.Inner

/-- The number of power columns of a key table at `n` = nu: 14 + 2 (2^(n/2) - 1). -/
def np (n : ℕ) : ℕ := 14 + 2 * (2 ^ (n / 2) - 1)

/-- The number of clear items up to and including `phi`, not counting the bits of s: 5 n + 277. They are `wR`, the `n`
values of `tf`, the 256 coefficients `mq` of the quotient quot, `r`, four items for each slot round, the 18 values and
`phi`. -/
def itemsA (n : ℕ) : ℕ := 5 * n + 277

/-- The number of clear items of a half other than the n + 1 bits of s: 8 n + 298 + `t`. With those bits it gives the
count 9 n + 299 + t of the specification. -/
def nItems (n t : ℕ) : ℕ := 8 * n + 298 + t

/-- The number of words of clear item `i`, counted after the bits of s. A draw has 9 words, a read value of F_hf has 5,
and an opened row of the key table has (276 + `np n`) / 2 words. In the rounds, every fourth item of a slot round and
every third item of a key round is a draw. -/
def itemLen (n t i : ℕ) : ℕ :=
  if i ≤ n ∨ i = n + 257 ∨ i = 5 * n + 276 ∨ i = 5 * n + 277 then 9
  else if i < n + 257 then 5
  else if i < 5 * n + 258 then (if (i - (n + 258)) % 4 = 3 then 9 else 5)
  else if i < 5 * n + 276 then 5
  else if i < 5 * n + 278 + t then (276 + np n) / 2
  else if i < 8 * n + 296 + t ∧ (i - (5 * n + 278 + t)) % 3 = 2 then 9 else 5

/-- The values of one half up to `phi`. `wR`, `r` and `phi` are the draws wr, r and phi, `tf k` and `xs k` belong to slot
bit `k`, and `d k` holds (d0, d2, d3) of the round on that bit. `mq` holds the coefficients of the quotient quot (not
the specification's draw mq), and `v` holds the 18 values (A_0..A_10, a_0..a_5, TR). -/
structure ValsA (F : Type) where
  (wR r phi : F)
  (tf mq xs v : ℕ → F)
  d : ℕ → ℕ → F

/-- The values of one half after `phi`. `mu` is the draw that batches the queries, `f` and `u` are the final values fs and
us, and `leaf q i` is value `i` of the row opened by query `q`. `y k` is xk_k for `k` below n and `y (n + k)` is xl_k,
and `m k` holds (m0, m2) of the round on that coordinate. -/
structure ValsB (F : Type) where
  (mu f u : F)
  y : ℕ → F
  (leaf m : ℕ → ℕ → F)

section Parse
variable {K : Type} [Field K] [Algebra (ZMod 2) K] (β : Module.Basis (Fin 64) (ZMod 2) K)

/-- Parses the values of half `π` up to `phi` from the clear items `t`, as draws with `chalF` or read values with `readF`.
The draws of `tf` and the slot rounds run from slot bit n - 1 down, and entries out of range are zero. -/
noncomputable def valsA (n : ℕ) (π : Fin 2) (t : Items K) : ValsA (F π) where
  wR := chalF β π (t π 0)
  tf k := if k < n then chalF β π (t π (n - k)) else 0
  mq u := if u < 256 then readF β π (t π (n + 1 + u)) else 0
  r := chalF β π (t π (n + 257))
  d k j := if k < n ∧ j < 3 then readF β π (t π (n + 258 + 4 * (n - 1 - k) + j)) else 0
  xs k := if k < n then chalF β π (t π (n + 258 + 4 * (n - 1 - k) + 3)) else 0
  v i := if i < 18 then readF β π (t π (5 * n + 258 + i)) else 0
  phi := chalF β π (t π (5 * n + 276))

/-- Parses the values of half `π` after `phi` from the clear items `t`, for `nq` queries, starting with the draw `mu` and
the opened rows. Value `i` of an opened row is the limb of half-word i mod 2 of word i div 2. The key rounds take
three items each, from coordinate n + 5 (bit 5 of l) down to coordinate 0, and `f`, `u` follow them. -/
noncomputable def valsB (n nq : ℕ) (π : Fin 2) (t : Items K) : ValsB (F π) where
  mu := chalF β π (t π (5 * n + 277))
  leaf q i := if q < nq then (limb β (t π (5 * n + 278 + q) (i / 2)) (i % 2) : F π) else 0
  m k j := if k < n + 6 ∧ j < 2 then readF β π (t π (5 * n + 278 + nq + 3 * (n + 5 - k) + j)) else 0
  y k := if k < n + 6 then chalF β π (t π (5 * n + 278 + nq + 3 * (n + 5 - k) + 2)) else 0
  f := readF β π (t π (8 * n + 296 + nq))
  u := readF β π (t π (8 * n + 297 + nq))

/-- The table `a` of the slot oracle O1, read as slots of 64-bit words. Its value at `i`, `j` is word `j` of slot `i`. -/
noncomputable def slots (n lr0 : ℕ) (a : Tab K) : ℕ → ℕ → BitVec 64 :=
  fun i j => BitVec.ofNat 64 (wordNat β (slot n lr0 a i j))

/-- Coordinate `v` of f[key][l] in half `π`, read from the table `c` of the oracle O2. It is the integer whose bit `b` (b
< 23) is the bit of O2 at key `key`, coefficient `l` and plane 24 v + b. -/
noncomputable def fInt (n m1 : ℕ) (c : Tab K) (π : Fin 2) (v key l : ℕ) : ℕ :=
  ∑ b ∈ range 23, if c2Bit β n m1 c π key l (24 * v + b) then 2 ^ b else 0

end Parse

/-- Coefficient `u` of segment `m` < 19 of a slot with plane block `L`, as in the table of section 5 of specs/aggregate-inner-proof.md. Segments 0 to 4 are
lo_m, 5 is pos + (q - 1) neg from planes 250 and 251, 6 is dg_10, 7 to 12 are k' +
32 (v' + x) of polynomial m - 7, 13 is the nibbles of tr from planes 252 to 255, and 14 to 18 are hi_(m - 14). -/
def seg (L : ℕ → BitVec 64) (m u : ℕ) : ℤ :=
  if m < 5 then loD L m u
  else if m = 5 then plane L 250 u + (8380417 - 1) * plane L 251 u
  else if m = 6 then hc L u
  else if m < 13 then yv L (m - 7) u
  else if m = 13 then bits L 252 4 u
  else hiD L (m - 14) u

section Ring
variable {F : Type} [CommRing F]

/-- eq(p, j) on the first `n` coordinates: the product over k of `p k` where bit k of `j` is set and 1 - `p k` where it is
clear. -/
def eqZ (n : ℕ) (p : ℕ → F) (j : ℕ) : F := ∏ k ∈ range n, if j.testBit k then p k else 1 - p k

/-- Runs the rounds on the coordinates below `k`, from the highest down to 0. `step k` maps the claim before the round on
coordinate `k` to the claim after it. -/
def rounds (step : ℕ → F → F) : ℕ → F → F
  | 0, c => c
  | k + 1, c => rounds step k (step k c)

namespace ValsA
variable (V : ValsA F) (n : ℕ)

/-- The weight o_k = wr^(7 + k). In the ring digest it weighs part k of c1 for k < 16 and part k - 16 of c2 for 16 <= k <
27. -/
def o (k : ℕ) : F := V.wR ^ (7 + k)

/-- The weight e[j][h] = eq(xs, j) r^(64 h) of slot `j` and quarter `h`. -/
def e (j h : ℕ) : F := eqZ n V.xs j * V.r ^ (64 * h)

/-- The link row LS[m][l]: the sum over the 2^n slots `j` of `T` and h < 4 of e[j][h] times coefficient 64 h + l of
segment `m` of slot `j`. -/
def ls (T : ℕ → ℕ → BitVec 64) (m l : ℕ) : F :=
  ∑ j ∈ range (2 ^ n), ∑ h ∈ range 4, V.e n j h * (seg (blk (T j)) m (64 * h + l) : F)

/-- et = on eq(tf, xs), with eq over F in the form 1 - a - b + 2 a b on each coordinate. -/
def et (on : F) : F :=
  on * ∏ k ∈ range n, (1 - V.tf k - V.xs k + 2 * V.tf k * V.xs k)

/-- The spare-slot weights: `sw1` is the sum over k < 16 of o_k e[k][0], and `sw2` the sum over k < 11 of o_(16 + k)
e[k][0]. -/
def sw1 : F := ∑ k ∈ range 16, V.o k * V.e n k 0
@[inherit_doc sw1] def sw2 : F := ∑ k ∈ range 11, V.o (16 + k) * V.e n k 0

/-- The weights (sl_0..sl_4) = (sw1, 64 sw1, RX sw1, 64 sw2, RX sw2) that the digest puts on the segments lo_i, and 0
beyond. -/
def sl (i : ℕ) : F :=
  [V.sw1 n, 64 * V.sw1 n, (RX : F) * V.sw1 n, 64 * V.sw2 n, (RX : F) * V.sw2 n].getD i 0

/-- The weights on the segments hi_i: sh_0 = sw2 and sh_i = 1,024 sl_i for i > 0. -/
def sh (i : ℕ) : F := if i = 0 then V.sw2 n else 1024 * V.sl n i

/-- The weight ws_m of segment `m` in check 1, with A_i = `v i`, a_p = `v (11 + p)` and `i32` standing for 1/32. It
follows the table of section 5 of specs/aggregate-inner-proof.md, with -(et wr^(m - 7) / 32) for segments 7 to 12 and
-(et wr^6) for segment 13. -/
def ws (on i32 : F) (m : ℕ) : F :=
  if m < 5 then V.et n on * V.v (11 + m) + V.v m - V.sl n m
  else if m = 5 then V.et n on * V.v 16
  else if m = 6 then V.v 10
  else if m < 13 then -(V.et n on * V.wR ^ (m - 7) * i32)
  else if m = 13 then -(V.et n on * V.wR ^ 6)
  else 1024 * V.et n on * V.v (11 + (m - 14)) + V.v (5 + (m - 14)) - V.sh n (m - 14)

/-- One round on slot bit `k`: with d1 = claim - 2 d0 - d2 - d3, the new claim is d0 + x (d1 + x (d2 + x d3)) at x = xs_k. -/
def slotStep (k : ℕ) (c : F) : F :=
  V.d k 0 + V.xs k * ((c - 2 * V.d k 0 - V.d k 1 - V.d k 2) + V.xs k * (V.d k 1 + V.xs k * V.d k 2))

/-- Check 1 of the ring check, with `s` slots in use. It claims that the slot rounds, started from (r^256 + 1) quot(r),
end at the sum over l < 64 of r^l times the sum over m < 19 of ws_m LS[m][l] on the slots `T`. To that sum it adds et
(wr^6 TR - sel Sr (524,091 (a_0 + ... + a_4) + sum over k < 6 of wr^k `i32`)), where sel = sum over j < s of eq(xs, j)
and Sr = sum over u < 256 of r^u. -/
def Check1 (s : ℕ) (on i32 : F) (T : ℕ → ℕ → BitVec 64) : Prop :=
  rounds V.slotStep n ((V.r ^ 256 + 1) * ∑ u ∈ range 256, V.mq u * V.r ^ u) =
    ∑ l ∈ range 64, V.r ^ l * ∑ m ∈ range 19, V.ws n on i32 m * V.ls n T m l +
      V.et n on * (V.wR ^ 6 * V.v 17 - (∑ j ∈ range s, eqZ n V.xs j) * (∑ u ∈ range 256, V.r ^ u) *
        (524091 * ∑ p ∈ range 5, V.v (11 + p) + ∑ k ∈ range 6, V.wR ^ k * i32))

/-- The weights oa and ob of the ring digest's ring check, which enter wc on rows 37 to 68. `oa k` is o_k for k < 16 and r
o_(k - 16) from 16 on. `ob k` is o_(16 + k) for k < 11, 0 for 11 to 15, and r o_k from 16 on. -/
def oa (k : ℕ) : F := if k < 16 then V.o k else V.r * V.o (k - 16)
@[inherit_doc oa] def ob (k : ℕ) : F :=
  if k < 16 then (if k < 11 then V.o (16 + k) else 0) else V.r * V.o k

/-- The weight wc[c] of key row `c` in check 2. It is phi^(11 + p) wr^k for row 5 k + p below 30, phi^16 wr^k for row 30 +
k, and phi^17 for row 36. Rows 37 + t and 53 + t take the sum over i < 11 of phi^i times `oa (t + i)` and `ob (t +
i)`. -/
def wc (c : ℕ) : F :=
  if c < 30 then V.phi ^ (11 + c % 5) * V.wR ^ (c / 5)
  else if c < 36 then V.phi ^ 16 * V.wR ^ (c - 30)
  else if c = 36 then V.phi ^ 17
  else if c < 53 then ∑ i ∈ range 11, V.phi ^ i * V.oa (c - 37 + i)
  else ∑ i ∈ range 11, V.phi ^ i * V.ob (c - 53 + i)

/-- The batch of the 18 values: the sum over i < 18 of phi^i `v i`. -/
def batch : F := ∑ i ∈ range 18, V.phi ^ i * V.v i

/-- The table eh[key]: eq(xs, j) if `key` is in the bitmap of `l` and has slot `j`, else 0. -/
noncomputable def ehat (l : Decode.InnerStmt) (key : ℕ) : F :=
  if key ∈ l.bm then eqZ n V.xs (l.slot key) else 0

end ValsA

/-- The place of column (c, h) among a half's values in an opened row of the key table. Rows `c` from 37 on come first
with `h` innermost, then the `np n` power columns, then the rows below 37. -/
def leafCol (n c h : ℕ) : ℕ := if 37 ≤ c then 4 * (c - 37) + h else 128 + np n + 4 * c + h

namespace ValsB
variable (B : ValsB F) (V : ValsA F) (n nq : ℕ)

/-- The value y_q of the row opened by query `q`: the sum over the 69 rows `c` and h < 4 of r^(64 h) wc[c] times that
row's value in column (c, h). -/
def yq (q : ℕ) : F :=
  ∑ c ∈ range 69, ∑ h ∈ range 4, V.r ^ (64 * h) * V.wc c * B.leaf q (leafCol n c h)

/-- One round of the key table on coordinate `k`: the new claim is m0 + x (claim - 2 m0 - m2 + x m2) at x = `y k`. -/
def regStep (k : ℕ) (c : F) : F :=
  B.m k 0 + B.y k * (c - 2 * B.m k 0 - B.m k 1 + B.y k * B.m k 1)

/-- One factor of X_q: the sum over j < 2^len of eq at the `len` coordinates of `y` from coordinate `at` times the power
column j of the opened row of query `q`. Term j = 0 weighs 1, and term j > 0 reads value first + j - 1 of that row. -/
def powers (q len «at» first : ℕ) : F :=
  ∑ j ∈ range (2 ^ len),
    eqZ len (fun k => B.y («at» + k)) j * if j = 0 then 1 else B.leaf q (first + j - 1)

/-- X_q for query `q`, as the product of four factors read from the power columns. The factors cover xl[0..3], xl[3..6],
xk[0..n/2] and xk[n/2..n], with 7, 7, 2^(n/2) - 1 and 2^(n/2) - 1 columns after the first 128 values of the row. -/
def xq (q : ℕ) : F :=
  B.powers q 3 n 128 * B.powers q 3 (n + 3) 135 * B.powers q (n / 2) 0 142 *
    B.powers q (n / 2) (n / 2) (142 + (2 ^ (n / 2) - 1))

/-- Check 2 of the ring check, for `nq` queries, with `mu` the draw that the specification calls mq. It claims that the n
+ 6 key rounds, started from the batch plus the sum over q < nq of mu^(nq - q) y_q, end at fs (us R6 + sum over q < nq
of mu^(nq - q) X_q). Here R6 is the product over k < 6 of (1 - xl_k + xl_k r^(2^k)). -/
def Check2 : Prop :=
  rounds B.regStep (n + 6) (V.batch + ∑ q ∈ range nq, B.mu ^ (nq - q) * B.yq V n q) =
    B.f * (B.u * ∏ k ∈ range 6, (1 - B.y (n + k) + B.y (n + k) * V.r ^ 2 ^ k) +
      ∑ q ∈ range nq, B.mu ^ (nq - q) * B.xq n q)

/-- Check 3 of the ring check: us equals the sum over keys of eq(xk, key) eh[key], with the bitmap and slots of `l`. -/
def Check3 (l : Decode.InnerStmt) : Prop := B.u = ∑ key ∈ range (2 ^ n), eqZ n B.y key * V.ehat n l key

/-- The link row LK[l][v]: the sum over the 2^n keys of eq(xk, key) times the integer `f v key l`. -/
def lk (f : ℕ → ℕ → ℕ → ℕ) (l v : ℕ) : F := ∑ key ∈ range (2 ^ n), eqZ n B.y key * (f v key l : F)

/-- Check 4 of the ring check: fs equals the sum over l < 64 of eq(xl, l) times the sum over v < 9 of `θ`^v LK[l][v]. Here
`θ` stands for X in F_hf. -/
def Check4 (θ : F) (f : ℕ → ℕ → ℕ → ℕ) : Prop :=
  B.f = ∑ l ∈ range 64, eqZ 6 (fun k => B.y (n + k)) l * ∑ v ∈ range 9, θ ^ v * B.lk n f l v

end ValsB

end Ring

/-- on = 1 - hf in half `π`. -/
noncomputable def onF (π : Fin 2) : F π := 1 - ((π : ℕ) : F π)

/-- The inverse of 32 in F_hf, written as -((q_hf - 1) / 32), since 32 divides q_hf - 1. -/
noncomputable def inv32 (π : Fin 2) : F π := -(((prime π - 1) / 32 : ℕ) : F π)

/-- Coefficient `u` of row `c` of the key at offset `i` in half `π`. Rows below 37 are zero in half 1. In all other cases
the value is `l.R π i c u`, from the key rows of the inner proof's data `l`. -/
def keyRow (l : Decode.InnerStmt) (π : Fin 2) (i c u : ℕ) : ℤ := if π = 1 ∧ c < 37 then 0 else l.R π i c u

/-- The absorbed count `s` is right: it equals 16 plus the weight of the bitmap of `l`, and it is at most 2^n. -/
def Count (l : Decode.InnerStmt) (n s : ℕ) : Prop := s = 16 + l.bm.card ∧ s ≤ 2 ^ n

section Predicates
variable {K : Type} [Field K] [Algebra (ZMod 2) K] (β : Module.Basis (Fin 64) (ZMod 2) K)
  (l : Decode.InnerStmt) (n lr0 m1 nq s : ℕ)

/-- The state after `phi`, which claims two facts in each half on the values parsed from `t`. Check 1 holds with the count
`s` on the slots of the table `a` of the oracle O1. The batch of the 18 values equals the sum over keys of eh[key]
times the sum over the 69 rows `c` of wc[c] times that key's row `keyRow` at r. -/
def Middle (t : Items K) (a : Tab K) : Prop :=
  ∀ π, let V := valsA β n π t
    V.Check1 n s (onF π) (inv32 π) (slots β n lr0 a) ∧
      V.batch = ∑ key ∈ range (2 ^ n), V.ehat n l key *
        ∑ c ∈ range 69, V.wc c * ∑ u ∈ range 256, (keyRow l π key c u : F π) * V.r ^ u

/-- The four checks of the ring check hold in both halves, on the values parsed from the clear items `t`. Check 1 also
reads the count `s` and the table `a` of the oracle O1, and check 2 reads the values alone. Check 3 also reads the
bitmap and slots of `l`, and check 4 the integers of the table `c` of the oracle O2. -/
def Checks (t : Items K) (a c : Tab K) : Prop :=
  ∀ π, let V := valsA β n π t
    let B := valsB β n nq π t
    V.Check1 n s (onF π) (inv32 π) (slots β n lr0 a) ∧ B.Check2 V n nq ∧ B.Check3 V n l ∧
      B.Check4 n (AdjoinRoot.root _) (fInt β n m1 c π)

end Predicates

end Aggregate.Iop.Inner
