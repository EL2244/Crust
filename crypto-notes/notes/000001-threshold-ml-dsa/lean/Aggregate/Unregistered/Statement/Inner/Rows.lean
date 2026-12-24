import Aggregate.Inner.Statement.Rows
import Aggregate.Unregistered.Statement.Inner.LinkDefs
import Aggregate.Unregistered.Statement.Key.Side
/-! # The arithmetic table of the inner proof for unregistered keys

This module defines the data, the regions and the rows of the arithmetic table O3 in the form for unregistered keys.
It follows sections 6 and 7 of specs/aggregate-inner-proof.md, with the changes in section 5 of specs/unregistered-keys.md: the block WA, a link block of 2^12
rows, no bitmap and no column of EH. It writes each product of
powers of eta_0, ..., eta_8 as its vector of nine exponents, and says when a row is true over the integers. It also
states the tests on the shape and the wirings of a size class, and how the fixed tables hold the wirings and omega. -/

open Finset
open Aggregate.Circuit.Unregistered (lanePlane lanePlanes)
open scoped Classical

namespace Aggregate.Iop.Inner.Any

/-- The factors (column, e) of list `k0` (0 for L, 1 for N) of segment `m` of the link, where a column is pi + 256 side.
Segment 13 has none, and the other segments below 28 keep the factors of the two-layer form. For a < 6 and h < 4,
segment 28 + 4 a + h has the L factors (512 + `lanePlane` a h e, e) for e below `lanePlanes` a, and every other list
is empty. -/
def factors (k0 m : ℕ) : List (ℕ × ℕ) :=
  if m = 13 then [] else if m < 28 then Inner.factors k0 m
  else if k0 = 0 ∧ m < 52 then
    (List.range (lanePlanes ((m - 28) / 4))).map fun e => (512 + lanePlane ((m - 28) / 4) ((m - 28) % 4) e, e)
  else []

/-- The column at which row o + 32 cs of the table omega holds 1, if there is one. The class cs = (m mod 16) + 16 k0 + 32
(m div 16) names list k0 of segment m. Position o takes the first factor of that list with exponent `ex o`, or the
second such factor if o = 24. -/
def omegaAt (row : ℕ) : Option ℕ :=
  let o := row % 32
  let c := row / 32
  let l := (factors (c / 16 % 2) (c % 16 + 16 * (c / 32))).filter fun f => f.2 = ex o
  (if o = 24 then l[1]? else l[0]?).map Prod.fst

/-- The data that the checks of the arithmetic table take besides the proof. `β` is the basis that reads a word as 64
bits, `n` is nu, `lr0` fixes the row layout of O1, `kappa` counts the column bits of group 1, `grind` counts the bits
of a nonce, and `hc`, `KB`, `lr`, `le`, `lc` and `nclear` are the parameters of these names. `we`, `wk`, `wa`, `ck`,
`mc` and `mult` are the first rows of the blocks WE, WK, WA, CK, MC and MULT, whose lengths in bits are n + 2, n, n +
3, `lck`, `lmc` and `lm`. `one` is the row ONE, `wec`, `wkc` and `wac` are the first cells of WE, WK and WA, and
`gamma`, `beta` and `alpha` are the three wirings, with `none` for an empty entry. `nItems` counts the clear items
after the bits of `s`, `len` gives their lengths in words, `clearAt` gives the offsets of all clear items, `kw` lists
the offsets of Kw with one word for each half, and `s` is the count of used slots. -/
structure Rm (K : Type) [Field K] [Algebra (ZMod 2) K] where
  β : Module.Basis (Fin 64) (ZMod 2) K
  (n lr0 hc kappa KB grind : ℕ)
  (lr le lc we wk wa ck lck mc lmc mult lm one wec wkc wac nclear : ℕ)
  (gamma beta alpha : ℕ → Option ℕ)
  nItems : ℕ
  (len clearAt : ℕ → ℕ)
  kw : List (ℕ × (Fin 2 → K))
  s : ℕ

namespace Rm
open Aggregate.Iop.Inner.Rm (In Apart)
variable {K : Type} [Field K] [Algebra (ZMod 2) K] (M : Rm K)

/-- The number hb = lr - lm, so that the 2^lr rows form 2^hb groups of 2^lm rows. -/
def hb : ℕ := M.lr - M.lm

/-- The count of bits in the address of a word of O3 in one half: 3 for the word, `le` for the entry and 2 for the region. -/
def l3 : ℕ := 3 + M.le + 2

/-- The least c with 2^c >= 2^(hb + 1) + 8. The table V1 has 2^c groups of 2^lm bases, so 2^c is the number ng of step R6. -/
def cut : ℕ := Nat.clog 2 (2 ^ (M.hb + 1) + 8)

/-- The count of index bits of the table V1, called lv in the specification. It is `lm` plus `cut`. -/
def lv1 : ℕ := M.lm + M.cut

/-- The count of index bits of the words of CLEAR that step R8 checks in one half. It is the larger of 3 and ceil(log2
nclear). -/
def lclear : ℕ := max 3 (Nat.clog 2 M.nclear)

/-- The block WK lies outside the block MC: its first row `wk` is not among the 2^lmc rows from `mc`. -/
def WkOut : Prop := ¬ In M.mc M.lmc M.wk

/-- The columns (g, w, h) of O3 that are sent, with g outermost and h innermost, and h < 2^(le - hc). TAU (g = 0, w < 5)
and KP (g = 1, w < 8) keep the columns with h 2^hc < 2^lr, and CLEAR (g = 3, w < 8) keeps those with 8 h 2^hc <
nclear. EH (g = 2) keeps no column. -/
def kept : List (ℕ × ℕ × ℕ) :=
  ((List.range 4).flatMap fun g => (List.range (if g % 2 = 0 then 5 else 8)).flatMap fun w =>
    (List.range (2 ^ (M.le - M.hc))).map fun h => (g, w, h)).filter fun x =>
      if x.1 < 2 then x.2.2 * 2 ^ M.hc < 2 ^ M.lr
      else x.1 = 3 ∧ x.2.2 * 2 ^ M.hc * 8 < M.nclear

/-- Word `w` of entry `e` of region `g` of O3 in half `π`, read from the table `b` of group 1. If column (g, w, e div
2^hc) has position i in `kept`, the word stands in column 2^(kappa - 1) + i at row 2 (e mod 2^hc) + π. It is zero if
that column is not sent. -/
def c3 (b : Tab K) (π : Fin 2) (g e w : ℕ) : K :=
  if (g, w, e / 2 ^ M.hc) ∈ M.kept then
    b (2 ^ (M.kappa - 1) + M.kept.idxOf (g, w, e / 2 ^ M.hc)) (2 * (e % 2 ^ M.hc) + π)
  else 0

/-- The limb of half-word `y` of O3 in half `π`, as an entry of the wiring `alpha` names it. Here y is twice the address
(g 2^le + e) 8 + w, plus 1 for the upper 32 bits. -/
noncomputable def limbAt (b : Tab K) (π : Fin 2) (y : ℕ) : ℕ :=
  limb M.β (M.c3 b π (y / 16 / 2 ^ M.le) (y / 16 % 2 ^ M.le) (y / 2 % 8)) (y % 2)

/-- Coordinate `t` of tau for row `ρ` in half `π`. It is the limb of half-word t mod 2 of word t div 2 of TAU entry `ρ`. -/
noncomputable def tau (b : Tab K) (π : Fin 2) (ρ t : ℕ) : ℕ :=
  limb M.β (M.c3 b π 0 ρ (t / 2)) (t % 2)

/-- Coordinate `t` of k for row `ρ` in half `π`. It is the integer formed by the `KB` bits of KP entry `ρ` from bit 40 t
on, lowest first. -/
noncomputable def kf (b : Tab K) (π : Fin 2) (ρ t : ℕ) : ℕ :=
  ∑ e ∈ range M.KB,
    if (wordNat M.β (M.c3 b π 1 ρ ((40 * t + e) / 64))).testBit ((40 * t + e) % 64) then 2 ^ e else 0

/-- The exponent of eta_t in entry `x` of the table V1 in half `π`. It is tau_t(x) for x < 2^lr, and the half's prime
times k_t(x - 2^lr) for 2^lr <= x < 2^(lr + 1). For later x put v = x div 2^lm + 1 - 2^(hb + 1) and a = mult + (x mod
2^lm): it is coefficient t of X^v tau(a) modulo X^9 - 2 if v < 9, and zero otherwise. -/
noncomputable def baseVec (b : Tab K) (π : Fin 2) (x t : ℕ) : ℕ :=
  if x < 2 ^ M.lr then M.tau b π x t
  else if x < 2 ^ (M.lr + 1) then prime π * M.kf b π (x - 2 ^ M.lr) t
  else
    let v := x / 2 ^ M.lm + 1 - 2 ^ (M.hb + 1)
    let a := M.mult + x % 2 ^ M.lm
    if v < 9 then (if v ≤ t then M.tau b π a (t - v) else 2 * M.tau b π a (t + 9 - v)) else 0

/-- The exponent of eta_t in cell `c` in half `π`. It sums, over j < 16, the limb that `alpha` names at 16 c + j times the
exponent of the base that `beta` names there. A place where either wiring is empty adds zero. -/
noncomputable def cellVec (b : Tab K) (π : Fin 2) (c t : ℕ) : ℕ :=
  ∑ j ∈ range 16, match M.beta (16 * c + j), M.alpha (16 * c + j) with
    | some x, some y => M.limbAt b π y * M.baseVec b π x t
    | _, _ => 0

/-- The exponent of eta_t in LT(ρ) in half `π`. It sums `cellVec` over the cells that `gamma` names at 32 ρ + i for i <
32. -/
noncomputable def ltVec (b : Tab K) (π : Fin 2) (ρ t : ℕ) : ℕ :=
  ∑ i ∈ range 32, match M.gamma (32 * ρ + i) with
    | some c => M.cellVec b π c t
    | none => 0

/-- The exponent of eta_t in the plane root at column `x` = pi + 256 side and position `u`, in half `π`, where `a` holds
O1 and `b` holds O2 and O3. For x < 256 it sums tau_t of row we + 4 j + h where plane x of coefficient 64 h + u of
slot j is set, and for 256 <= x < 512 it sums tau_t of row wk + key where bit (key, u, x - 256) of O2 is set. For x >=
512 it sums tau_t of row wa + 8 j + k (k < 8) where bit u of the word of lane 31 that slot j, k and plane x - 512 name
is set, in half 0, and it is zero in half 1. -/
noncomputable def rootVec (a b : Tab K) (π : Fin 2) (x u t : ℕ) : ℕ :=
  if x < 256 then
    ∑ j ∈ range (2 ^ M.n), ∑ h ∈ range 4,
      if planeBit M.β M.n M.lr0 a j x (64 * h + u) then M.tau b π (M.we + (4 * j + h)) t else 0
  else if x < 512 then ∑ key ∈ range (2 ^ M.n),
    if c2Bit M.β M.n M.hc b π key u (x - 256) then M.tau b π (M.wk + key) t else 0
  else if π = 0 then
    ∑ j ∈ range (2 ^ M.n), ∑ k ∈ range 8,
      if laneBit M.β M.n M.lr0 a j k (x - 512) u then M.tau b π (M.wa + (8 * j + k)) t else 0
  else 0

/-- The exponent of eta_t in LL (for `k0` = 0) or NL (for `k0` = 1) of row `ρ` in half `π`. It sums 2^e times `rootVec` at
position ρ mod 64 over the factors (column, e) of segment ρ div 64. It is zero for rows from 64 * 52 on, since they
have no factor. -/
noncomputable def linkVec (a b : Tab K) (π : Fin 2) (k0 ρ t : ℕ) : ℕ :=
  ((factors k0 (ρ / 64)).map fun f => 2 ^ f.2 * M.rootVec a b π f.1 (ρ % 64) t).sum

/-- Row `ρ` is true over the integers in half `π`. For each t < 9, the exponents of LT and LL, plus 1 if `ρ` is the row
ONE and t = 0, sum to tau_t + q k_t plus the exponent of NL, where q is the half's prime. Under `Ok` at most one of
the three terms on the left is nonzero, and then this is the row equation of step R1 read on exponents. -/
def RowTrue (a b : Tab K) (π : Fin 2) (ρ : ℕ) : Prop :=
  ∀ t < 9, M.ltVec b π ρ t + M.linkVec a b π 0 ρ t + (if ρ = M.one ∧ t = 0 then 1 else 0) =
    M.tau b π ρ t + prime π * M.kf b π ρ t + M.linkVec a b π 1 ρ t

/-- Word `w` of clear item `i` in half `π`. Items 0 to n are the bits of `s`, top bit first, each with the bit in word 0
and zero in the other words. Item i > n is item i - (n + 1) of `t`. -/
def itemWord (t : Items K) (π : Fin 2) (i w : ℕ) : K :=
  if i ≤ M.n then (if w = 0 ∧ M.s.testBit (M.n - i) then 1 else 0) else t π (i - (M.n + 1)) w

/-- The count of words of clear item `i`. It is 5 for each of the n + 1 bits of `s`, and `len` at i - (n + 1) for a later
item. -/
def itemLen (i : ℕ) : ℕ := if i ≤ M.n then 5 else M.len (i - (M.n + 1))

/-- The word that CLEAR must hold at index `j` in half `π`, as in step R8. It sums the words that the clear items, laid
from their offsets `clearAt`, put at `j` and the words of `kw` with offset `j`. Under `Ok` at most one term is
present. -/
def clearWord (t : Items K) (π : Fin 2) (j : ℕ) : K :=
  (∑ i ∈ range (M.n + 1 + M.nItems),
    if M.clearAt i ≤ j ∧ j < M.clearAt i + M.itemLen i then M.itemWord t π i (j - M.clearAt i)
    else 0) + (M.kw.map fun x => if x.1 = j then x.2 π else 0).sum

/-- The arithmetic table is true in both halves. Every row below 2^lr meets `RowTrue`, and every row of the block CK has
tau = 0 in its nine coordinates. For each j < 2^lclear, word j mod 8 of CLEAR entry j div 8 equals `clearWord`. -/
def Rows (t : Items K) (a b : Tab K) : Prop :=
  ∀ π, (∀ ρ < 2 ^ M.lr, M.RowTrue a b π ρ) ∧
    (∀ ρ, In M.ck M.lck ρ → ∀ u < 9, M.tau b π ρ u = 0) ∧
    ∀ j < 2 ^ M.lclear, M.c3 b π 3 (j / 8) (j % 8) = M.clearWord t π j

/-- The block of 2^l rows from `first` is aligned and fits: 2^l divides `first`, and the block lies below row 2^lr. -/
def Block (first l : ℕ) : Prop := 2 ^ l ∣ first ∧ first + 2 ^ l ≤ 2 ^ M.lr

/-- The tests on the shape and the wirings of a size class that the proofs use. `sizes` bounds the parameters, `blocks`
says that the six blocks are aligned and that they and ONE lie below row 2^lr, and `apart` separates WE from MC, WA
from WE, WK and MC, and WK from WE and MC if it lies outside MC. `cells` says that the cells of WE, of WA and, if it
lies outside MC, of WK form aligned runs below 2^lc, and `closed` says that outside MC only the rows of these blocks
have a cell: row i of such a block has, at position 0, the one cell `wec` + i, `wac` + i or `wkc` + i. `bare` says
that ONE is at least 64 * 52 and that neither ONE nor a row below 64 * 52 has a cell, and `ranges` keeps the wirings'
entries in range and forbids `beta` to name an Rk. `stmt` says s < 2^(n + 1), and `places` says that the clear items
are disjoint and end at or before `nclear` and every offset of `kw`, and that these offsets are distinct and below
`nclear`. -/
structure Ok : Prop where
  sizes : 12 ≤ M.lr ∧ M.lr ≤ M.le ∧ M.hc ≤ M.le ∧ 3 ≤ M.lm ∧ 3 ≤ M.lmc ∧ 4 ≤ M.n ∧
    M.n + 3 ≤ M.lc ∧ M.lclear ≤ M.le + 3 ∧ M.KB ≤ 40 ∧ 1 ≤ M.kappa ∧
    M.kept.length ≤ 2 ^ (M.kappa - 1) ∧ M.grind ≤ 56
  blocks : M.Block M.we (M.n + 2) ∧ M.Block M.wk M.n ∧ M.Block M.wa (M.n + 3) ∧ M.Block M.ck M.lck ∧
    M.Block M.mc M.lmc ∧ M.Block M.mult M.lm ∧ M.one < 2 ^ M.lr
  apart : Apart M.we (M.n + 2) M.mc M.lmc ∧
    (M.WkOut → Apart M.we (M.n + 2) M.wk M.n ∧ Apart M.wk M.n M.mc M.lmc) ∧
    Apart M.wa (M.n + 3) M.we (M.n + 2) ∧ Apart M.wa (M.n + 3) M.wk M.n ∧ Apart M.wa (M.n + 3) M.mc M.lmc
  cells : 2 ^ (M.n + 2) ∣ M.wec ∧ M.wec + 2 ^ (M.n + 2) ≤ 2 ^ M.lc ∧
    (M.WkOut → 2 ^ M.n ∣ M.wkc ∧ M.wkc + 2 ^ M.n ≤ 2 ^ M.lc) ∧
    2 ^ (M.n + 3) ∣ M.wac ∧ M.wac + 2 ^ (M.n + 3) ≤ 2 ^ M.lc
  closed : ∀ ρ, ¬ In M.mc M.lmc ρ → ∀ i < 32, M.gamma (32 * ρ + i) =
    if i = 0 ∧ In M.we (M.n + 2) ρ then some (M.wec + (ρ - M.we))
    else if i = 0 ∧ M.WkOut ∧ In M.wk M.n ρ then some (M.wkc + (ρ - M.wk))
    else if i = 0 ∧ In M.wa (M.n + 3) ρ then some (M.wac + (ρ - M.wa)) else none
  bare : 64 * 52 ≤ M.one ∧ ∀ ρ, ρ < 64 * 52 ∨ ρ = M.one → ∀ i < 32, M.gamma (32 * ρ + i) = none
  ranges : (∀ i c, M.gamma i = some c → c < 2 ^ M.lc) ∧
    (∀ i y, M.alpha i = some y → y < 2 ^ (M.l3 + 1)) ∧
    ∀ i x, M.beta i = some x → x < 2 ^ M.lv1 ∧ ¬ In (2 ^ M.lr) M.lr x
  stmt : M.s < 2 ^ (M.n + 1)
  places : (∀ i < M.n + 1 + M.nItems, M.clearAt i + M.itemLen i ≤ M.nclear ∧
      (∀ i' < i, M.clearAt i' + M.itemLen i' ≤ M.clearAt i ∨
        M.clearAt i + M.itemLen i ≤ M.clearAt i') ∧
      ∀ x ∈ M.kw, M.clearAt i + M.itemLen i ≤ x.1) ∧
    (M.kw.map Prod.fst).Nodup ∧ ∀ x ∈ M.kw, x.1 < M.nclear

/-- Tables 1 to 4 of `D` are the 0/1 tables of `gamma`, `beta`, `alpha` and `omega`, with `lmc` + 5, `lc` + 4, `lc` + 4
and 12 row bits, and with `lc`, `lv1`, `l3` + 1 and 10 column bits. For all x and y, the entry at row x and column y
is 1 if the wiring's entry for x is y, and 0 otherwise. The entry for x is `gamma` at 32 (`mc` + x mod 2^`lmc`) + x
div 2^`lmc`, `beta` or `alpha` at 16 (x mod 2^`lc`) + x div 2^`lc`, and `omegaAt x` for `omega`. -/
def Wired {E : Type} [Field E] (D : Data E) : Prop :=
  (D.rb 1 = M.lmc + 5 ∧ D.rb 2 = M.lc + 4 ∧ D.rb 3 = M.lc + 4 ∧ D.rb 4 = 12) ∧
  (D.cb 1 = M.lc ∧ D.cb 2 = M.lv1 ∧ D.cb 3 = M.l3 + 1 ∧ D.cb 4 = 10) ∧
  ∀ x y,
    D.tab 1 x y = (if M.gamma (32 * (M.mc + x % 2 ^ M.lmc) + x / 2 ^ M.lmc) = some y then 1 else 0) ∧
    D.tab 2 x y = (if M.beta (16 * (x % 2 ^ M.lc) + x / 2 ^ M.lc) = some y then 1 else 0) ∧
    D.tab 3 x y = (if M.alpha (16 * (x % 2 ^ M.lc) + x / 2 ^ M.lc) = some y then 1 else 0) ∧
    D.tab 4 x y = if omegaAt x = some y then 1 else 0

/-- The numbers of the columns of O2 in group 1. They are the numbers below ceil(216 / nc), with nc = 2^(hc - n). -/
def ids₂ : Finset ℕ := range ((216 + 2 ^ (M.hc - M.n) - 1) / 2 ^ (M.hc - M.n))

/-- The numbers of the sent columns of O3 in group 1. They start at 2^(kappa - 1), with one number for each column of
`kept`. -/
def ids₃ : Finset ℕ := Ico (2 ^ (M.kappa - 1)) (2 ^ (M.kappa - 1) + M.kept.length)

end Rm

end Aggregate.Iop.Inner.Any
