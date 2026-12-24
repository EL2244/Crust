import Aggregate.Inner.Statement.LinkMaps
/-! # The arithmetic table of the inner proof: integer rows and true rows

This module defines the data that the arithmetic table of the inner proof uses, namely the shape and wirings of a size
class with the bitmap and the count of used slots, and it reads the regions of O3 (TAU, KP, EH, CLEAR) out of group
1's committed table. It gives the exponent vector of each base, cell, row and link row over the integers, so that a
row holds exactly if its exponents agree, as in sections 6 and 7 of specs/aggregate-inner-proof.md. It then states
when all rows, the check rows, the CLEAR region and the EH region are true, which tests the data must pass, and how
the wirings and omega are stored as pinned tables. It takes the 16 spare slots of the ring digest (section 1 of specs/two-layer-variants.md). The fixed
constants of the specification are written as numbers: 9 coordinates of
F_hf, 16 slots a cell, 32 cells a row, 8 words an entry, a spacing of 40 bits between KP coefficients and 23-bit
limbs. -/

open Finset
open scoped Classical

namespace Aggregate.Iop.Inner

/-- The factors (column, e) of list `k0` of link segment `m`, where a column is pi + 256 side and e is the Frobenius
exponent. List 0 holds the L factors and list 1 the N factors of the table in section 5 of specs/aggregate-inner-proof.md. In list 0, segments 19 to 27 take the
23 factors (256 + 24 (m - 19) + b, b) on `O2`, and in both lists
segments from 28 on have none. -/
def factors (k0 m : ℕ) : List (ℕ × ℕ) :=
  let run (a n e : ℕ) := (List.range n).map fun i => (a + i, e + i)
  if k0 = 0 then
    if m < 5 then run (20 * m) 10 0 ++ [(20 * m + 19, 10)]
    else if m = 5 then [(250, 0), (251, 23)]
    else if m = 6 then (List.range 6).map (fun k => (122 + 24 * k, k)) ++ [(250, 6), (251, 7)]
    else if m < 13 then
      let k := m - 7
      run (100 + 24 * k) 16 5 ++ run (116 + 24 * k) 4 1 ++
        [(120 + 24 * k, 0), (121 + 24 * k, 5), (123 + 24 * k, 21), (244 + k, 22)]
    else if m = 13 then run 252 4 0
    else if m < 19 then run (20 * (m - 14) + 10) 10 0
    else if m < 28 then run (256 + 24 * (m - 19)) 23 0
    else []
  else
    if m < 5 then [8, 7, 3, 0].map fun e => (20 * m + 19, e)
    else if m = 5 then [(251, 13)]
    else if 7 ≤ m ∧ m < 13 then [(244 + (m - 7), 13)]
    else if 14 ≤ m ∧ m < 19 then [(20 * (m - 14) + 19, 0)]
    else []

/-- The column at which row `row` = o + 32 c of `omega` holds a one, if any. The class c gives the list k0 = (c div 16)
mod 2 and the segment (c mod 16) + 16 (c div 32), and the code keeps the factors of that list whose exponent is `ex
o`. Position 24 takes the second such factor and every other position the first. -/
def omegaAt (row : ℕ) : Option ℕ :=
  let o := row % 32
  let c := row / 32
  let l := (factors (c / 16 % 2) (c % 16 + 16 * (c / 32))).filter fun f => f.2 = ex o
  (if o = 24 then l[1]? else l[0]?).map Prod.fst

/-- The data of the arithmetic table besides the proof: `β` is a basis of 64 elements of `K` over GF(2), `n` is nu, `lr0`
is the layout parameter of group 0's table that `planeBit` takes, `hc` is the row bits of a column of group 1 within
one half, `kappa` is the column bits of group 1, `KB` is the bits of a KP coefficient and `grind` is the nonce bits
before the draws of R0. `lr`, `le` and `lc` are the bits of rows, entries and cells, `we` and `wk` are the first rows
of WE and WK, `ck`, `lck`, `mc`, `lmc`, `mult` and `lm` are the first rows and log2 lengths of CK, MC and MULT, `one`
is the row ONE, `wec` is the first cell of WE and `wkc` that of WK where WK lies outside MC, and `nclear` is the count of leading words of CLEAR
that are in use. `gamma`, `beta` and `alpha` are the wirings with `none` for an empty entry, `nItems` and `len` give
the count and lengths in words of the clear items after the n + 1 bits of `s`, `clearAt` gives the offsets of all
clear items with those bits counted first, `kw` lists the offsets of Kw with a word for each half, `bm` is the set of
set offsets and `s` is the count of used slots. -/
structure Rm (K : Type) [Field K] [Algebra (ZMod 2) K] where
  β : Module.Basis (Fin 64) (ZMod 2) K
  (n lr0 hc kappa KB grind : ℕ)
  (lr le lc we wk ck lck mc lmc mult lm one wec wkc nclear : ℕ)
  (gamma beta alpha : ℕ → Option ℕ)
  nItems : ℕ
  (len clearAt : ℕ → ℕ)
  kw : List (ℕ × (Fin 2 → K))
  bm : Finset ℕ
  s : ℕ

namespace Rm
variable {K : Type} [Field K] [Algebra (ZMod 2) K] (M : Rm K)

/-- The difference `lr - lm` between the row bits of the table and the bits of the MULT block. -/
def hb : ℕ := M.lr - M.lm

/-- The address bits of a word of `O3`: 3 word bits, `le` entry bits and 2 region bits. -/
def l3 : ℕ := 3 + M.le + 2

/-- The bits of the group index of `V1` above the MULT bits: the ceiling of log2 of 2^(hb + 1) + 8. -/
def cut : ℕ := Nat.clog 2 (2 ^ (M.hb + 1) + 8)

/-- The index bits of the base table `V1`, namely `lm + cut`. -/
def lv1 : ℕ := M.lm + M.cut

/-- The address bits of CLEAR: the larger of 3 and the ceiling of log2 of `nclear`. -/
def lclear : ℕ := max 3 (Nat.clog 2 M.nclear)

/-- Row `x` lies in the block of `2^l` rows that starts at `first`. -/
def In (first l x : ℕ) : Prop := first ≤ x ∧ x < first + 2 ^ l

/-- The first row of the WK block lies outside the MC block, so the rows of WK carry their own cells. -/
def WkOut : Prop := ¬ In M.mc M.lmc M.wk

/-- The columns (g, w, h) of `O3` that are sent, with g outermost and h innermost. Regions 0 and 2 (TAU, EH) have 5 words
and regions 1 and 3 (KP, CLEAR) have 8. A column is kept if h 2^hc is below 2^lr for TAU and KP, below 2^n for EH, and
if 8 h 2^hc is below `nclear` for CLEAR. -/
def kept : List (ℕ × ℕ × ℕ) :=
  ((List.range 4).flatMap fun g => (List.range (if g % 2 = 0 then 5 else 8)).flatMap fun w =>
    (List.range (2 ^ (M.le - M.hc))).map fun h => (g, w, h)).filter fun x =>
      if x.1 < 2 then x.2.2 * 2 ^ M.hc < 2 ^ M.lr
      else if x.1 = 2 then x.2.2 * 2 ^ M.hc < 2 ^ M.n else x.2.2 * 2 ^ M.hc * 8 < M.nclear

/-- Word `w` of entry `e` of region `g` of `O3` in half `π`, read from group 1's table `b`. A kept column (g, w, e div
2^hc) sits at column 2^(kappa - 1) plus its place in `kept`, and the entry is row 2 (e mod 2^hc) + π. A column that is
not kept reads as zero. -/
def c3 (b : Tab K) (π : Fin 2) (g e w : ℕ) : K :=
  if (g, w, e / 2 ^ M.hc) ∈ M.kept then
    b (2 ^ (M.kappa - 1) + M.kept.idxOf (g, w, e / 2 ^ M.hc)) (2 * (e % 2 ^ M.hc) + π)
  else 0

/-- The limb of half-word `y` of `O3` in half `π`, as a natural number. Half-word `y` is half y mod 2 of the word at
address y div 2, whose region, entry and word are read from that address. -/
noncomputable def limbAt (b : Tab K) (π : Fin 2) (y : ℕ) : ℕ :=
  limb M.β (M.c3 b π (y / 16 / 2 ^ M.le) (y / 16 % 2 ^ M.le) (y / 2 % 8)) (y % 2)

/-- Coordinate `t` of `tau` at row `ρ` in half `π`: the limb of half t mod 2 of word t div 2 of TAU entry `ρ`. -/
noncomputable def tau (b : Tab K) (π : Fin 2) (ρ t : ℕ) : ℕ :=
  limb M.β (M.c3 b π 0 ρ (t / 2)) (t % 2)

/-- Coordinate `t` of `k` at row `ρ` in half `π`: the integer formed by bits 40 t to 40 t + KB - 1 of KP entry `ρ`, read
across its words. -/
noncomputable def kf (b : Tab K) (π : Fin 2) (ρ t : ℕ) : ℕ :=
  ∑ e ∈ range M.KB,
    if (wordNat M.β (M.c3 b π 1 ρ ((40 * t + e) / 64))).testBit ((40 * t + e) % 64) then 2 ^ e else 0

/-- Coordinate `t` of the exponent vector of entry `x` of V1 in half `π`. For x < 2^lr it is `tau` of row x, and for 2^lr
<= x < 2^(lr + 1) it is q_hf times `kf` of row x - 2^lr. From 2^(lr + 1) on, with v = (x div 2^lm) + 1 - 2^(hb + 1),
it is X^v times `tau` of row mult + (x mod 2^lm) modulo X^9 - 2 if v < 9, and zero otherwise. -/
noncomputable def baseVec (b : Tab K) (π : Fin 2) (x t : ℕ) : ℕ :=
  if x < 2 ^ M.lr then M.tau b π x t
  else if x < 2 ^ (M.lr + 1) then prime π * M.kf b π (x - 2 ^ M.lr) t
  else
    let v := x / 2 ^ M.lm + 1 - 2 ^ (M.hb + 1)
    let a := M.mult + x % 2 ^ M.lm
    if v < 9 then (if v ≤ t then M.tau b π a (t - v) else 2 * M.tau b π a (t + 9 - v)) else 0

/-- Coordinate `t` of the exponent vector of cell `c`: the sum over its 16 slots, where `beta` and `alpha` are both
present, of the limb that `alpha` names times the vector of the base that `beta` names. -/
noncomputable def cellVec (b : Tab K) (π : Fin 2) (c t : ℕ) : ℕ :=
  ∑ j ∈ range 16, match M.beta (16 * c + j), M.alpha (16 * c + j) with
    | some x, some y => M.limbAt b π y * M.baseVec b π x t
    | _, _ => 0

/-- Coordinate `t` of the exponent vector of `LT` at row `ρ`: the sum of the vectors of the up to 32 cells that `gamma`
names for that row. -/
noncomputable def ltVec (b : Tab K) (π : Fin 2) (ρ t : ℕ) : ℕ :=
  ∑ i ∈ range 32, match M.gamma (32 * ρ + i) with
    | some c => M.cellVec b π c t
    | none => 0

/-- Coordinate `t` of the exponent vector of the plane root at column `x` and position `u`. For x below 256 it sums `tau`
of row we + 4 j + h over the slots j and quarters h whose plane x of coefficient 64 h + u is set in `a`. For other
columns it sums `tau` of row wk + key over the keys whose bit of `O2` at (u, x - 256) is set in `b`. -/
noncomputable def rootVec (a b : Tab K) (π : Fin 2) (x u t : ℕ) : ℕ :=
  if x < 256 then
    ∑ j ∈ range (2 ^ M.n), ∑ h ∈ range 4,
      if planeBit M.β M.n M.lr0 a j x (64 * h + u) then M.tau b π (M.we + (4 * j + h)) t else 0
  else ∑ key ∈ range (2 ^ M.n),
    if c2Bit M.β M.n M.hc b π key u (x - 256) then M.tau b π (M.wk + key) t else 0

/-- Coordinate `t` of the exponent vector of list `k0` of link row `ρ`, whose segment is ρ div 64 and whose position is ρ
mod 64. Each factor (column, e) adds 2^e times the vector of its plane root, as a Frobenius power of order e does.
Segments without factors give zero. -/
noncomputable def linkVec (a b : Tab K) (π : Fin 2) (k0 ρ t : ℕ) : ℕ :=
  ((factors k0 (ρ / 64)).map fun f => 2 ^ f.2 * M.rootVec a b π f.1 (ρ % 64) t).sum

/-- Row `ρ` of half `π` is true over the integers. For each coordinate t below 9, the vector of its cells plus its L link
vector, plus one at coordinate 0 for the row ONE, equals tau + q_hf k plus its N link vector. -/
def RowTrue (a b : Tab K) (π : Fin 2) (ρ : ℕ) : Prop :=
  ∀ t < 9, M.ltVec b π ρ t + M.linkVec a b π 0 ρ t + (if ρ = M.one ∧ t = 0 then 1 else 0) =
    M.tau b π ρ t + prime π * M.kf b π ρ t + M.linkVec a b π 1 ρ t

/-- Word `w` of clear item `i` in half `π`. Items 0 to `n` are the bits of `s`, top bit first, each with the bit in word 0
and zeros elsewhere. Later items are the words of item i - (n + 1) in `t`. -/
def itemWord (t : Items K) (π : Fin 2) (i w : ℕ) : K :=
  if i ≤ M.n then (if w = 0 ∧ M.s.testBit (M.n - i) then 1 else 0) else t π (i - (M.n + 1)) w

/-- The count of words of clear item `i`: 5 for a bit of `s`, else `len` of the item. -/
def itemLen (i : ℕ) : ℕ := if i ≤ M.n then 5 else M.len (i - (M.n + 1))

/-- The word that CLEAR must hold at offset `j` in half `π`. It sums the word of each clear item that covers `j` from its
`clearAt` offset, and the word of `kw` placed at `j`. -/
def clearWord (t : Items K) (π : Fin 2) (j : ℕ) : K :=
  (∑ i ∈ range (M.n + 1 + M.nItems),
    if M.clearAt i ≤ j ∧ j < M.clearAt i + M.itemLen i then M.itemWord t π i (j - M.clearAt i)
    else 0) + (M.kw.map fun x => if x.1 = j then x.2 π else 0).sum

/-- The slot of the set offset `x`: 16 plus the count of set offsets below `x`. -/
def slotOf (x : ℕ) : ℕ := 16 + (M.bm.filter (· < x)).card

/-- The count `s` of used slots equals 16 plus the number of set offsets in the bitmap `bm`. It is also at most 2^`n`, the
number of slots. -/
def Count : Prop := M.s = 16 + M.bm.card ∧ M.s ≤ 2 ^ M.n

/-- All rows are true, in both halves. Each row below 2^lr satisfies `RowTrue`, and each row of the CK block has `tau`
zero. Each CLEAR word below 2^lclear equals `clearWord`. Each EH entry x below 2^n copies, in its 5 words, TAU entry
we + 4 slotOf(x) if x is a set offset, and is zero otherwise. -/
def Rows (t : Items K) (a b : Tab K) : Prop :=
  ∀ π, (∀ ρ < 2 ^ M.lr, M.RowTrue a b π ρ) ∧
    (∀ ρ, In M.ck M.lck ρ → ∀ u < 9, M.tau b π ρ u = 0) ∧
    (∀ j < 2 ^ M.lclear, M.c3 b π 3 (j / 8) (j % 8) = M.clearWord t π j) ∧
    ∀ x < 2 ^ M.n, ∀ w < 5,
      M.c3 b π 2 x w = if x ∈ M.bm then M.c3 b π 0 (M.we + 4 * M.slotOf x) w else 0

/-- The block of 2^l rows from `first` is aligned to its length and ends within the 2^lr rows. -/
def Block (first l : ℕ) : Prop := 2 ^ l ∣ first ∧ first + 2 ^ l ≤ 2 ^ M.lr

/-- Two aligned blocks share no row: neither first row lies in the other block. -/
def Apart (f l f' l' : ℕ) : Prop := ¬ In f' l' f ∧ ¬ In f l f'

/-- The tests on the shape and wirings of a size class, and on `s` and `bm`, that the proofs use. `sizes` bounds the
dimensions, `KB`, `grind` and the length of `kept`; `blocks` aligns WE, WK, CK, MC and MULT within the rows and puts
ONE below 2^lr; `apart` keeps WE apart from MC and, if `WkOut`, WK apart from WE and MC; `cells` aligns the cells of
WE, and of WK if `WkOut`, within 2^lc. `closed` says that outside MC a row ρ of WE has the one cell wec + (ρ - we) in
slot 0, a row ρ of WK has the one cell wkc + (ρ - wk) in slot 0 if `WkOut`, and other rows have none; `bare` says that
ONE is at least 64 x 28 and that ONE and the rows below 64 x 28 have no cell. `ranges` bounds the wiring entries and
keeps `beta` off the Rk entries, and `stmt` requires s < 2^(n + 1) and each set offset below 2^n. `places` puts the
clear items and the words of `kw` at distinct offsets below `nclear`, with the words of `kw` after every item. -/
structure Ok : Prop where
  sizes : 11 ≤ M.lr ∧ M.lr ≤ M.le ∧ M.hc ≤ M.le ∧ 3 ≤ M.lm ∧ 3 ≤ M.lmc ∧ 4 ≤ M.n ∧
    M.n + 2 ≤ M.lc ∧ M.lclear ≤ M.le + 3 ∧ M.KB ≤ 40 ∧ 1 ≤ M.kappa ∧
    M.kept.length ≤ 2 ^ (M.kappa - 1) ∧ M.grind ≤ 56
  blocks : M.Block M.we (M.n + 2) ∧ M.Block M.wk M.n ∧ M.Block M.ck M.lck ∧ M.Block M.mc M.lmc ∧
    M.Block M.mult M.lm ∧ M.one < 2 ^ M.lr
  apart : Apart M.we (M.n + 2) M.mc M.lmc ∧
    (M.WkOut → Apart M.we (M.n + 2) M.wk M.n ∧ Apart M.wk M.n M.mc M.lmc)
  cells : 2 ^ (M.n + 2) ∣ M.wec ∧ M.wec + 2 ^ (M.n + 2) ≤ 2 ^ M.lc ∧
    (M.WkOut → 2 ^ M.n ∣ M.wkc ∧ M.wkc + 2 ^ M.n ≤ 2 ^ M.lc)
  closed : ∀ ρ, ¬ In M.mc M.lmc ρ → ∀ i < 32, M.gamma (32 * ρ + i) =
    if i = 0 ∧ In M.we (M.n + 2) ρ then some (M.wec + (ρ - M.we))
    else if i = 0 ∧ M.WkOut ∧ In M.wk M.n ρ then some (M.wkc + (ρ - M.wk)) else none
  bare : 64 * 28 ≤ M.one ∧ ∀ ρ, ρ < 64 * 28 ∨ ρ = M.one → ∀ i < 32, M.gamma (32 * ρ + i) = none
  ranges : (∀ i c, M.gamma i = some c → c < 2 ^ M.lc) ∧
    (∀ i y, M.alpha i = some y → y < 2 ^ (M.l3 + 1)) ∧
    ∀ i x, M.beta i = some x → x < 2 ^ M.lv1 ∧ ¬ In (2 ^ M.lr) M.lr x
  stmt : M.s < 2 ^ (M.n + 1) ∧ M.bm ⊆ range (2 ^ M.n)
  places : (∀ i < M.n + 1 + M.nItems, M.clearAt i + M.itemLen i ≤ M.nclear ∧
      (∀ i' < i, M.clearAt i' + M.itemLen i' ≤ M.clearAt i ∨
        M.clearAt i + M.itemLen i ≤ M.clearAt i') ∧
      ∀ x ∈ M.kw, M.clearAt i + M.itemLen i ≤ x.1) ∧
    (M.kw.map Prod.fst).Nodup ∧ ∀ x ∈ M.kw, x.1 < M.nclear

/-- The pinned tables 1 to 4 of `D` are `gamma`, `beta`, `alpha` and omega. Their row bits are lmc + 5, lc + 4, lc + 4 and
11, and their column bits are `lc`, `lv1`, l3 + 1 and 9. Each holds 1 at (x, y) exactly if the entry at place x names
y, and 0 elsewhere. For `gamma` place x is slot x div 2^lmc of row mc + (x mod 2^lmc), for `beta` and `alpha` it is
slot x div 2^lc of cell x mod 2^lc, and for omega the entry is `omegaAt x`. -/
def Wired {E : Type} [Field E] (D : Data E) : Prop :=
  (D.rb 1 = M.lmc + 5 ∧ D.rb 2 = M.lc + 4 ∧ D.rb 3 = M.lc + 4 ∧ D.rb 4 = 11) ∧
  (D.cb 1 = M.lc ∧ D.cb 2 = M.lv1 ∧ D.cb 3 = M.l3 + 1 ∧ D.cb 4 = 9) ∧
  ∀ x y,
    D.tab 1 x y = (if M.gamma (32 * (M.mc + x % 2 ^ M.lmc) + x / 2 ^ M.lmc) = some y then 1 else 0) ∧
    D.tab 2 x y = (if M.beta (16 * (x % 2 ^ M.lc) + x / 2 ^ M.lc) = some y then 1 else 0) ∧
    D.tab 3 x y = (if M.alpha (16 * (x % 2 ^ M.lc) + x / 2 ^ M.lc) = some y then 1 else 0) ∧
    D.tab 4 x y = if omegaAt x = some y then 1 else 0

end Rm

end Aggregate.Iop.Inner
