import Aggregate.Inner.Statement.TableData
import Aggregate.Unregistered.Statement.Inner.Eqs
import Aggregate.Unregistered.Statement.Inner.Rows
/-! # Fixed data of the arithmetic table for unregistered keys

This module defines the fixed data of the arithmetic table of one size class of the inner proof for unregistered keys.
`Tabs` holds the data in decoded form, and `Packed` holds them as formulas and records of fixed width. `Tabs.rm` turns
the decoded data into the parameters, the wirings `gamma`, `beta`, `alpha` and the clear data that the verifier of the
table takes. The table is that of section 6 of specs/aggregate-inner-proof.md, with the block WA and the parameters
of section 5 of specs/unregistered-keys.md. -/

namespace Aggregate.Iop.Inner.Any.Pin

open Aggregate.Iop.Inner.Tables (Cell Tr record fld upTo strict)

/-- The decoded fixed data of one size class, whose numbers are nu (`n`), the count of queries to the table of slot
matrices (`nq`), the parameters `hc`, `KB`, `grind`, `lr`, `le`, `lc`, `nclear`, the first rows of the blocks (`we`,
`wk`, `wa`, `ck`, `mc`, `mult`), the base-2 logarithms `lmc` and `lm` of the row counts of MC and MULT, the row `one`,
and the first cells `wec`, `wkc`, `wac`. `cells` lists the cells of a row, `cell` gives the content of a cell, `place`
gives the offset of each clear item, and `kw` lists the constant words of the clear region, each as its offset and its
value in half 0 and in half 1. `label` (a tag, two indices and a rank, for some rows), `kw0` and `rankWE` are extra
data that `rm` does not read. -/
structure Tabs where
  (n nq hc KB grind lr le lc we wk wa ck mc lmc mult lm one wec wkc wac nclear kw0 rankWE : ℕ)
  cells : ℕ → List ℕ
  cell : ℕ → Cell
  label : ℕ → Option (ℕ × ℕ × ℕ × ℕ)
  place : ℕ → ℕ
  kw : List (ℕ × ℕ × ℕ)

namespace Tabs
variable (T : Tabs)

/-- The entry of the wiring `beta` at slot `j` of a cell: an index into the table V1 of bases, or `none` for an empty
slot. A product cell on row `a` has the index `a` at slot 0 and, at slots `j` from 1 to 8, the index a - mult + 2^lm
(2^(lr - lm + 1) + j - 1) of the base B_j of section 6 of specs/aggregate-inner-proof.md; its later slots are empty.
A cell given by a list of pairs has the first component of pair `j`, if that pair exists. -/
def beta : Cell → ℕ → Option ℕ
  | .prod a _ _, j => if j = 0 then some a else if j < 9 then
      some (a - T.mult + 2 ^ T.lm * (2 ^ (T.lr - T.lm + 1) + j - 1)) else none
  | .scal l, j => l[j]?.map Prod.fst

/-- The entry of the wiring `alpha` at slot `j` of a cell: the half-word of O3 that holds the exponent, or `none` for an
empty slot. A product cell with start `y` and step `d` has y + d j at slots `j` below 9, and its later slots are
empty. A cell given by a list of pairs has the second component of pair `j`, if that pair exists. -/
def alpha : Cell → ℕ → Option ℕ
  | .prod _ y d, j => if j < 9 then some (y + d * j) else none
  | .scal l, j => l[j]?.map Prod.snd

/-- The data of the arithmetic table's verifier for the tables `T`, a basis `β` of `K` over GF(2) and the count `s` that
the start of the inner proof absorbs. Entry `i` of `gamma` is cell i mod 32 of row i div 32, entry `i` of `beta` or
`alpha` is slot i mod 16 of cell i div 16, and `wordOf β` reads each value of `kw` as an element of `K`. Three values
are the same in each size class: `lr0` is 10, group 1 of the opening has `kappa` = 7 column bits, and `lck` = 2 gives
the block CK four rows. -/
noncomputable def rm {K : Type} [Field K] [Algebra (ZMod 2) K] (β : Module.Basis (Fin 64) (ZMod 2) K) (s : ℕ) :
    Rm K where
  β := β
  n := T.n
  lr0 := 10
  hc := T.hc
  kappa := 7
  KB := T.KB
  grind := T.grind
  lr := T.lr
  le := T.le
  lc := T.lc
  we := T.we
  wk := T.wk
  wa := T.wa
  ck := T.ck
  lck := 2
  mc := T.mc
  lmc := T.lmc
  mult := T.mult
  lm := T.lm
  one := T.one
  wec := T.wec
  wkc := T.wkc
  wac := T.wac
  nclear := T.nclear
  gamma i := (T.cells (i / 32))[i % 32]?
  beta i := T.beta (T.cell (i / 16)) (i % 16)
  alpha i := alpha (T.cell (i / 16)) (i % 16)
  nItems := nItems T.n T.nq
  len := itemLen T.n T.nq
  clearAt := T.place
  kw := T.kw.map fun x => (x.1, fun π => wordOf β (if π = 0 then x.2.1 else x.2.2))
  s := s

end Tabs

/-- The fixed data of one size class in packed form, with the numbers `n` to `rankWE` and the list `kw` as in `Tabs`. The
cells of WE, WK and WA follow formulas on the rows `r64`, `r128`, `r192` (for r^64, r^128, r^192), `w1` (for wr), `w2`
(the first of the consecutive rows for wr^2 and higher powers) and `zero` (for the value zero), while records describe
the `nc` cells from `c0` on and the `nr` rows from `r0` on. The stores of records hold the rows of eq factors
(`facTr`), the cells (`cellTr`), the listed slots of cells (`slotTr`), the rows with their labels (`rowTr`), the
listed cells of rows (`listTr`) and the offsets of clear items (`placeTr`). -/
structure Packed where
  (n nq hc KB grind lr le lc we wk wa ck mc lmc mult lm one wec wkc wac nclear kw0 rankWE : ℕ)
  (r64 r128 r192 w1 w2 zero c0 nc r0 nr : ℕ)
  (facTr cellTr slotTr rowTr listTr placeTr : ℕ × Tr)
  kw : List (ℕ × ℕ × ℕ)

namespace Packed
variable (P : Packed)

/-- The row for entry `x` of table `g` of eq values on n div 2 coordinates. It is the 16-bit record g 2^(n div 2) + x of
`facTr`. Tables 0 and 1 serve the cells of WE, and tables 2 and 3 serve those of WK. -/
def fac (g x : ℕ) : ℕ := record P.facTr 16 (g * 2 ^ (P.n / 2) + x)

/-- The row for the power wr^k of the ring check's challenge wr. It is `one` for k = 0, `w1` for k = 1, and w2 + (k - 2)
otherwise. -/
def wRow (k : ℕ) : ℕ := if k = 0 then P.one else if k = 1 then P.w1 else P.w2 + (k - 2)

/-- The content of cell `c`, by the first range that holds `c`, and the empty cell if none does. Cell wec + 4 j + h
multiplies the rows `fac 0` and `fac 1` at the high and low parts of j if h = 0, and else the row for r^(64 h) by row
we + 4 j; cell wkc + x multiplies the rows `fac 2` and `fac 3` at the high and low parts of x; cell wac + 8 j + k
multiplies row `wRow k` by row we + 4 j if 16 <= j and k < 6, and else row `one` by row `zero`. A cell in c0..c0 + nc
comes from a 76-bit record of `cellTr`, whose low two bits choose a product cell (1), a list of pairs in arithmetic
progression (2), or else a run of 38-bit pairs of `slotTr`. -/
def cell (c : ℕ) : Cell :=
  if P.wec ≤ c ∧ c < P.wec + 2 ^ (P.n + 2) then
    let j := (c - P.wec) / 4
    let h := (c - P.wec) % 4
    if h = 0 then .prod (P.fac 0 (j / 2 ^ (P.n / 2))) (16 * P.fac 1 (j % 2 ^ (P.n / 2))) 1
    else .prod (if h = 1 then P.r64 else if h = 2 then P.r128 else P.r192) (16 * (P.we + 4 * j)) 1
  else if P.wkc ≤ c ∧ c < P.wkc + 2 ^ P.n then
    .prod (P.fac 2 ((c - P.wkc) / 2 ^ (P.n / 2))) (16 * P.fac 3 ((c - P.wkc) % 2 ^ (P.n / 2))) 1
  else if P.wac ≤ c ∧ c < P.wac + 2 ^ (P.n + 3) then
    if 16 ≤ (c - P.wac) / 8 ∧ (c - P.wac) % 8 < 6 then
      .prod (P.wRow ((c - P.wac) % 8)) (16 * (P.we + 4 * ((c - P.wac) / 8))) 1
    else .prod P.one (16 * P.zero) 1
  else if P.c0 ≤ c ∧ c < P.c0 + P.nc then
    strict (record P.cellTr 76 (c - P.c0)) fun x =>
    if x % 4 = 1 then .prod (fld x 2 16) (fld x 18 22) (fld x 40 4)
    else if x % 4 = 2 then .scal (upTo (fun u =>
      (fld x 2 16 + fld x 44 16 * u, fld x 18 22 + fld x 60 16 * u)) 0 (fld x 40 4))
    else .scal (upTo (fun u => (fld (record P.slotTr 38 u) 0 16, fld (record P.slotTr 38 u) 16 22))
      (fld x 2 16) (fld x 40 4))
  else .scal []

/-- The list of cells of row `ρ`, by the first range that holds `ρ`, and the empty list if none does. A row of WE, WK or
WA has one cell, at the same distance from `wec`, `wkc` or `wac` as the row from the start of its block. A row in
r0..r0 + nr comes from a 77-bit record of `rowTr`, which gives an arithmetic progression of cells if bit 38 is 0, and
else a run of 16-bit records of `listTr`. -/
def cells (ρ : ℕ) : List ℕ :=
  if P.we ≤ ρ ∧ ρ < P.we + 2 ^ (P.n + 2) then [P.wec + (ρ - P.we)]
  else if P.wk ≤ ρ ∧ ρ < P.wk + 2 ^ P.n then [P.wkc + (ρ - P.wk)]
  else if P.wa ≤ ρ ∧ ρ < P.wa + 2 ^ (P.n + 3) then [P.wac + (ρ - P.wa)]
  else if P.r0 ≤ ρ ∧ ρ < P.r0 + P.nr then
    strict (record P.rowTr 77 (ρ - P.r0)) fun x =>
    if fld x 38 1 = 0 then upTo (fun u => fld x 0 16 + fld x 16 16 * u) 0 (fld x 32 6)
    else upTo (record P.listTr 16) (fld x 0 16) (fld x 32 6)
  else []

/-- The label of row `ρ`, read from bits 39..77 of its record in `rowTr` as four fields of 5, 12, 9 and 12 bits: a tag,
two indices and a rank. A row outside r0..r0 + nr has no label, and neither has a row whose tag is 0. -/
def label (ρ : ℕ) : Option (ℕ × ℕ × ℕ × ℕ) :=
  if P.r0 ≤ ρ ∧ ρ < P.r0 + P.nr then
    strict (record P.rowTr 77 (ρ - P.r0)) fun x =>
    if fld x 39 5 = 0 then none else some (fld x 39 5, fld x 44 12, fld x 56 9, fld x 65 12)
  else none

/-- The decoded form of the packed data `P`. It copies the numbers `n` to `rankWE` and the list `kw`, and takes `cells`,
`cell` and `label` from the decoders of the same names. The offset of clear item `i` is the 16-bit record `i` of
`placeTr`. -/
def tabs : Tabs :=
  ⟨P.n, P.nq, P.hc, P.KB, P.grind, P.lr, P.le, P.lc, P.we, P.wk, P.wa, P.ck, P.mc, P.lmc, P.mult, P.lm,
    P.one, P.wec, P.wkc, P.wac, P.nclear, P.kw0, P.rankWE, P.cells, P.cell, P.label,
    record P.placeTr 16, P.kw⟩

end Packed

end Aggregate.Iop.Inner.Any.Pin
