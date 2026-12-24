import Aggregate.Inner.Statement.Tables
/-! # Packed tables of a size class

This module gives a compact form of the fixed data that the arithmetic table of the inner proof uses (section 6 of specs/aggregate-inner-proof.md). Records of a
fixed width lie 64 to a number, and the numbers lie in a binary tree. The
rows of the blocks that start at `we` and `wk` and their cells follow a formula, one range of cells and one range of
rows are read from records, and all other cells and rows are empty. `Packed.tabs` unpacks this form into the tables of
a size class. -/

namespace Aggregate.Iop.Inner.Tables

/-- A binary tree of natural numbers. A `leaf` holds one number, and a `node` holds a left and a right subtree. -/
inductive Tr
  | leaf (x : ℕ)
  | node (l r : Tr)

/-- The number at index `i` in a tree of depth `d`. Each node goes right if bit `d - 1` of `i` is set and left otherwise,
and the depth then drops by one. A leaf met early gives its number for every index below it. -/
def Tr.get : Tr → ℕ → ℕ → ℕ
  | .leaf x, _, _ => x
  | .node l r, d, i => if i.testBit (d - 1) then r.get (d - 1) i else l.get (d - 1) i

/-- Record `i` of width `w` bits in the tree `t.2` of depth `t.1`. The records lie 64 to a number, so record `i` is the
`w` bits from bit `w * (i % 64)` of number `i / 64`. -/
def record (t : ℕ × Tr) (w i : ℕ) : ℕ := (t.2.get t.1 (i / 64) >>> (w * (i % 64))) % 2 ^ w

/-- The `w` bits of `x` from bit `a` on, read as a number. -/
def fld (x a w : ℕ) : ℕ := (x >>> a) % 2 ^ w

/-- The list `f i, f (i + 1), ..., f (i + k - 1)` of `k` values. -/
def upTo {A : Type} (f : ℕ → A) : ℕ → ℕ → List A
  | _, 0 => []
  | i, k + 1 => f i :: upTo f (i + 1) k

/-- The fields `n` (nu), `nq`, `hc`, `KB`, `grind`, `lr`, `le`, `lc`, `we`, `wk`, `ck`, `mc`, `lmc`, `mult`, `lm`, `one`,
`wec`, `wkc`, `nclear`, `kw0` and `rankWE` hold the parameters of one size class, and `kw` holds its list of triples
of numbers; `tabs` copies them all unchanged. The fields `wkCell`, `weHi`, `weLo`, `r64`, `r128`, `r192`, `wkHi` and
`wkLo` fix the cells that follow a formula, while `c0`, `nc` give the first listed cell and the count of listed cells,
and `r0`, `nr` do the same for rows. Each of `cellTr`, `slotTr`, `rowTr`, `listTr` and `placeTr` holds a depth and a
tree of records: cells (76 bits), pairs inside a cell (38 bits), rows (77 bits), cell numbers (16 bits) and placements
(16 bits). -/
structure Packed where
  (n nq hc KB grind lr le lc we wk ck mc lmc mult lm one wec wkc nclear kw0 rankWE : ℕ)
  (wkCell weHi weLo r64 r128 r192 wkHi wkLo c0 nc r0 nr : ℕ)
  (cellTr slotTr rowTr listTr placeTr : ℕ × Tr)
  kw : List (ℕ × ℕ × ℕ)

namespace Packed
variable (P : Packed)

/-- Cell `wec` + 4 j + h (j < 2^n, h < 4) is the `prod` with arguments (`weHi` + j div 2^(n/2), `weLo` + 16 (j mod
2^(n/2)), 1) at h = 0 and (`r64`, `r128` or `r192`, 16 (`we` + 4 j), 1) at h = 1, 2, 3; outside that block, cell
`wkCell` + j (j < 2^n) has the form of h = 0 with `wkHi` and `wkLo`. Outside both blocks, cell `c0` + i (i < `nc`)
reads the 76-bit record i of `cellTr`, whose value mod 4 picks a `prod` (1), a `scal` on an arithmetic run of pairs
(2), or a `scal` on a run of 38-bit records of `slotTr` (0 or 3). Every other cell is the empty `scal`. -/
def cell (c : ℕ) : Cell :=
  if P.wec ≤ c ∧ c < P.wec + 2 ^ (P.n + 2) then
    let j := (c - P.wec) / 4
    let h := (c - P.wec) % 4
    if h = 0 then .prod (P.weHi + j / 2 ^ (P.n / 2)) (P.weLo + 16 * (j % 2 ^ (P.n / 2))) 1
    else .prod (if h = 1 then P.r64 else if h = 2 then P.r128 else P.r192) (16 * (P.we + 4 * j)) 1
  else if P.wkCell ≤ c ∧ c < P.wkCell + 2 ^ P.n then
    .prod (P.wkHi + (c - P.wkCell) / 2 ^ (P.n / 2)) (P.wkLo + 16 * ((c - P.wkCell) % 2 ^ (P.n / 2))) 1
  else if P.c0 ≤ c ∧ c < P.c0 + P.nc then
    strict (record P.cellTr 76 (c - P.c0)) fun x =>
    if x % 4 = 1 then .prod (fld x 2 16) (fld x 18 22) (fld x 40 4)
    else if x % 4 = 2 then .scal (upTo (fun u =>
      (fld x 2 16 + fld x 44 16 * u, fld x 18 22 + fld x 60 16 * u)) 0 (fld x 40 4))
    else .scal (upTo (fun u => (fld (record P.slotTr 38 u) 0 16, fld (record P.slotTr 38 u) 16 22))
      (fld x 2 16) (fld x 40 4))
  else .scal []

/-- The list of cells of row `ρ`. A row of block `WE` or `WK` has the one cell at the same offset in its cell block. A
listed row reads its 77-bit record: if bit 38 is zero its cells form an arithmetic run (start, step, count), and
otherwise they are a run of 16-bit records of the list tree; every other row has no cell. -/
def cells (ρ : ℕ) : List ℕ :=
  if P.we ≤ ρ ∧ ρ < P.we + 2 ^ (P.n + 2) then [P.wec + (ρ - P.we)]
  else if P.wk ≤ ρ ∧ ρ < P.wk + 2 ^ P.n then [P.wkCell + (ρ - P.wk)]
  else if P.r0 ≤ ρ ∧ ρ < P.r0 + P.nr then
    strict (record P.rowTr 77 (ρ - P.r0)) fun x =>
    if fld x 38 1 = 0 then upTo (fun u => fld x 0 16 + fld x 16 16 * u) 0 (fld x 32 6)
    else upTo (record P.listTr 16) (fld x 0 16) (fld x 32 6)
  else []

/-- The label of row `ρ`, read from bits 39 to 76 of its row record. It is `none` if the row is not listed or its 5-bit
field at bit 39 is zero. Otherwise it holds the four fields of 5, 12, 9 and 12 bits from bits 39, 44, 56 and 65. -/
def label (ρ : ℕ) : Option (ℕ × ℕ × ℕ × ℕ) :=
  if P.r0 ≤ ρ ∧ ρ < P.r0 + P.nr then
    strict (record P.rowTr 77 (ρ - P.r0)) fun x =>
    if fld x 39 5 = 0 then none else some (fld x 39 5, fld x 44 12, fld x 56 9, fld x 65 12)
  else none

/-- The tables of the size class, unpacked from this form. It copies the numeric parameters and `kw`, and takes `cells`,
`cell` and `label` from above. The placement of entry `i` is the 16-bit record `i` of the placement tree. -/
def tabs : Tabs :=
  ⟨P.n, P.nq, P.hc, P.KB, P.grind, P.lr, P.le, P.lc, P.we, P.wk, P.ck, P.mc, P.lmc, P.mult, P.lm,
    P.one, P.wec, P.wkc, P.nclear, P.kw0, P.rankWE, P.cells, P.cell, P.label,
    record P.placeTr 16, P.kw⟩

end Packed

/-- `allFrom f k a` is a Boolean test that `f` holds at every index from `a` to a + 2^k - 1. It splits the range into two
halves of 2^(k-1) indices and tests each half in turn. -/
def allFrom (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, a => f a
  | k + 1, a => allFrom f k a && strict (a + 2 ^ k) (allFrom f k)

theorem allFrom_spec {f : ℕ → Bool} : ∀ {k a : ℕ}, allFrom f k a = true →
    ∀ x, a ≤ x → x < a + 2 ^ k → f x = true
  | 0, a, h, x, h1, h2 => by rwa [show x = a by omega]
  | k + 1, a, h, x, h1, h2 => by
    rw [allFrom, strict_eq, Bool.and_eq_true] at h
    rw [pow_succ] at h2
    rcases lt_or_ge x (a + 2 ^ k) with c | c
    · exact allFrom_spec h.1 x h1 c
    · exact allFrom_spec h.2 x c (by omega)

/-- `UpTo f a m` states that `f` returns true at every index `x` with a <= x < m. -/
def UpTo (f : ℕ → Bool) (a m : ℕ) : Prop := ∀ x, a ≤ x → x < m → f x = true

theorem UpTo.start (f : ℕ → Bool) (a : ℕ) : UpTo f a a := fun _ h h' => absurd h' (not_lt.2 h)

theorem UpTo.more {f : ℕ → Bool} {a m k : ℕ} (h : UpTo f a m) (h' : allFrom f k m = true) :
    UpTo f a (m + 2 ^ k) := fun x h1 h2 =>
  (lt_or_ge x m).elim (h x h1) fun c => allFrom_spec h' x c h2

theorem UpTo.join {f : ℕ → Bool} {a m b : ℕ} (h : UpTo f a m) (h' : UpTo f m b) : UpTo f a b :=
  fun x h1 h2 => (lt_or_ge x m).elim (h x h1) fun c => h' x c h2

end Aggregate.Iop.Inner.Tables
