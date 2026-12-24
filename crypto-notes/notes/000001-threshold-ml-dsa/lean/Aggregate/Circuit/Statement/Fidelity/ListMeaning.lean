import Aggregate.Circuit.Statement.Fidelity.Join
import Aggregate.Circuit.Statement.Fidelity.LimbsField
import Aggregate.Circuit.Statement.Fidelity.Lists
/-! # Tying a recorded circuit to a term list: statements

This module states what a successful test of a recorded circuit against a term list guarantees. The term list is read
from its plain file form (section 6 of specs/aggregate-proof-system.md), and its entries give the four matrices of
each table. `CheckStmt` says that a passing `check` places the recording in a system at table 0 with the matrices of
the list, for a map of coefficients to `E4` that keeps sums, products and the list's values. The placement comes from
tables of type `Cert` that the test checks, so no statement puts a hypothesis on their source. `InsideStmt` says that
every entry of a term list read from bytes lies within the dimensions of its table and of the stack. -/

namespace Aggregate.Iop.Fidelity.Tie

open Aggregate.Iop.Fields Aggregate.Iop.Placement

/-- `val4` reads a value of the term list, given by four limbs, as an element of `E4`. It passes the four limbs to `of4`
in order. -/
noncomputable def val4 (v : Limbs) : E4 := of4 v.1 v.2.1 v.2.2.1 v.2.2.2

/-- `mats L ty j x y` is the entry of matrix `j` of table `ty` at row `x` and column `y`. It sums the values `e`, read by
`val4`, of all entries of the term list `L` for that table that lie in matrix `j` at row `x` and column `y`. Section 6
of specs/aggregate-proof-system.md builds the matrices from the terms in this way. -/
noncomputable def mats (L : Terms) (ty : ℕ) (j : Fin 4) (x y : ℕ) : E4 :=
  (((L.entries val4 ty).filter fun e => e.sel = j.val ∧ e.row = x ∧ e.col = y).map Entry.e).sum

/-- `layOf S` collects the numbers of the system `S` that the test reads. They are the fields `mu`, `lu`, `nn`, `nb`,
`na`, `mi`, `sl` and `cut` of the layout `S.ly`, then the stack dimensions `S.MU`, `S.M` and `S.lty`. -/
def layOf (S : Sys K E2 E4) : Lay :=
  ⟨S.ly.mu, S.ly.lu, S.ly.nn, S.ly.nb, S.ly.na, S.ly.mi, S.ly.sl, S.ly.cut, S.MU, S.M, S.lty⟩

/-- Converts the recording `s` into the form that the placement premises read. It keeps the plain rows, groups and linear
rows of `s` without their numbers, and it puts each group's right side in its first row. Every unit has `unitA` set to
true, and the count of AND slots is `s.nand`. -/
def recorded (s : Sh E4) : Recorded E4 where
  plain := s.plain.map Prod.snd
  groups := s.grp.map fun r (i : Fin 16) =>
    ((r.2.1.getD i ([], [])).1, (r.2.1.getD i ([], [])).2, if i = 0 then r.2.2 else [])
  lins := s.lin.map Prod.snd
  units := s.ran
  unitA _ := true
  nand := s.nand

/-- `placement P s` is the placement that the tables `P` give to the recording `s`, with 0 wherever a table has no entry.
Words, calls of the permutation and ANDs use their own numbers as indices into `P.wire`, `P.unit` and `P.and`. Item i
of the plain rows, groups or linear rows takes the entry of `P.row`, `P.group` or `P.lin` at the number that the item
carries in `s`, or at 0 if i lies past the end of its list. -/
def placement {C : Type} (P : Cert) (s : Sh C) : Placement where
  wire x := P.wire.getD x 0
  unit u := P.unit.getD u 0
  and n := P.and.getD n 0
  row i := P.row.getD ((s.plain.map Prod.fst).getD i 0) 0
  group i := P.group.getD ((s.grp.map Prod.fst).getD i 0) 0
  lin i := P.lin.getD ((s.lin.map Prod.fst).getD i 0) 0

/-- States that the test `check` is sound for any coefficient type `C` with a map `φ` to E4. The map must keep sums and
products, and it must send each list value to its `val4`. The system `S` must have type 0 and the matrices `mats L`.
If `check` accepts, then `Placed` and `Within` hold for the recording mapped by `φ` under the placement from `P`. The
list's stack also equals `(S.MU, S.M, S.lty)`, and table 0 has dimensions `(S.ly.mu, S.ly.m, 5)`. -/
def CheckStmt : Prop :=
  ∀ (C : Type) [Add C] [Mul C] [DecidableEq C] (val : Limbs → C) (φ : C → E4) (S : Sys K E2 E4)
    (L : Terms) (P : Cert) (s : Sh C), (∀ a b, φ (a + b) = φ a + φ b) → (∀ a b, φ (a * b) = φ a * φ b) →
    (∀ v, φ (val v) = val4 v) → S.ty = 0 → S.Ms = mats L → check val L (layOf S) P s = true →
    Placed S (recorded (s.map φ)) (placement P s) ∧ Within (s.map φ) (recorded (s.map φ)) ∧
      L.stack = (S.MU, S.M, S.lty) ∧ L.dims[0]? = some (S.ly.mu, S.ly.m, 5)

/-- The system bytes in the table `lays` are pairwise distinct. The table lists, in the order of `pins`, each system's
byte with the layout numbers that `layOf` reads of that system. This equality holds for all values of `gm`, of the
matrices `Ms` and of the statement `st`. -/
def LaysStmt : Prop :=
  (lays.map Prod.fst).Nodup ∧ ∀ gm Ms st, lays = pins.map fun p => (p.byte, layOf (p.sys gm Ms st))

/-- States that each list read from bytes keeps every entry of table `ty` inside that table's dimensions. The entry's
matrix index is below 4, its row is below 2^(row bits) and its column is below 2^(column bits). These bits are at most
those of the whole stack, so no entry lies outside the sum that defines the extension Tab of the tables. -/
def InsideStmt : Prop :=
  ∀ (bytes : List UInt8) (L : Terms) (ty : ℕ), read bytes = some L → ∀ e ∈ L.entries val4 ty,
    ∃ d ∈ L.dims[ty]?, e.sel < 4 ∧ e.row < 2 ^ d.2.1 ∧ e.col < 2 ^ d.1 ∧
      d.2.1 ≤ L.stack.2.1 ∧ d.1 ≤ L.stack.1

/-- Suppose that the test `tie` returns true on a system byte, the bytes of a file, placement tables `P` and a recording
`s` with coefficients in `Q`. Then `read` parses the bytes to a term list `L`, and some system in `pins` has that
byte. Take any system in `pins` with that byte, at the matrices `mats L`, with any `gm` and any statement `st`. The
recording, mapped to `E4` by `emb` and put in the form `recorded`, is `Placed` in that system under `placement P s`.
The relation `Within` also holds between the mapped recording and its form `recorded`. -/
def TieStmt : Prop :=
  ∀ (byte : ℕ) (bytes : List UInt8) (P : Cert) (s : Sh Q), tie byte bytes P s = true →
    ∃ L, read bytes = some L ∧ (∃ p ∈ pins, p.byte = byte) ∧ ∀ p ∈ pins, p.byte = byte → ∀ gm st,
      Placed (p.sys gm (mats L) st) (recorded (s.map emb)) (placement P s) ∧
        Within (s.map emb) (recorded (s.map emb))

end Aggregate.Iop.Fidelity.Tie
