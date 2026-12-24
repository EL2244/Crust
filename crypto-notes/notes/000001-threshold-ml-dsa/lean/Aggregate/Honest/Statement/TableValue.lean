import Aggregate.Circuit.Statement.Fidelity.Lists
/-! # The value of a list of terms at a point

The value is computed term by term, on machine words. This file imports no library, so that tests can be compiled. -/

namespace Aggregate.Honest.Value

open Aggregate.Iop.Fidelity.Tie

variable {C : Type} [Add C] [Mul C] [Zero C] [One C]

/-- `eqTable p n` is an array of 2^n entries. Entry i is the product over b < n of `p b` if bit b of i is set, and of 1 +
`p b` otherwise. In a binary field this is eq(p[0..n], i). -/
def eqTable (p : Nat → C) : Nat → Array C
  | 0 => #[1]
  | n + 1 =>
    let T := eqTable p n
    T.map (· * (1 + p n)) ++ T.map (· * p n)

/-- The point `p` without its first `n` coordinates: coordinate k is coordinate `n` + k of `p`. -/
def from' (n : Nat) (p : Nat → C) : Nat → C := fun k => p (n + k)

/-- The eq tables of one point (col, row, sel, tab). `colHi` holds the weights on the column coordinates from 6 on, `ty`
those on the table coordinates, and `rowHi rb` those on the row coordinates from rb on. `low rb` holds at position
2^12 s + 2^6 r + c the weight eq(sel, s) eq(row[0..rb], r) eq(col[0..6], c). -/
structure Tabs (C : Type) where
  (colHi ty : Array C)
  (low rowHi : Nat → Array C)

/-- The tables of the point `P` for a stack `st` = (MU, MR, count of table coordinates), where `P` lists MU column, MR
row, 2 matrix and then the table coordinates. Each `low rb` has 2^14 entries, and at a position with r >= 2^rb its
entry is a product whose row factor is zero. The tables for rb = 5 and rb = 6 are computed once, and those for any
other rb on demand. -/
def tabs (st : Nat × Nat × Nat) (P : Nat → C) : Tabs C :=
  let col := eqTable P 6
  let sel := eqTable (from' (st.1 + st.2.1) P) 2
  let lo (rb : Nat) :=
    let row := eqTable (from' st.1 P) rb
    ((List.range (2 ^ 14)).map fun x =>
      sel.getD (x / 4096) 0 * row.getD (x / 64 % 64) 0 * col.getD (x % 64) 0).toArray
  let hi (rb : Nat) := eqTable (from' rb (from' st.1 P)) (st.2.1 - rb)
  let (l5, l6, h5, h6) := (lo 5, lo 6, hi 5, hi 6)
  { colHi := eqTable (from' 6 P) (st.1 - 6)
    ty := eqTable (from' (st.1 + st.2.1 + 2) P) st.2.2
    low := fun rb => if rb = 5 then l5 else if rb = 6 then l6 else lo rb
    rowHi := fun rb => if rb = 5 then h5 else if rb = 6 then h6 else hi rb }

variable (val : Limbs → C) (L : Terms) (T : Tabs C)

/-- The value TV of a template `p`, given as rb and a list of entries (position, value index). It is the sum over the
entries of the weight of the position in `T.low` at rb times the element `L.value val` of the value index. A position
outside the table has weight zero. -/
def tplValue (p : Nat × List (Nat × Nat)) : C :=
  let low := T.low p.1
  (p.2.map fun x => low.getD x.1 0 * L.value val x.2).sum

/-- The value of the run of a term `t`, with rb taken from the term's template. It is the sum over i < `t.len` of the
weight in `T.rowHi` at `t.r0` + `t.sr` i times the weight in `T.colHi` at `t.c0` + `t.sc` i. An index outside its
table has weight zero. -/
def runValue (t : Term) : C :=
  let hi := T.rowHi (L.template t).1
  ((List.range t.len).map fun i => hi.getD (t.r0 + t.sr * i) 0 * T.colHi.getD (t.c0 + t.sc * i) 0).sum

/-- The value of the term list `L` at the point `P`, by the formula for Tab in section 6 of specs/aggregate-proof-system.md. It sums over the terms the product
of the eq weight of the term's table, the template's value, the
run's value and the coefficient. Each template is valued once, and a term whose table or template number is out of
range adds a product with the factor zero. -/
def eval (P : Nat → C) : C :=
  let T := tabs L.stack P
  let tv := L.tpls.map (tplValue val L T)
  (L.terms.map fun t => T.ty.getD t.ty 0 * (tv.getD t.tpl 0 * runValue L T t * L.value val t.coef)).sum

end Aggregate.Honest.Value
