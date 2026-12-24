import NistP.SmallBase.Math.Chains
/-! # The tables of a chain -/
namespace NistP.SmallBase
variable {C : Curve}

/-- Entry e of table m: the top tooth, and the others with the signs of the bits of e -/
def Chain.entry (h : Chain) (P : C.Point) (m e : ℕ) : C.Point :=
  tableF (fun v => 2 ^ (h.gap C.bits * m + v) • P) (2 ^ (h.gap C.bits * m + (h.teeth - 1)) • P) (h.teeth - 1) e
/-- The tables t hold all entries over F. -/
def Chain.Tabled (h : Chain) (F : C.F) (P : C.Point) (t : List (List (C.F × C.F))) : Prop :=
  ∀ m < h.tables, Holds F (h.entry P m) (2 ^ (h.teeth - 1)) (t.getD m [])

end NistP.SmallBase
