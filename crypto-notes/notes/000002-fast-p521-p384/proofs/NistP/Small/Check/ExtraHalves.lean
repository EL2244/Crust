import NistP.SmallBase.Check.Rows
/-! # Combs whose teeth are any six points, on lists -/
namespace NistP.SmallBase.Ops
variable {α : Type} (A : Ops α)

/-- once_from: from the states of the teeth in their order and of the start, the entries, the start, and (F², F³). -/
def onceFrom (ps : List (Plane α)) (f : α) : List (α × α) × (α × α) × (α × α) :=
  let c := A.common3 (ps.map A.exit3 ++ [((A.zero, A.zero), f)])
  let r := (A.made Plan.six (c.1.take 6) [A.nth c.1 6, c.2]).headD ([], [])
  (r.1, A.nth r.2 0, A.nth r.2 1)

/-- The states that `bases` keeps for one point: n teeth, c columns apart, and behind those of the first point the start, twice. -/
def share (c n : Nat) (first : Bool) (p : Plane α) : List (Plane α) :=
  if first then p :: A.chain c (n - 1) (A.doubles (c - 1) (A.double p)) ++ [A.double p, A.double p] else A.chain c n p

end NistP.SmallBase.Ops
