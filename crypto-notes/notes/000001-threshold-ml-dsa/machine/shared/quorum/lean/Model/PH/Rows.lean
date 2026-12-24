import Model.PH.Plea
/-! The rows of all parties of a committee. -/
namespace E2E.RO
open Classical Skel E2E
variable {K : Kem1}

def rowsAt (d : Nat) (name : Y) : List (Fin 128) → Prog (RCmd K) (RAns K) (List (Fin 128 × RAns K))
  | [] => .ret []
  | l :: L => .ask (.hear (d, l) name .row) fun a => (rowsAt d name L).map ((l, a) :: ·)
/-- Two rows that came differ on their pair. -/
def Differ (c : Cmt) (r : List (Fin 128 × RAns K)) : Prop :=
  ∃ x ∈ r, ∃ y ∈ r, x.1 ≠ y.1 ∧ x.2 ≠ .quiet ∧ y.2 ≠ .quiet ∧ fpIn c x.1 y.1 x.2 ≠ fpIn c y.1 x.1 y.2
noncomputable def pleadAll (U : Setup) (o : Nat × Y) : Prog (RCmd K) (RAns K) Bool :=
  (rowsAt o.1 o.2 (List.finRange 128)).map fun r => decide (Differ (U.com o.1) r)
end E2E.RO
