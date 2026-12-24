import Potluck.Spec.SingleStatement
/-! Sample values of the statistical terms. -/
namespace Faest

private def noTables (P : Params) : Tables P :=
  ⟨fun _ => 0, 0, .replicate _ 0, .replicate _ 0, .replicate _ 0, .replicate _ 0, .replicate _ 0⟩

private theorem stat_eq (s T b) : Single.stat (faest s T b) = Single.stat (faest s (noTables _) false) := rfl

theorem preStatNumbers : PreStatNumbers := fun s T b => by
  simp only [stat_eq s T b, show (faest s T b).P = s.params from rfl]
  clear T; cases s <;> decide +kernel

end Faest
