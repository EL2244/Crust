import Graupel.Proof.Tamper.Strong.Main
/-! # The top theorems on the strong form by points after a tampered key generation -/
namespace Graupel
theorem by_points_after_tampering : Tamper.Strong.Unforgeable := Tamper.Strong.unforgeable
theorem by_points_in_clear_after_tampering : Tamper.Strong.UnforgeableInClear := Tamper.Strong.unforgeableInClear
theorem by_points_answered_after_tampering : Tamper.Strong.UnforgeableAnswered := Tamper.Strong.unforgeableAnswered
theorem by_points_readings_after_tampering : Tamper.Strong.InClear ∧ Tamper.Strong.Wider :=
  ⟨fun _ F T N C A _ => Tamper.Strong.inClear F T N C _ A, fun _ F T N C A _ _ h => Tamper.Strong.wider F T N C h A⟩
theorem by_points_costs_after_tampering : Tamper.Strong.Costs := Tamper.Strong.costs
theorem by_points_named_after_tampering : Tamper.Strong.Names := Tamper.Strong.names
theorem by_points_lifted_after_tampering : Tamper.Strong.Lifted := Tamper.Strong.lifted
theorem by_points_from_standard_after_tampering : Tamper.Strong.FromStandard :=
  Tamper.Strong.fromStandard Tamper.Strong.unforgeable.1 Tamper.Strong.unforgeable.2
end Graupel
