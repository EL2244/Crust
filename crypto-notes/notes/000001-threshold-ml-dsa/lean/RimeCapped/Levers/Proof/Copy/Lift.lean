import RimeCapped.Proof.Copy.Lift
import RimeCapped.Levers.Statement.Box
/-! # One cell of the tape -/
noncomputable section
namespace RimeCapped.Levers
open Function MeasureTheory Common
open scoped ENNReal

instance (ρ : Row) : IsProbabilityMeasure (tapes ρ) := by unfold tapes; infer_instance
/-- One cell of the tape may be drawn anew. -/
theorem lintegral_cell {ρ : Row} (i : Bool × Fin ρ.Qa) {G : Tape ρ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, G ω ∂tapes ρ = ∫⁻ ω, ∫⁻ a, G (update ω i a) ∂standard ∂tapes ρ := by
  have m : Measurable fun v : Tape ρ × Centre => update v.1 i v.2 := measurable_update'
  rw [← lintegral_prod (fun v : Tape ρ × Centre => G (update v.1 i v.2)) (hG.comp m).aemeasurable, ← lintegral_map hG m, tapes,
    map_update fun _ => standard]
end RimeCapped.Levers
