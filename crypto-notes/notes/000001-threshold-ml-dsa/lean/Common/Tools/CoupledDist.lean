import Common.Tools.Coupled
import Common.Tools.Renyi
/-! # Couplings along equality are distances and ratios

`Coupled Eq 1 δ p p'` holds exactly when `p` passes `p'` by at most `δ` (the statistical distance), and `Coupled Eq k 0 p p'`
exactly when `RatioLe k p p'`. So bounds proved by couplings read as distances or ratios, and back. -/
noncomputable section
namespace Common
open Classical Function Finset
open scoped ENNReal
variable {α : Type} {k δ : ℝ≥0∞} {p p' : PMF α}

namespace Coupled
theorem of_excess (h : excess p p' ≤ δ) : Coupled Eq 1 δ p p' := fun F F' h1 hF => by
  rw [one_mul]
  exact (mean_le_add_excess p p' h1).trans (add_le_add (mean_mono p' fun a _ => hF a a rfl) h)
theorem excess_le (c : Coupled Eq 1 δ p p') : excess p p' ≤ δ :=
  excess_le_of_means fun φ h1 => by simpa using c φ φ h1 fun a b e => e ▸ le_rfl
theorem of_statDist {ε : ℝ} (h : statDist p p' ≤ ε) : Coupled Eq 1 (.ofReal ε) p p' :=
  of_excess (excess_le_ofReal h)
theorem statDist_le {ε : ℝ} (e : 0 ≤ ε) (c : Coupled Eq 1 (.ofReal ε) p p') : statDist p p' ≤ ε :=
  (statDist_le_iff e).2 c.excess_le
theorem ratioLe (c : Coupled Eq k 0 p p') : RatioLe k p p' :=
  ratioLe_of_means fun φ h1 => by simpa using c φ φ h1 fun a b e => e ▸ le_rfl
end Coupled
theorem coupled_eq_one_iff : Coupled Eq 1 δ p p' ↔ excess p p' ≤ δ := ⟨Coupled.excess_le, Coupled.of_excess⟩
theorem coupled_eq_zero_iff : Coupled Eq k 0 p p' ↔ RatioLe k p p' := ⟨Coupled.ratioLe, Coupled.of_ratio⟩
end Common
