import Sylvanite.Proof.Math.Renyi.Mask
/-!
# Expectation rules

Rules for `Ex` under bind, pure, map, sums and a constant factor.
-/

namespace Sylvanite.Math.Renyi

open ENNReal Projection Privacy PMF

theorem Ex_bind {α β} (p : PMF α) (k : α → PMF β) (f : β → ℝ≥0∞) :
    Ex (p.bind k) f = Ex p fun a => Ex (k a) f := by
  simp only [Ex, PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, mul_assoc]
  exact ENNReal.tsum_comm

theorem Ex_pure {α} (a : α) (f : α → ℝ≥0∞) : Ex (PMF.pure a) f = f a := by
  rw [Ex, tsum_eq_single a] <;> simp +contextual [PMF.pure_apply]

theorem Ex_map {α β} (p : PMF α) (g : α → β) (f : β → ℝ≥0∞) :
    Ex (p.map g) f = Ex p fun a => f (g a) := by
  rw [PMF.map, Ex_bind]; simp only [Function.comp_def, Ex_pure]

theorem Ex_add {α} (p : PMF α) (f g : α → ℝ≥0∞) :
    Ex p (fun a => f a + g a) = Ex p f + Ex p g := by
  simp only [Ex, mul_add, ENNReal.tsum_add]

theorem Ex_mul_const {α} (p : PMF α) (f : α → ℝ≥0∞) (c : ℝ≥0∞) :
    Ex p (fun a => f a * c) = Ex p f * c := by
  simp only [Ex, ← mul_assoc, ENNReal.tsum_mul_right]

end Sylvanite.Math.Renyi
