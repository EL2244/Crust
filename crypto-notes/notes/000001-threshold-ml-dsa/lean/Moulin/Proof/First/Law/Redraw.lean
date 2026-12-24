import Mathlib
noncomputable section
namespace Moulin.Base.Law
open Classical Finset
open scoped ENNReal
variable {T X π α δ : Type}

theorem eq_of_mul {μ ν : PMF δ} {c c' : ℝ≥0∞} (h0 : c ≠ 0) (h1 : c ≠ ⊤) (h : ∀ b, c * μ b = c' * ν b) : μ = ν := by
  have e : c = c' := by simpa only [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one] using
    (congrArg (fun f : δ → ℝ≥0∞ => ∑' b, f b) (funext h) : ∑' b, c * μ b = ∑' b, c' * ν b)
  ext b
  exact (ENNReal.mul_right_inj h0 h1).1 (e ▸ h b)

end Moulin.Base.Law
