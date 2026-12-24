import Common.Hardness
/-! # A bound on the mean of the exponential of a quadratic form over a real Gaussian -/
noncomputable section
namespace RimeCapped.Wit
open Finset MeasureTheory ProbabilityTheory Real Matrix

/-- For a symmetric M whose form is at most L times the squared length, with 0 ≤ L and 2 L < 1, over independent standard normal coordinates. -/
def Quadratic : Prop := ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (L : ℝ), Mᵀ = M → (∀ x, x ⬝ᵥ M *ᵥ x ≤ L * (x ⬝ᵥ x)) → 0 ≤ L → 2 * L < 1 →
  ∫⁻ x, .ofReal (exp (x ⬝ᵥ M *ᵥ x)) ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) ≤ .ofReal (exp (M.trace + (M * M).trace / (1 - 2 * L)))
end RimeCapped.Wit
