import LowerBounds.Reject.AnyLaw.Covariance.Statement
/-! # The Gaussian event behind the bound for one piece -/
noncomputable section
namespace LowerBounds.Reject.AnyLaw.Covariance
open MeasureTheory ProbabilityTheory Real Matrix
open scoped ENNReal NNReal

/-- The standard normal distribution on vectors with index `κ`. -/
def normal (κ : Type) [Fintype κ] : Measure (κ → ℝ) := Measure.pi fun _ => gaussianReal 0 1

/-- For a fixed vector `a`, the chance that a standard normal `(g, g₀)` lies in the half-space that points against
`(a + H g, k₂ h)`. The function `Λ` bounds the Laplace transform of the form of `H`. -/
def Event : Prop :=
  ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (H : Matrix κ κ ℝ) (a : κ → ℝ) (K k₁ k₂ ν h : ℝ) (Λ : ℝ → ℝ),
    H.PosSemidef → (∀ g, g ⬝ᵥ H *ᵥ g ≤ h * (g ⬝ᵥ g)) → 0 < h → 0 < K → 0 < k₁ → K < k₂ → depth K / (k₂ - K) ≤ ν →
    (∀ t, 0 ≤ t → ∫ g, exp (-(t * (g ⬝ᵥ H *ᵥ g))) ∂normal κ ≤ Λ t) →
    let l := depth K / (√(a ⬝ᵥ a + (k₂ * h) ^ 2) + k₁ * h)
    ((normal κ).prod (gaussianReal 0 1)).real
        {p | K * √((a + H *ᵥ p.1) ⬝ᵥ (a + H *ᵥ p.1) + (k₂ * h) ^ 2) < -((a + H *ᵥ p.1) ⬝ᵥ p.1 + k₂ * h * p.2)} ≤
      tail K * (min 1 (exp (l * h + (K * l * h) ^ 2 / 8) * Λ l) +
        (tail k₁ + tail (k₂ - K) / tail K + exp ((K * ν) ^ 2 / 8) * √(1 + 2 * ν) * Λ (ν / h)))

end LowerBounds.Reject.AnyLaw.Covariance
