import Sylvanite.Spec.Math.Privacy.Defs
import Sylvanite.Spec.Lemmas.Math.Projection.Theta
/-!
# The guard mask of pi_pk

The centred discrete Gaussian mask of width `σ`, and the Renyi moment for `k` rows and `‖s‖² ≤ F2`.
-/

namespace Sylvanite.Math.Renyi

open ENNReal Finset Projection Privacy PMF

variable {κ : Type} [Fintype κ] [DecidableEq κ]
/-- The centred discrete Gaussian of width `σ` in every coordinate. -/
noncomputable abbrev mask (κ : Type) [Fintype κ] (σ : ℝ) : PMF (κ → ℤ) :=
  dGaussVec (fun _ => σ) 0

/-- The Renyi moment `R_a ^ (a - 1) = (1 - π a (a - 1) F2 / σ²) ^ (-k / 2)` for `k` rows and
`‖s‖² ≤ F2`. -/
noncomputable def maskMoment (k a : ℕ) (σ F2 : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 / √(1 - Real.pi * a * (a - 1) / σ ^ 2 * F2)) ^ k)

end Sylvanite.Math.Renyi
