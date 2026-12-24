import Sylvanite.Spec.Lemmas.Math.Projection.Defs
/-!
# Masked modular projection: definitions

Notation of the paper's projection lemma. Lengths are measured in units of the norm bound `B`,
so the modulus becomes the real period `c = q / B`.
-/

namespace Sylvanite.Math.Projection

open Real Finset

/-- Fourier coefficients of `theta t c`. -/
noncomputable def coef (t c : ℝ) (m : ℤ) : ℝ := √(π / t) / c * exp (-(π * m) ^ 2 / (t * c ^ 2))

/-- The one-coordinate bound `∑ c_m (cos² (π m u / c)) ^ p`. -/
noncomputable def gsum (t c u p : ℝ) : ℝ :=
  ∑' m : ℤ, coef t c m * (cos (π * m * u / c) ^ 2) ^ p

/-- `μ` bounds every one-coordinate sum, for every period `c' ≥ c`. -/
def Good (t c μ : ℝ) : Prop :=
  ∀ c' u : ℝ, c ≤ c' → 0 < u → u ≤ c' / 2 → gsum t c' u (max 1 (1 / u ^ 2)) ≤ μ

end Sylvanite.Math.Projection
