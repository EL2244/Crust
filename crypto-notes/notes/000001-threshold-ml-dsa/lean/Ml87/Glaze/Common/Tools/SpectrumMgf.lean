import Ml87.Glaze.Common.Tools.Mean
-- A copy of `Common.Tools.SpectrumMgf` at the constants of ML-DSA-87.
/-! # A bound on the joint moment generating function of 128 values -/
noncomputable section
namespace Common.Spectrum
open Finset Real
open scoped ENNReal

/-- The moment generating function of `a G₇ + b G₈`, for gamma variables of shapes 7 and 8. -/
def gen (a b l : ℝ) : ℝ := (1 - l * a)⁻¹ ^ 7 * (1 - l * b)⁻¹ ^ 8

/-- The values `s` have at most `C` times this function, jointly, for all exponents from `-μ` on. -/
def Mgf {X : Type} (P : PMF X) (s : X → Fin 128 → ℝ) (a b μ : ℝ) (C : ℝ≥0∞) : Prop := ∀ l : Fin 128 → ℝ,
  (∀ j, -μ ≤ l j ∧ l j * a < 1 ∧ l j * b < 1) →
  mean P (fun x => .ofReal (exp (∑ j, l j * s x j))) ≤ C * .ofReal (∏ j, gen a b (l j))
end Common.Spectrum
