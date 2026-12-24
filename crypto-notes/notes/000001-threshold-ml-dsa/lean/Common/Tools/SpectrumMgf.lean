import Common.Tools.Mean

/-! # A bound on the joint moment generating function of 128 values

A vector of 11 polynomials with independent normal coefficients has, at the 128 pairs of complex roots of `X^256 + 1`, independent
energies `a G₅ + b G₆` for gamma variables of shapes 5 and 6. `Mgf` asks for their joint moment generating function as an upper
bound, up to a factor. -/
noncomputable section
namespace Common.Spectrum
open Finset Real
open scoped ENNReal

/-- The moment generating function of `a G₅ + b G₆`. -/
def gen (a b l : ℝ) : ℝ := (1 - l * a)⁻¹ ^ 5 * (1 - l * b)⁻¹ ^ 6

/-- The values `s` have at most `C` times this function, jointly, for all exponents from `-μ` on. -/
def Mgf {X : Type} (P : PMF X) (s : X → Fin 128 → ℝ) (a b μ : ℝ) (C : ℝ≥0∞) : Prop := ∀ l : Fin 128 → ℝ,
  (∀ j, -μ ≤ l j ∧ l j * a < 1 ∧ l j * b < 1) →
  mean P (fun x => .ofReal (exp (∑ j, l j * s x j))) ≤ C * .ofReal (∏ j, gen a b (l j))
end Common.Spectrum
