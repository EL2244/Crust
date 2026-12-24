import Ml87.Common.Tools.GaussRound
-- A copy of `Common.Tools.GaussHintOne` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # One Gaussian hint on a discrete Gaussian secret: the widths -/
open MeasureTheory ProbabilityTheory Matrix Real
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace Common.Gauss.OneHint

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The widths: `1/a² = 1/p² + 1/sg²` and `sm² = p² - a²`, all positive. -/
structure Widths (p sg a sm : ℝ) : Prop where
  p_pos : 0 < p
  sg_pos : 0 < sg
  a_pos : 0 < a
  sm_pos : 0 < sm
  inv : 1 / a ^ 2 = 1 / p ^ 2 + 1 / sg ^ 2
  sm_sq : sm ^ 2 = p ^ 2 - a ^ 2

namespace Widths
variable {p sg a sm : ℝ} (W : Widths p sg a sm)
include W

lemma a_sq : a ^ 2 = p ^ 2 * sg ^ 2 / (p ^ 2 + sg ^ 2) := by
  have := W.p_pos; have := W.sg_pos; have := W.a_pos
  have h := W.inv
  field_simp at h ⊢
  linarith

theorem sm_sq' : sm ^ 2 = p ^ 4 / (p ^ 2 + sg ^ 2) := by
  have := W.p_pos; have := W.sg_pos
  rw [W.sm_sq, W.a_sq]; field_simp; ring

/-- Completing the square in the exponent. -/
theorem square (s h : ℝ) :
    s ^ 2 / p ^ 2 + (h - s) ^ 2 / sg ^ 2 =
      (s - a ^ 2 / sg ^ 2 * h) ^ 2 / a ^ 2 + (a ^ 2 / sg ^ 2 * h) ^ 2 / sm ^ 2 := by
  have := W.p_pos; have := W.sg_pos
  rw [W.sm_sq', W.a_sq]; field_simp; ring

lemma rho_mul (s h : ℝ) :
    rho p s * rho sg (h - s) = rho a (s - a ^ 2 / sg ^ 2 * h) * rho sm (a ^ 2 / sg ^ 2 * h) := by
  unfold rho
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  have h1 := W.square s h
  have e : ∀ x y : ℝ, -x ^ 2 / (2 * y ^ 2) = -(1 / 2) * (x ^ 2 / y ^ 2) := fun x y => by ring
  rw [e, e, e, e]; linarith

end Widths

/-- Widths exist for every prior and every noise. -/
theorem widths_exist {p sg : ℝ} (hp : 0 < p) (hsg : 0 < sg) :
    Widths p sg (√(1 / p ^ 2 + 1 / sg ^ 2))⁻¹ (p ^ 2 / √(p ^ 2 + sg ^ 2)) := by
  have h1 : 0 < 1 / p ^ 2 + 1 / sg ^ 2 := by positivity
  have h2 : 0 < p ^ 2 + sg ^ 2 := by positivity
  refine ⟨hp, hsg, by positivity, by positivity, ?_, ?_⟩
  · rw [inv_pow, Real.sq_sqrt h1.le, one_div, inv_inv]
  · rw [inv_pow, div_pow, Real.sq_sqrt h1.le, Real.sq_sqrt h2.le]; field_simp; ring

end Common.Gauss.OneHint
