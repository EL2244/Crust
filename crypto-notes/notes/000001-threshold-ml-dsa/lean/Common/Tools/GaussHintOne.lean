import Common.Tools.GaussRound
/-! # One Gaussian hint on a discrete Gaussian secret: the densities

A secret of width `p` with a hint of noise `sg` has a posterior of width `a`, where `1/a² = 1/p² + 1/sg²`. -/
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

theorem sg_mul_sm : sg * sm = a * p := by
  have := W.p_pos; have := W.sg_pos; have := W.a_pos; have := W.sm_pos
  have h : (sg * sm) ^ 2 = (a * p) ^ 2 := by
    rw [mul_pow, mul_pow, W.sm_sq', W.a_sq]; field_simp
  exact (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp h

theorem sm_le_p : sm ≤ p := by
  have h := W.sm_sq
  have := W.p_pos; have := W.sm_pos
  nlinarith [sq_nonneg a]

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

example : Widths 20 15 12 16 := by constructor <;> norm_num

/-- Widths exist for every prior and every noise. -/
theorem widths_exist {p sg : ℝ} (hp : 0 < p) (hsg : 0 < sg) :
    Widths p sg (√(1 / p ^ 2 + 1 / sg ^ 2))⁻¹ (p ^ 2 / √(p ^ 2 + sg ^ 2)) := by
  have h1 : 0 < 1 / p ^ 2 + 1 / sg ^ 2 := by positivity
  have h2 : 0 < p ^ 2 + sg ^ 2 := by positivity
  refine ⟨hp, hsg, by positivity, by positivity, ?_, ?_⟩
  · rw [inv_pow, Real.sq_sqrt h1.le, one_div, inv_inv]
  · rw [inv_pow, div_pow, Real.sq_sqrt h1.le, Real.sq_sqrt h2.le]; field_simp; ring

/-- The real density of the secret and its hint. -/
noncomputable def pR1 (p sg : ℝ) (s : ℤ) (h : ℝ) : ℝ := dpm p 0 s * phi1 sg (h - s)

/-- The simulated density: a continuous value `e` of width `a`, rounded at width `sm`. -/
noncomputable def pS1 (sg a sm : ℝ) (s : ℤ) (h : ℝ) : ℝ :=
  a ^ 2 / sg ^ 2 * (phi1 a (s - a ^ 2 / sg ^ 2 * h) * dpm sm (s - a ^ 2 / sg ^ 2 * h) s)

lemma pR1_nonneg {p sg : ℝ} (hsg : 0 < sg) (s : ℤ) (h : ℝ) : 0 ≤ pR1 p sg s h :=
  mul_nonneg (dpm_nonneg _ _ _) (phi1_pos hsg _).le

lemma pS1_nonneg {sg a sm : ℝ} (ha : 0 < a) (s : ℤ) (h : ℝ) : 0 ≤ pS1 sg a sm s h :=
  mul_nonneg (by positivity) (mul_nonneg (phi1_pos ha _).le (dpm_nonneg _ _ _))

/-- The exact ratio of the two densities. -/
theorem ratio_exact {p sg a sm : ℝ} (W : Widths p sg a sm) (s : ℤ) (h : ℝ) :
    pR1 p sg s h =
      sg * theta sm (s - a ^ 2 / sg ^ 2 * h) / (a * theta p 0) * pS1 sg a sm s h := by
  have := W.p_pos; have := W.sg_pos; have := W.a_pos; have := W.sm_pos
  have h1 := theta_pos W.p_pos 0
  have h2 := theta_pos W.sm_pos (s - a ^ 2 / sg ^ 2 * h)
  have h3 := W.rho_mul s h
  have h4 : 0 < √(2 * π) := by positivity
  unfold pR1 pS1 dpm phi1
  rw [sub_zero, sub_sub_cancel]
  generalize theta sm (s - a ^ 2 / sg ^ 2 * h) = t at *
  generalize rho a (s - a ^ 2 / sg ^ 2 * h) = x at *
  generalize rho sm (a ^ 2 / sg ^ 2 * h) = y at *
  rw [div_mul_div_comm, h3]
  field_simp

/-- The ratio lies within `(1 + δ)/(1 - δ)` of 1. -/
theorem ratio_mem {p sg a sm α : ℝ} (W : Widths p sg a sm) (hα : 1 ≤ α) (hsm : α ≤ sm) (u : ℝ) :
    sg * theta sm u / (a * theta p 0) ∈
      Set.Icc ((1 - delta α) / (1 + delta α)) ((1 + delta α) / (1 - delta α)) := by
  have := W.p_pos; have := W.sg_pos; have := W.a_pos; have := W.sm_pos
  have hα0 : 0 < α := by linarith
  have h1 := theta_mem hα0 hsm u
  have h2 := theta_mem hα0 (hsm.trans W.sm_le_p) 0
  have h3 := theta_pos W.p_pos 0
  have h4 : 0 < √(2 * π) := by positivity
  have hp := one_add_delta_pos α
  have hq := one_sub_delta_pos hα
  have key := W.sg_mul_sm
  constructor
  · calc (1 - delta α) / (1 + delta α)
        = sg * (sm * √(2 * π) * (1 - delta α)) / (a * (p * √(2 * π) * (1 + delta α))) := by
          rw [← mul_assoc, ← mul_assoc, key]; field_simp
      _ ≤ sg * theta sm u / (a * theta p 0) := by
          have h5 := theta_pos W.sm_pos u
          gcongr; exacts [h1.1, h2.2]
  · calc sg * theta sm u / (a * theta p 0)
        ≤ sg * (sm * √(2 * π) * (1 + delta α)) / (a * (p * √(2 * π) * (1 - delta α))) := by
          gcongr; exacts [h1.2, h2.1]
      _ = (1 + delta α) / (1 - delta α) := by
          rw [← mul_assoc, ← mul_assoc, key]; field_simp

lemma coord_le {p sg a sm α : ℝ} (W : Widths p sg a sm) (hα : 1 ≤ α) (hsm : α ≤ sm) (s : ℤ) (h : ℝ) :
    pR1 p sg s h ≤ (1 + delta α) / (1 - delta α) * pS1 sg a sm s h ∧
      pS1 sg a sm s h ≤ (1 + delta α) / (1 - delta α) * pR1 p sg s h := by
  have hr := ratio_mem W hα hsm (s - a ^ 2 / sg ^ 2 * h)
  have h0 := pS1_nonneg (sg := sg) (sm := sm) W.a_pos s h
  have hp := one_add_delta_pos α
  have hq := one_sub_delta_pos hα
  rw [ratio_exact W]
  refine ⟨mul_le_mul_of_nonneg_right hr.2 h0, ?_⟩
  calc pS1 sg a sm s h
      = (1 + delta α) / (1 - delta α) * ((1 - delta α) / (1 + delta α) * pS1 sg a sm s h) := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr.1 h0) (div_pos hp hq).le

end Common.Gauss.OneHint
