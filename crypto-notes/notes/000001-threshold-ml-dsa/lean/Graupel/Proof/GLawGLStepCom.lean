import Graupel.Statement.RejectionAbstract
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset

set_option linter.unusedSectionVars false

namespace Mldsa.LawG.Lb

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J] {Y : Layout ι J}
variable {V Λ Ξ : Type} [Fintype Λ] [Fintype Ξ]

theorem _root_.Graupel.Rejection.Abstract.FairWithin.mono {S : Source Ξ ι} {A : Tests Y V Λ Ξ} {zt : J → V → Λ → (ι → ℝ) → ℝ}
    {ρ bb Smax cap gb cb ρ0 η ρ1 zs zh res gb' cb' ρ0' η' ρ1' zs' zh' res' : ℝ}
    (h : FairWithin S ρ bb Smax cap gb cb ρ0 η ρ1 zs zh res A zt) (hgb : gb ≤ gb') (hcb : cb ≤ cb')
    (hρ0 : ρ0 ≤ ρ0') (hη : η ≤ η') (hρ1 : ρ1 ≤ ρ1') (hzs : zs ≤ zs') (hzh : zh ≤ zh') (hres : res ≤ res')
    (hres0 : 0 ≤ res) : FairWithin S ρ bb Smax cap gb' cb' ρ0' η' ρ1' zs' zh' res' A zt where
  v_le := h.v_le
  P0_pos := h.P0_pos
  P0_sum := h.P0_sum
  g_pos := h.g_pos
  g_le j a l := (h.g_le j a l).trans hgb
  c_le j a l := (h.c_le j a l).trans hcb
  pa_nonneg := h.pa_nonneg
  pr_nonneg := h.pr_nonneg
  total := h.total
  window j a l ξ hc hw := by
    refine (h.window j a l ξ hc hw).trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · exact add_le_add hρ0 (mul_le_mul_of_nonneg_right hη (abs_nonneg _))
    · have := h.P0_pos j a l; have := h.g_pos j a l; positivity
  above_le j a l ξ hc hw := by
    refine (h.above_le j a l ξ hc hw).trans (mul_le_mul_of_nonneg_left ?_ (h.P0_pos j a l).le)
    have := h.g_pos j a l
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  above_ge j a l ξ hc hw := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (h.P0_pos j a l).le) (h.above_ge j a l ξ hc hw)
    have e : Real.exp Smax ≤ Real.exp (A.theta ρ j a (S.x ξ)) := Real.exp_le_exp.2 hw.le
    have := h.g_pos j a l
    have k1 := mul_le_mul_of_nonneg_right hgb (by linarith : (0:ℝ) ≤ Real.exp (A.theta ρ j a (S.x ξ)) - Real.exp Smax)
    have k2 := mul_le_mul_of_nonneg_right hρ1 (by positivity : (0:ℝ) ≤ A.g j a l * Real.exp Smax)
    linarith
  zt_meas := h.zt_meas
  zt_dep := h.zt_dep
  zt_le j a l y := (h.zt_le j a l y).trans hzs
  zt_sum := h.zt_sum
  zt_res j a := (h.zt_res j a).trans (pow_le_pow_left₀ hres0 hres 2)
  label j a l ξ hc := (h.label j a l ξ hc).trans (mul_le_mul_of_nonneg_right hzh (h.P0_pos j a l).le)

namespace LStepP

lemma gam_iv {g bb w G : ℝ} (hg0 : 0 < g) (hg : g ≤ G) (hG1 : G < 1) (hbb0 : 0 ≤ bb) (hw : bb ≤ w) :
    g * bb / (1 - g) ≤ w * G / (1 - G) := by
  have h1 : 0 < 1 - g := by linarith
  have h2 : 0 < 1 - G := by linarith
  rw [div_le_div_iff₀ h1 h2]
  have k1 : g * (1 - G) ≤ G * (1 - g) := by linarith [show g * (1 - G) - G * (1 - g) = g - G by ring]
  have k2 := mul_le_mul_of_nonneg_left k1 hbb0
  have k3 := mul_le_mul_of_nonneg_left hw (by nlinarith : (0:ℝ) ≤ G * (1 - g))
  nlinarith

end LStepP

end Mldsa.LawG.Lb
