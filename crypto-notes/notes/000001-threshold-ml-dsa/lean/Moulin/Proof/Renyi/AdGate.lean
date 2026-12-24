import Moulin.Model.Renyi.Adaptive

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

namespace Moulin.Proof.Renyi.Ad

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {J : Type} [Fintype J] [DecidableEq J] {V : Type} {Y : Layout ι J}

theorem Gate.mono {ρ bb Smax cap gb cb ρ0 cap' gb' cb' : ℝ} {A : Acts Y V}
    (h : Gate ρ bb Smax cap gb cb ρ0 A) (hcap : cap' ≤ cap) (hgb : gb ≤ gb') (hcb : cb ≤ cb') :
    Gate ρ bb Smax cap' gb' cb' ρ0 A where
  v_le := h.v_le
  g_pos := h.g_pos
  g_le j a := (h.g_le j a).trans hgb
  c_le j a := (h.c_le j a).trans hcb
  nonneg := h.nonneg
  le_one := h.le_one
  window j a x hc hS := h.window j a x (hc.trans hcap) hS
  above_le j a x hc hS := h.above_le j a x (hc.trans hcap) hS
  above_ge j a x hc hS := by
    have h2 := h.above_ge j a x (hc.trans hcap) hS
    have h3 : Real.exp Smax ≤ Real.exp (A.S ρ j a x) := Real.exp_le_exp.2 hS.le
    nlinarith [mul_le_mul_of_nonneg_right hgb (sub_nonneg.2 h3)]

end Moulin.Proof.Renyi.Ad
