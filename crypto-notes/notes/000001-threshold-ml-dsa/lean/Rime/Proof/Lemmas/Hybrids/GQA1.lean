import Rime.Proof.Lemmas.Hints.Meas
import Rime.Proof.Lemmas.Renyi.Resp

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal

namespace Rime.Lemmas.Renyi.Resp

theorem Psi_le_sqD {a L : ℝ} (ha : 2 ≤ a) (hL0 : 0 ≤ L) (hL1 : L ≤ 1) :
    Psi a L ≤ a ^ 2 * (1 - L) ^ 2 / 2 := by
  set φ : ℝ → ℝ := fun L => a * (a - 1) * (1 - L) ^ 2 / 2 - Psi a L with hφ
  have hcont : ContinuousOn φ (Icc 0 1) := by
    have : Continuous fun L : ℝ => L ^ a := Real.continuous_rpow_const (by linarith)
    unfold Psi at hφ
    rw [hφ]
    fun_prop
  have hder : ∀ L ∈ interior (Icc (0 : ℝ) 1), HasDerivAt φ
      (-(a * (a - 1) * (1 - L)) - (a * L ^ (a - 1) - a)) L := by
    intro L hL
    rw [interior_Icc] at hL
    have h1 : HasDerivAt (fun L : ℝ => L ^ a) (a * L ^ (a - 1)) L :=
      Real.hasDerivAt_rpow_const (Or.inl hL.1.ne')
    have h2 : HasDerivAt (fun L : ℝ => a * (a - 1) * (1 - L) ^ 2 / 2) (-(a * (a - 1) * (1 - L))) L := by
      have h0 : HasDerivAt (fun x : ℝ => 1 - x) (-1) L := by
        simpa using (hasDerivAt_id' L).const_sub 1
      exact ((h0.pow 2).const_mul (a * (a - 1))).div_const 2 |>.congr_deriv (by norm_num; ring)
    have h3 : HasDerivAt (fun L : ℝ => Psi a L) (a * L ^ (a - 1) - a) L := by
      unfold Psi
      have h0 : HasDerivAt (fun x : ℝ => x - 1) 1 L := by simpa using (hasDerivAt_id' L).sub_const 1
      exact ((h1.sub_const 1).sub (h0.const_mul a)).congr_deriv (by ring)
    exact h2.sub h3
  have hanti : AntitoneOn φ (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hcont
      (fun L hL => (hder L hL).differentiableAt.differentiableWithinAt) fun L hL => ?_
    rw [(hder L hL).deriv]
    rw [interior_Icc] at hL
    have hb := one_add_mul_self_le_rpow_one_add (show (-1 : ℝ) ≤ L - 1 by linarith [hL.1])
      (show (1 : ℝ) ≤ a - 1 by linarith)
    rw [show 1 + (L - 1) = L by ring] at hb
    nlinarith [hL.1, hL.2]
  have h := hanti ⟨hL0, hL1⟩ ⟨zero_le_one, le_rfl⟩ hL1
  have h1 : φ 1 = 0 := by simp [hφ, Psi]
  rw [h1] at h
  simp only [hφ] at h
  have : a * (a - 1) * (1 - L) ^ 2 / 2 ≤ a ^ 2 * (1 - L) ^ 2 / 2 := by
    have := sq_nonneg (1 - L)
    nlinarith
  linarith

end Rime.Lemmas.Renyi.Resp
