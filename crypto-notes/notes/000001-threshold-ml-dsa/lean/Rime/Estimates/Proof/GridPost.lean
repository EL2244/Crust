import Rime.Estimates.Proof.GridBase
open Common Common.Gauss
noncomputable section
namespace Rime.Estimates.Grid
open Classical Real
open Finset (univ)
open scoped ENNReal
variable {n i vp : ℕ} {U : Fin n → ℕ}

theorem Facts.U_pos (h : Facts i vp U) (k : Fin n) : 0 < (U k : ℝ) := by
  have := h.one_le; have := h.least_le k; linarith

theorem square (h : Facts i vp U) (y : Fin n → ℤ) (s : ℝ) :
    rho √(vp / 256) s * ∏ k, rho √(U k : ℝ) (y k - i * s) =
      exp ((centre i vp U y) ^ 2 / (2 * post i vp U) - ∑ k, (y k : ℝ) ^ 2 / (2 * U k)) *
        rho √(post i vp U) (s - centre i vp U y) := by
  have hP : 0 < (vp : ℝ) / 256 := by have := h.vp_pos; positivity
  have hU := h.U_pos
  have hv := h.post_pos
  have hinv := h.post_inv
  unfold rho
  rw [← Real.exp_sum, ← Real.exp_add, ← Real.exp_add]
  congr 1
  simp only [Real.sq_sqrt hP.le, Real.sq_sqrt (hU _).le, Real.sq_sqrt hv.le]
  have e : ∀ k, -((y k : ℝ) - i * s) ^ 2 / (2 * U k) =
      -((y k : ℝ) ^ 2 / (2 * U k)) + s * i * ((y k : ℝ) / U k) - s ^ 2 / 2 * ((i : ℝ) ^ 2 / U k) := by
    intro k; have := hU k; field_simp; ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
  rw [show ∑ k, ((i : ℝ) ^ 2 / U k) = 1 / (post i vp U : ℝ) - 256 / vp by linarith]
  unfold centre
  generalize (post i vp U : ℝ) = v at hv ⊢
  generalize ∑ k, (y k : ℝ) / U k = S1
  generalize ∑ k, (y k : ℝ) ^ 2 / (2 * U k) = S2
  have := h.vp_pos
  field_simp
  ring

theorem marginal (y : Fin n → ℤ) : (joint i vp U).map (·.1) y = ∑' s : ℤ, joint i vp U (y, s) := by
  rw [PMF.map_apply, ENNReal.tsum_prod', tsum_eq_single y]
  · exact tsum_congr fun s => if_pos rfl
  · intro y' hy
    exact ENNReal.tsum_eq_zero.2 fun s => if_neg fun e => hy e.symm

theorem posterior (h : Facts i vp U) (y : Fin n → ℤ) (s : ℤ) :
    joint i vp U (y, s) = (joint i vp U).map (·.1) y * gauss √(post i vp U) (centre i vp U y) s := by
  have hP : 0 < (vp : ℝ) / 256 := by have := h.vp_pos; positivity
  have hU := h.U_pos
  have hv := h.post_pos
  set K : ℝ := exp ((centre i vp U y) ^ 2 / (2 * post i vp U) - ∑ k, (y k : ℝ) ^ 2 / (2 * U k)) /
    (theta √(vp / 256) 0 * ∏ k, theta √(U k : ℝ) 0) with hK
  have tP := theta_pos (sqrt_pos.2 hP) 0
  have tU : ∀ k, 0 < theta √(U k : ℝ) 0 := fun k => theta_pos (sqrt_pos.2 (hU k)) 0
  have tT : 0 < theta √(vp / 256) 0 * ∏ k, theta √(U k : ℝ) 0 := mul_pos tP (Finset.prod_pos fun k _ => tU k)
  have K0 : 0 ≤ K := div_nonneg (exp_pos _).le tT.le
  have hj : ∀ s : ℤ, joint i vp U (y, s) = .ofReal (K * rho √(post i vp U) (s - centre i vp U y)) := by
    intro s
    rw [joint_apply, gauss_apply (sqrt_pos.2 hP).ne']
    simp only [gauss_apply (sqrt_pos.2 (hU _)).ne']
    rw [← ENNReal.ofReal_prod_of_nonneg fun k _ => div_nonneg (rho_pos _ _).le (tU k).le,
      ← ENNReal.ofReal_mul (div_nonneg (rho_pos _ _).le tP.le)]
    congr 1
    rw [Finset.prod_div_distrib, div_mul_div_comm]
    have e := square h y s
    simp only [sub_zero]
    push_cast
    rw [e, hK]
    field_simp
  have hs : Summable fun s : ℤ => rho √(post i vp U) (s - centre i vp U y) := Gauss.summable_rho (sqrt_pos.2 hv) _
  rw [marginal, hj, gauss_apply (sqrt_pos.2 hv).ne']
  simp only [hj]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun s => mul_nonneg K0 (rho_pos _ _).le) (hs.mul_left K), tsum_mul_left,
    ← ENNReal.ofReal_mul (mul_nonneg K0 (tsum_nonneg fun s => (rho_pos _ _).le))]
  congr 1
  have ht := theta_pos (sqrt_pos.2 hv) (centre i vp U y)
  unfold theta at ht ⊢
  field_simp
end Rime.Estimates.Grid
