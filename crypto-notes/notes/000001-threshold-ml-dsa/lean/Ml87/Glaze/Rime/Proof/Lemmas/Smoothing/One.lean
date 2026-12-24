import Ml87.Glaze.Common.Smoothing.Proof.Character
import Ml87.Glaze.Rime.Proof.Lemmas.Smoothing.Defs
-- A copy of `Rime.Proof.Lemmas.Smoothing.One`, cut to what is used here, with no constant changed.
open Common Common.Smoothing

namespace Rime.Lemmas.Smoothing
open Real Finset Matrix
open Common (Fq)
open Common.Smoothing (Rq Mat nega rmul toPoly)
open Common.Smoothing (theta eps)

theorem th_zero {u : ℝ} (hu : 0 < u) : th u 0 = 1 + eps (dualVar u) := by
  have hv := dualVar_pos hu
  have h1 : th u 0 = ∑' k : ℤ, Real.exp (-(2 * π ^ 2 * dualVar u * (k : ℝ) ^ 2)) := by
    unfold th
    refine tsum_congr fun k => ?_
    congr 1
    rw [ZMod.val_zero]
    unfold dualVar
    have h2 := Real.pi_pos.ne'
    have h3 := hu.ne'
    push_cast
    field_simp
    ring
  rw [h1, (summable_dual hv).tsum_eq_add_tsum_ite 0]
  simp [eps]

theorem one_le_th_zero {u : ℝ} (hu : 0 < u) : 1 ≤ th u 0 := by
  rw [th_zero hu]
  have := eps_nonneg (dualVar u)
  linarith

theorem one_psi_eq (t : Fq) (n : ℤ) :
    ψ (t * (n : Fq)) = Complex.exp (2 * π * Complex.I * ((((t.val : ℝ) / q : ℝ) : ℂ) * n)) := by
  have h : t * (n : Fq) = (((t.val : ℤ) * n : ℤ) : Fq) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [h, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

theorem char_sum_centre_zero {v : ℝ} (hv : 0 < v) (t : Fq) :
    ∑' n : ℤ, (N v (n : ℝ) : ℂ) * ψ (t * (n : Fq)) = (th (dualVar v) t : ℂ) := by
  have h := one_poisson hv 0 ((t.val : ℝ) / q)
  simp_rw [one_psi_eq]
  simp only [sub_zero, mul_zero, zero_mul, neg_zero, Complex.ofReal_zero, Complex.exp_zero,
    mul_one] at h
  rw [h, th_dual hv, Complex.ofReal_tsum]

theorem one_cast_res (b : Fq) (k : ℤ) : ((((q : ℤ) * k + (b.val : ℤ) : ℤ)) : Fq) = b := by
  rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_self, zero_mul,
    zero_add, ZMod.natCast_zmod_val]

theorem one_norm_psi (x : Fq) : ‖ψ x‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

theorem th_fourier {u : ℝ} (hu : 0 < u) (t : Fq) :
    (th u t : ℂ) = ∑ b : Fq, ((th (dualVar u) b / √(2 * π * dualVar u) : ℝ) : ℂ) * ψ (t * b) := by
  have hv := dualVar_pos hu
  have h := char_sum_centre_zero hv t
  rw [dualVar_dualVar hu] at h
  have hsum : Summable fun n : ℤ => (N (dualVar u) (n : ℝ) : ℂ) * ψ (t * (n : Fq)) := by
    refine Summable.of_norm ?_
    have h0 := summable_N hv 0
    refine h0.congr fun n => ?_
    rw [norm_mul, one_norm_psi, mul_one, Complex.norm_real, Real.norm_of_nonneg (one_N_nonneg _ _),
      sub_zero]
  rw [← h, tsum_int_eq_sum_res hsum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hc : ∀ k : ℤ, ((((q : ℤ) * k + (b.val : ℤ) : ℤ)) : Fq) = b := one_cast_res b
  simp_rw [hc]
  rw [tsum_mul_right, ← Complex.ofReal_tsum]
  congr 2
  unfold th N
  rw [← tsum_div_const]
  refine tsum_congr fun k => ?_
  push_cast
  rfl

theorem th_le_th_zero {u : ℝ} (hu : 0 < u) (t : Fq) : th u t ≤ th u 0 := by
  have hc : ∀ b : Fq, 0 ≤ th (dualVar u) b / √(2 * π * dualVar u) := fun b =>
    div_nonneg (th_nonneg _ _) (Real.sqrt_nonneg _)
  have h0 : th u 0 = ∑ b : Fq, th (dualVar u) b / √(2 * π * dualVar u) := by
    have := th_fourier hu 0
    simp only [zero_mul, AddChar.map_zero_eq_one, mul_one] at this
    exact_mod_cast this
  have h1 : th u t = ‖(th u t : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (th_nonneg _ _)]
  rw [h1, th_fourier hu t, h0]
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun b _ => ?_))
  rw [norm_mul, one_norm_psi, mul_one, Complex.norm_real, Real.norm_of_nonneg (hc b)]

end Rime.Lemmas.Smoothing
