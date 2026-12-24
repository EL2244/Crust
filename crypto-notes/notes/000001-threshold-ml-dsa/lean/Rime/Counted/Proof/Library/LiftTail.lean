import Common.Laws
import Common.Tools.GaussMeasure
import Rime.Counted.Proof.Library.LiftShift
open Common Common.Gauss
noncomputable section
namespace Cost.Grid
set_option exponentiation.threshold 1100
open Classical MeasureTheory
open scoped ENNReal

theorem rho_far {s y : ℝ} (hs : 0 < s) (hy : 64 * s < |y|) : rho s y ≤ Real.exp (-1024) * rho (√2 * s) y := by
  have h2 : (√2 * s) ^ 2 = 2 * s ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have hy2 : 4096 * s ^ 2 ≤ y ^ 2 := by
    have : (64 * s) ^ 2 ≤ |y| ^ 2 := pow_le_pow_left₀ (by positivity) hy.le 2
    rw [sq_abs] at this; nlinarith
  unfold rho
  rw [h2, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have s2 : 0 < s ^ 2 := by positivity
  have e1 : -y ^ 2 / (2 * s ^ 2) = -(y ^ 2 / (4 * s ^ 2)) - y ^ 2 / (4 * s ^ 2) := by field_simp; ring
  have e2 : -y ^ 2 / (2 * (2 * s ^ 2)) = -(y ^ 2 / (4 * s ^ 2)) := by field_simp; ring
  have h : 1024 ≤ y ^ 2 / (4 * s ^ 2) := by rw [le_div_iff₀ (by positivity)]; nlinarith
  rw [e1, e2]; linarith

theorem tail_le {s : ℝ} (hs : 2 ≤ s) (m : ℝ) :
    (gauss s m).toOuterMeasure {x | 64 * s < |(x : ℝ) - m|} ≤ .ofReal (2 * Real.exp (-1024)) := by
  have s0 : 0 < s := by linarith
  have T0 := theta_pos s0 m
  rw [PMF.toOuterMeasure_apply]
  have hF : ∀ x : ℤ, Set.indicator {x : ℤ | 64 * s < |(x : ℝ) - m|} (gauss s m) x ≤
      .ofReal (Real.exp (-1024) * rho (√2 * s) ((x : ℝ) - m) / theta s m) := fun x => by
    by_cases hx : 64 * s < |(x : ℝ) - m|
    · simp only [Set.indicator, Set.mem_ofPred_eq, if_pos hx]
      rw [gauss_apply s0.ne']
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (rho_far s0 hx) T0.le)
    · simp only [Set.indicator, Set.mem_ofPred_eq, if_neg hx]; exact zero_le
  refine (ENNReal.tsum_le_tsum hF).trans ?_
  have sm := ((summable_rho (s := √2 * s) (by positivity) m).mul_left (Real.exp (-1024))).div_const (theta s m)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun x => by have := rho_pos (√2 * s) ((x : ℝ) - m); positivity) sm,
    tsum_div_const, tsum_mul_left]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ T0]
  have r1 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
  have r2 : √2 ≤ (3 / 2 : ℝ) := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hT := (theta_mem (a := 2) two_pos hs m).1
  have hT' := (theta_mem (a := 2) (s := √2 * s) two_pos (by nlinarith) m).2
  have d0 := delta_nonneg 2
  have d1 := delta_two_small
  have c0 : 0 < √(2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have e0 := Real.exp_pos (-1024)
  change Real.exp (-1024) * theta (√2 * s) m ≤ 2 * Real.exp (-1024) * theta s m
  generalize √(2 * Real.pi) = c at *
  generalize theta (√2 * s) m = T' at *
  generalize theta s m = T at *
  generalize delta 2 = e at *
  have k1 : T' ≤ (3 / 2) * s * c * (1 + e) := hT'.trans (by
    have := mul_le_mul_of_nonneg_right r2 (show 0 ≤ s * c * (1 + e) by positivity); nlinarith)
  have k2 : (3 / 2) * s * c * (1 + e) ≤ 2 * (s * c * (1 - e)) := by nlinarith [mul_pos s0 c0]
  nlinarith

theorem exp_small : 2 * Real.exp (-1024) ≤ 1 / 2 ^ 1000 := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h2 : (2 : ℝ) ^ 1024 ≤ Real.exp 1024 := by
    rw [show (1024 : ℝ) = ((1024 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) h1 _
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  have : (2 : ℝ) ^ 1024 = 2 ^ 1000 * 2 ^ 24 := by rw [← pow_add]
  nlinarith

end Cost.Grid
