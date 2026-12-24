import Cost.Proof.Leak.Moved
import Flurry.Proof.GridDraws
/-! # A cell of the grid is near a wide discrete Gaussian -/
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 2000
namespace Cost.Leak
open Classical Common Flurry Finset Function
open Common.Gauss Real
open scoped ENNReal
open MeasureTheory ProbabilityTheory

theorem delta_five : delta 5 ≤ 1 / 2 ^ 600 := by
  have h1 := pi_sq_gt
  have h2 := Real.log_two_lt_d9
  have h : delta 5 ≤ (2 : ℝ) ^ (-(600 : ℝ)) := by apply delta_le_rpow (by norm_num) <;> nlinarith
  refine h.trans (le_of_eq ?_)
  rw [Real.rpow_neg zero_le_two, one_div, ← Real.rpow_natCast]; norm_num
theorem rho_anti {t x y : ℝ} (h : x ^ 2 ≤ y ^ 2) : rho t y ≤ rho t x :=
  Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by linarith) (by positivity))
/-- A cell holds at least its width times the least density on it. -/
theorem cell_ge {σ : ℝ} (hσ : 1 ≤ σ) (j : ℤ) : ENNReal.ofReal (min (rho (2 ^ 512 * σ) j) (rho (2 ^ 512 * σ) (j + 1)) / (2 ^ 512 * σ * √(2 * π))) ≤ Flurry.cell 512 σ j := by
  have s0 : 0 < σ := by linarith
  have v0 : (σ ^ 2).toNNReal ≠ 0 := by rw [Ne, Real.toNNReal_eq_zero]; exact not_le.2 (by positivity)
  have P0 : (0 : ℝ) < 2 ^ 512 := by positivity
  have e : {e : ℝ | ⌊2 ^ 512 * e⌋ = j} = Set.Ico ((j : ℝ) / 2 ^ 512) (((j : ℝ) + 1) / 2 ^ 512) := by
    ext x
    simp only [Set.mem_setOf_eq, Int.floor_eq_iff, Set.mem_Ico, div_le_iff₀ P0, lt_div_iff₀ P0, mul_comm x]
  rw [Flurry.Bridged.cell_apply, e, gaussianReal_apply _ v0]
  generalize (2 : ℝ) ^ 512 = P at *
  set m := min (rho (P * σ) j) (rho (P * σ) (j + 1))
  have m0 : 0 ≤ m := le_min (rho_pos ..).le (rho_pos ..).le
  refine le_trans (le_of_eq ?_) (setLIntegral_mono (f := fun _ => ENNReal.ofReal (m / (σ * √(2 * π)))) (measurable_gaussianPDF _ _) fun x hx => ?_)
  · rw [setLIntegral_const, Real.volume_Ico, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp; ring
  · rw [gaussianPDF, gaussianPDFReal]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.coe_toNNReal _ (by positivity), show √(2 * π * σ ^ 2) = σ * √(2 * π) by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq s0.le, mul_comm],
      div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have r : rexp (-(x - 0) ^ 2 / (2 * σ ^ 2)) = rho (P * σ) (P * x) := by rw [rho]; congr 1; field_simp; ring
    rw [r]
    have a : (j : ℝ) ≤ P * x := by have := hx.1; rwa [div_le_iff₀ P0, mul_comm] at this
    have b : P * x < j + 1 := by have := hx.2; rwa [lt_div_iff₀ P0, mul_comm] at this
    rcases le_total 0 (P * x) with c | c
    · exact (min_le_right _ _).trans (rho_anti (by nlinarith))
    · exact (min_le_left _ _).trans (rho_anti (by nlinarith))
theorem falls (t : ℝ) : ∑' j : ℤ, ENNReal.ofReal (rho t j - rho t (j + 1)) ≤ 1 := by
  rw [(HasSum.of_nat_of_neg_add_one (f := fun j : ℤ => ENNReal.ofReal (rho t j - rho t (j + 1))) ENNReal.summable.hasSum ENNReal.summable.hasSum).tsum_eq]
  have z : ∑' n : ℕ, ENNReal.ofReal (rho t ((-((n : ℤ) + 1) : ℤ) : ℝ) - rho t (((-((n : ℤ) + 1) : ℤ) : ℝ) + 1)) = 0 := by
    refine ENNReal.tsum_eq_zero.2 fun n => ENNReal.ofReal_eq_zero.2 (sub_nonpos.2 (rho_anti ?_))
    push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  rw [z, add_zero]
  refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => sub_nonneg.2 (rho_anti (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) i]))]
  have := Finset.sum_range_sub' (fun i : ℕ => rho t i) n
  push_cast at this ⊢
  rw [this, ENNReal.ofReal_le_one]
  have : rho t 0 = 1 := by simp [rho]
  linarith [rho_pos t n]
theorem cellNear : CellNear := fun σ hσ => by
  have P : (2 : ℝ) ^ 512 ≤ 2 ^ 512 * σ := le_mul_of_one_le_right (by positivity) hσ
  have c := cell_ge hσ
  generalize 2 ^ 512 * σ = t at *
  have t5 : 5 ≤ t := le_trans (by norm_num) P
  have t0 : 0 < t := by linarith
  have S2 : 2 ≤ √(2 * π) := Real.le_sqrt_of_sq_le (by linarith [Real.pi_gt_three])
  have th := (theta_mem (show (0 : ℝ) < 5 by norm_num) t5 0).1
  have tp := theta_pos t0 0
  have d0 := delta_nonneg 5
  set A := t * √(2 * π)
  have A0 : 0 < A := by positivity
  rw [statDist_comm, statDist_eq_excess]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  have one (j : ℤ) : gauss t 0 j - Flurry.cell 512 σ j ≤ .ofReal (delta 5) * gauss t 0 j + .ofReal (rho t j - rho t (j + 1)) * .ofReal A⁻¹ := by
    refine tsub_le_iff_right.2 (le_trans ?_ (add_le_add_right (c j) _))
    have r0 := rho_pos t j
    have m0 : 0 ≤ min (rho t j) (rho t (j + 1)) := le_min r0.le (rho_pos ..).le
    rw [gauss_apply t0.ne', sub_zero, ← ENNReal.ofReal_mul d0, show ENNReal.ofReal (rho t j - rho t (j + 1)) = .ofReal (max (rho t j - rho t (j + 1)) 0) by rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le], ← ENNReal.ofReal_mul (le_max_right _ _),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : max (rho t j - rho t (j + 1)) 0 + min (rho t j) (rho t (j + 1)) = rho t j := by
      rcases le_total (rho t j) (rho t (j + 1)) with h | h
      · rw [max_eq_right (by linarith), min_eq_left h, zero_add]
      · rw [max_eq_left (by linarith), min_eq_right h]; ring
    have k : (1 - delta 5) * (rho t j / theta t 0) ≤ rho t j / A := by
      rw [mul_div_assoc', div_le_div_iff₀ tp A0]; nlinarith [mul_le_mul_of_nonneg_left th r0.le]
    rw [add_assoc, ← div_eq_mul_inv, ← add_div, e]; linarith
  calc excess (gauss t) (Flurry.cell 512 σ) ≤ ∑' j : ℤ, (.ofReal (delta 5) * gauss t 0 j + .ofReal (rho t j - rho t (j + 1)) * .ofReal A⁻¹) := ENNReal.tsum_le_tsum one
    _ ≤ .ofReal (delta 5) + .ofReal A⁻¹ := by
      rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, PMF.tsum_coe, mul_one]
      exact add_le_add_right (mul_le_of_le_one_left' (falls t)) _
    _ ≤ _ := by
      rw [← ENNReal.ofReal_add d0 (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have : A⁻¹ ≤ 1 / 2 ^ 512 := by rw [one_div]; exact inv_anti₀ (by positivity) (by simp only [A]; nlinarith)
      have := delta_five
      have : (1 : ℝ) / 2 ^ 600 + 1 / 2 ^ 512 ≤ 1 / 2 ^ 509 := by norm_num
      linarith
end Cost.Leak
