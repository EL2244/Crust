import LowerBounds.Reject.Hidden.Witness.Basic
/-! # The factor of the plain cut at real sizes -/
noncomputable section
namespace LowerBounds.Reject.Hidden.Witness
open MeasureTheory ProbabilityTheory Real Set
open Gauss (hell phi)
open scoped ENNReal

theorem cut_ge (hne : {M | 0 ≤ M ∧ deficit 0.0836 M ≤ ENNReal.ofReal (1 / 2 ^ 64)}.Nonempty) :
    1.9 ≤ cut 0.0836 (1 / 2 ^ 64) := by
  refine le_csInf hne fun M hM => ?_
  by_contra hc
  have e : exp (-0.6694) ≤ 0.51309 := by
    have := sum_le_exp_of_nonneg (x := 0.6694) (by norm_num) 5
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
    refine le_trans ?_ this
    simp only [Finset.sum_range_succ, Nat.factorial]; norm_num
  have low := deficit_ge (B := 0.0836) (M := M) (K := 7.97) (ρ := 0.991) (by norm_num)
    (by norm_num) fun x hx => by
      have h1 : tilt 0.0836 x ≤ 0.51309 := (exp_le_exp.2 (by nlinarith)).trans e
      calc _ ≤ 1.9 * 0.51309 := mul_le_mul (not_le.1 hc).le h1 (exp_pos _).le (by norm_num)
        _ ≤ _ := by norm_num
  have all := ((mul_le_mul_right (tail_ge (K := 7.97) (by norm_num)) _).trans low).trans hM.2
  rw [← ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_le_ofReal_iff (by norm_num)] at all
  nlinarith [phi_ge]

theorem edge : 1 ≤ 1.96 * exp (-0.6723) := by
  have h2 : (1.3877 : ℝ) ≤ exp 0.3277 :=
    le_trans (by simp only [Finset.sum_range_succ, Nat.factorial]; norm_num) (sum_le_exp_of_nonneg (by norm_num) 5)
  have e : exp (-0.6723) = exp 0.3277 / exp 1 := by rw [← exp_sub]; norm_num
  rw [e, mul_div_assoc', le_div_iff₀ (exp_pos _)]
  nlinarith [exp_one_lt_d9]

/-- A rational function whose Gaussian tail is explicit, and its derivative. -/
def r (y : ℝ) : ℝ := 0.00175 * (y - 15.75 + 62.03125 * y⁻¹)
/-- The derivative of `r`. -/
def r' (y : ℝ) : ℝ := 0.00175 * (1 - 62.03125 * (y ^ 2)⁻¹)

theorem lb {y : ℝ} (hy : 8 < y) : 0.00175 * (y - 8) ^ 2 ≤ y * r y - r' y := by
  have hu : 0 < y - 8 := by linarith
  have hy0 : y ≠ 0 := by linarith
  have hi := mul_inv_cancel₀ hy0
  have : 2.96875 - 0.25 * y ≤ 62.03125 * (y ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    nlinarith [mul_pos hu hu, mul_pos (mul_pos hu hu) hu]
  have e : y * r y = 0.00175 * (y ^ 2 - 15.75 * y + 62.03125 * (y * y⁻¹)) := by unfold r; ring
  rw [e, hi]; unfold r'; nlinarith

theorem tail2 : ∫⁻ y in Ioi 8, ENNReal.ofReal (y * r y - r' y) ∂gaussianReal 0 1 = ENNReal.ofReal (r 8 * phi 8) := by
  refine Gauss.tail_eq r r' (fun y hy => ?_) (by unfold r r'; fun_prop) (fun y hy => le_trans (by positivity) (lb hy)) fun y hy => ?_
  · have hy0 : y ≠ 0 := by have : (8 : ℝ) ≤ y := hy; linarith
    exact HasDerivAt.congr_deriv ((((hasDerivAt_id y).sub_const 15.75).add ((hasDerivAt_inv hy0).const_mul 62.03125)).const_mul 0.00175)
      (by unfold r'; ring)
  · have hy0 : 0 < y := by linarith
    have i1 : y⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hy
    have hi := mul_inv_cancel₀ hy0.ne'
    have i0 : 0 < y⁻¹ := inv_pos.2 hy0
    unfold r
    refine ⟨?_, by nlinarith⟩
    have : 0 ≤ y - 15.75 + 62.03125 * y⁻¹ := by
      have e : y - 15.75 + 62.03125 * y⁻¹ = ((y - 7.875) ^ 2 + 0.015625) * y⁻¹ := by field_simp; ring
      rw [e]; positivity
    positivity

theorem deficit_le : deficit 0.0836 1.96 ≤ ENNReal.ofReal (1 / 2 ^ 64) := by
  let F : ℝ → ℝ≥0∞ := (Ioi 8).indicator fun y => ENNReal.ofReal (y * r y - r' y)
  have mF : Measurable F := Measurable.indicator (by unfold r r'; fun_prop) measurableSet_Ioi
  have point : ∀ x : ℝ, ENNReal.ofReal (if 1.96 * tilt 0.0836 x < 1 then hell 1 (1.96 * tilt 0.0836 x) else 0) ≤ F (-x) := fun x => by
    split_ifs with h
    · have split : exp (-0.6723) * exp (0.0836 * (x + 8)) ≤ tilt 0.0836 x := by
        rw [← exp_add]; exact exp_le_exp.2 (by nlinarith)
      have low : exp (0.0836 * (x + 8)) ≤ 1.96 * tilt 0.0836 x := by nlinarith [edge, exp_pos (0.0836 * (x + 8))]
      have hx : 8 < -x := by
        by_contra hz
        have := one_le_exp (x := 0.0836 * (x + 8)) (by nlinarith [not_lt.1 hz])
        linarith
      simp only [F]
      rw [indicator_of_mem (show -x ∈ Ioi (8 : ℝ) from hx)]
      refine ENNReal.ofReal_le_ofReal (le_trans ?_ (lb hx))
      have a : √(1.96 * tilt 0.0836 x) ≤ 1 := sqrt_le_one.2 h.le
      have b : exp (0.0418 * (x + 8)) ≤ √(1.96 * tilt 0.0836 x) := by
        refine le_sqrt_of_sq_le (le_trans (le_of_eq ?_) low)
        rw [← exp_nat_mul]; congr 1; push_cast; ring
      have c := add_one_le_exp (0.0418 * (x + 8))
      unfold hell; rw [sqrt_one]
      have d : 1 - √(1.96 * tilt 0.0836 x) ≤ 0.0418 * (-x - 8) := by linarith
      have e := pow_le_pow_left₀ (by linarith) d 2
      nlinarith [sq_nonneg (-x - 8)]
    · simp
  refine (lintegral_mono point).trans ?_
  have sym : ∫⁻ x, F (-x) ∂gaussianReal 0 1 = ∫⁻ x, F x ∂gaussianReal 0 1 := by
    conv_rhs => rw [← neg_zero, ← gaussianReal_map_neg, lintegral_map mF (by fun_prop)]
  rw [sym, lintegral_indicator measurableSet_Ioi, tail2]
  refine ENNReal.ofReal_le_ofReal ?_
  have p : phi 8 ≤ 0.4 * (1 / 2.7 ^ 32) := by
    rw [Gauss.phi_eq]
    have s : (2.5 : ℝ) ≤ √(2 * π) := le_sqrt_of_sq_le (by nlinarith [pi_gt_d2])
    refine mul_le_mul ((inv_anti₀ (by norm_num) s).trans (by norm_num)) ?_ (exp_pos _).le (by norm_num)
    rw [show (-8 ^ 2 / 2 : ℝ) = -((32 : ℕ) * 1) by norm_num, exp_neg, exp_nat_mul, one_div]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _)
  have q : r 8 = 0.00175 / 256 := by unfold r; norm_num
  have w : (0.00175 / 256 : ℝ) * (0.4 * (1 / 2.7 ^ 32)) ≤ 1 / 2 ^ 64 := by norm_num
  rw [q]; nlinarith

/-- **The cut is a real value.** At the shift 0.0836 and the error `2^-64` it lies between 1.9 and 1.96 (1.948, computed), so
the plain cut takes at most 93,000 attempts at 17 signers. -/
theorem cut_real : 1.9 ≤ cut 0.0836 (1 / 2 ^ 64) ∧ cut 0.0836 (1 / 2 ^ 64) ≤ 1.96 ∧ cut 0.0836 (1 / 2 ^ 64) ^ 17 ≤ 93000 := by
  have l := cut_ge ⟨1.96, by norm_num, deficit_le⟩
  have h : cut 0.0836 (1 / 2 ^ 64) ≤ 1.96 := csInf_le ⟨0, fun _ hx => hx.1⟩ ⟨by norm_num, deficit_le⟩
  exact ⟨l, h, (pow_le_pow_left₀ (le_trans (by norm_num) l) h 17).trans (by norm_num)⟩

end LowerBounds.Reject.Hidden.Witness
