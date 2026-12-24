import LowerBounds.Copies.Wide.Statement
import LowerBounds.Copies.Proof.FilteredRecode
/-! # The shared budget for a wide key: proof -/
namespace LowerBounds.Copies.Wide
open Common LowerBounds.Leak
open scoped ENNReal NNReal
attribute [local irreducible] LowerBounds.Leak.Ball

theorem bound_wide : bound 6 49 (2 ^ 28) ((6000 ^ 2 : ℝ≥0) : ℝ) 1024 48000 ≤ 1 / 16 := by
  have h1 : (49152 : ℝ) ≤ Real.exp 11 := by
    rw [show (11 : ℝ) = (11 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 11)
  have h2 : Real.exp (-11) ≤ 1 / 49152 := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h1
  unfold bound
  refine le_trans (mul_le_mul_of_nonneg_left ((Real.exp_le_exp.2 ?_).trans h2) (by norm_num)) (by norm_num)
  norm_num

theorem share_holds : Share := by
  intro Ω K ι W St In Out _ n S π A quiet X h hf hb hX
  have h1 := sureBudget Ω K ι W St In Out 6 (2 ^ 28) n _ _ _ _ _ S π A quiet X h
    (meanIsCeiling 6 49 _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) hf hb) hX
  have h3 : ENNReal.ofReal (bound 6 49 (2 ^ 28) ((6000 ^ 2 : ℝ≥0) : ℝ) 1024 48000) ≤ 1 / 16 := by
    refine (ENNReal.ofReal_le_ofReal bound_wide).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  have h4 : (15 / 16 : ℝ≥0∞) + 1 / 16 = 1 := by
    rw [ENNReal.div_add_div_same, show (15 + 1 : ℝ≥0∞) = 16 by norm_num, ENNReal.div_self] <;> simp
  exact (ENNReal.add_le_add_iff_right (a := 1 / 16) (by simp)).1 (h4.le.trans (h1.trans (add_le_add le_rfl h3)))

theorem boundAt_wide : boundAt (100 / 99) 6 49 (2 ^ 28) ((6000 ^ 2 : ℝ≥0) : ℝ) 1024 48000 ≤ 1 / 16 := by
  unfold boundAt bound
  refine le_trans (mul_le_mul_of_nonneg_left ((Real.exp_le_exp.2 ?_).trans exp_17_25) (by norm_num)) (by norm_num)
  norm_num

theorem refusing_holds : Refusing := by
  intro Ω K ι W St In Out _ n S ok h π A quiet X hS hν hok hκ hX
  have h1 := sureBudget Ω K ι W St In Out 6 (2 ^ 28) n _ _ _ _ _ (S.recode ok h) π A quiet X
    ((recoding _ _ _ _ _ _ _ S ok h).2.1 _ _ _ hS) (filteredIsCeiling 6 49 _ _ _ _ (100 / 99) _ _ (by norm_num)
      (by norm_num) (by norm_num) (filtered_of_respects h hν hok (by linarith))) hX
  have h3 : ENNReal.ofReal (boundAt (100 / 99) 6 49 (2 ^ 28) ((6000 ^ 2 : ℝ≥0) : ℝ) 1024 48000) ≤ 1 / 16 := by
    refine (ENNReal.ofReal_le_ofReal boundAt_wide).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  have h4 : (15 / 16 : ℝ≥0∞) + 1 / 16 = 1 := by
    rw [ENNReal.div_add_div_same, show (15 + 1 : ℝ≥0∞) = 16 by norm_num, ENNReal.div_self] <;> simp
  exact (ENNReal.add_le_add_iff_right (a := 1 / 16) (by simp)).1 (h4.le.trans (h1.trans (add_le_add le_rfl h3)))

end LowerBounds.Copies.Wide
