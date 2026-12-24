import LowerBounds.Copies.Refusing.Statement
import LowerBounds.Copies.Proof.FilteredRecode
/-! # A test on the challenge, for a wide key: proof -/
namespace LowerBounds.Copies.Refusing
open Common LowerBounds.Leak
open scoped ENNReal NNReal
attribute [local irreducible] LowerBounds.Leak.Ball

theorem boundAt_wide : boundAt (100 / 99) 6 49 (2 ^ 28) ((6000 ^ 2 : ℝ≥0) : ℝ) 1024 48000 ≤ 1 / 16 := by
  unfold boundAt bound
  refine le_trans (mul_le_mul_of_nonneg_left ((Real.exp_le_exp.2 ?_).trans exp_17_25) (by norm_num)) (by norm_num)
  norm_num

theorem wide_holds : Wide := by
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

end LowerBounds.Copies.Refusing
