import Graupel.Adaptive.Whole.Witness.BoundSpec
import Graupel.Witness.Bound
/-! # Graupel under adaptive corruption: the size of the bound, proved -/
noncomputable section
namespace Graupel.Adaptive.Sizes
open Real Graupel.Proof.Two.Flood Graupel.Sizes

theorem error_le' : (2 : ℝ) ^ (-130.91 : ℝ) ≤ 2 ^ (-131 : ℤ) * 1.0718 :=
  (rpow_le_rpow_of_exponent_le one_le_two (by norm_num)).trans error_le
theorem floor : Floor := by
  have p := rpow_nonneg zero_le_two (-136.6 : ℝ); have p' := rpow_nonneg zero_le_two (-130.91 : ℝ)
  have a := least_le; have e := error_le'
  have n : 1 / 2 ^ 127 ≤ calls (2 ^ 128) (2 ^ 64) / 2 ^ 256 ∧ calls (2 ^ 128) (2 ^ 64) / 2 ^ 256 ≤ 1.0001 / 2 ^ 127 ∧
      1 / 2 ^ 126 ≤ calls (2 ^ 128) (2 ^ 64) / 2 ^ 255 ∧ calls (2 ^ 128) (2 ^ 64) / 2 ^ 255 ≤ 1.0001 / 2 ^ 126 := by norm_num [calls]
  have n' : calls (2 ^ 84) (2 ^ 64) / 2 ^ 256 ≤ 1 / 2 ^ 159 ∧ 0 ≤ calls (2 ^ 84) (2 ^ 64) / 2 ^ 255 ∧
      calls (2 ^ 84) (2 ^ 64) / 2 ^ 255 ≤ 1 / 2 ^ 158 := by norm_num [calls]
  simp only [Floor, size, bound, rejection_zero, zero_add]
  refine ⟨?_, ?_, ?_⟩
  · have d := two_le (x := -125.4) (-126) 3 5 1.516 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have u := self_le_rpow_of_le_one (x := 1.048 * (calls (2 ^ 128) (2 ^ 64) / 2 ^ 255 + 2 ^ (-136.6 : ℝ))) (y := 4095 / 4096)
      (by linarith [n.2.2.1]) (by norm_num at a n ⊢; linarith [n.2.2.2]) (by norm_num)
    refine d.trans (le_trans ?_ (add_le_add (add_le_add n.1 p') (le_trans (mul_le_mul_of_nonneg_left (add_le_add n.2.2.1 p) (by norm_num)) u)))
    norm_num
  · have b := le_two (x := -126 + 1 / 14) (-126) 1 14 1.05 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have u : (1.048 * (calls (2 ^ 128) (2 ^ 64) / 2 ^ 255 + 2 ^ (-136.6 : ℝ)) : ℝ) ^ (4095 / 4096 : ℝ) ≤ 2 ^ (-126 + 1 / 9 : ℝ) :=
      power_le (a := -126 + 1 / 14) (by linarith [n.2.2.1]) (le_trans ((mul_le_mul_of_nonneg_left (add_le_add n.2.2.2 a)
        (by norm_num)).trans (by norm_num)) b) (by norm_num) (by norm_num)
    have d := two_le (x := -126 + 1 / 9) (-126) 1 9 1.081 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have c := le_two (x := -125.2) (-126) 4 5 1.74 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact le_trans (add_le_add (add_le_add n.2.1 e) (u.trans d)) (le_trans (by norm_num) c)
  · have b := le_two (x := -136.5) (-137) 1 2 1.414 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have u : (1.048 * (calls (2 ^ 84) (2 ^ 64) / 2 ^ 255 + 2 ^ (-136.6 : ℝ)) : ℝ) ^ (4095 / 4096 : ℝ) ≤ 2 ^ (-136.4 : ℝ) :=
      power_le (a := -136.5) (by linarith [n'.2.1]) (le_trans ((mul_le_mul_of_nonneg_left (add_le_add n'.2.2 a)
        (by norm_num)).trans (by norm_num)) b) (by norm_num) (by norm_num)
    have d := two_le (x := -136.4) (-137) 3 5 1.516 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have c := le_two (x := -130.8) (-131) 1 5 1.148 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact le_trans (add_le_add (add_le_add n'.1 e) (u.trans d)) (le_trans (by norm_num) c)
theorem reads : Reads := fun _ _ _ _ _ _ _ _ _ h h' => by
  simp only [limit, size, bound, h, h', mul_zero]; ring
theorem empty : Empty := by
  have p := rpow_nonneg zero_le_two (-136.6 : ℝ)
  have n : 1 ≤ calls (2 ^ 255) 0 / 2 ^ 256 ∧ 0 ≤ calls (2 ^ 255) 0 / 2 ^ 255 := by norm_num [calls]
  simp only [Empty, size, bound, rejection_zero, zero_add, add_zero]
  exact le_add_of_le_of_nonneg n.1 (rpow_nonneg (by linarith [n.2]) _)
theorem claims : Claims := ⟨floor, reads, empty⟩
end Graupel.Adaptive.Sizes
