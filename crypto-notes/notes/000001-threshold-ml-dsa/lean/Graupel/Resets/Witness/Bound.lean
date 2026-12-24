import Graupel.Adaptive.Whole.Witness.Bound
import Graupel.Resets.Witness.BoundSpec
/-! # Graupel under copies: the size of the bound, proved -/
noncomputable section
namespace Graupel.Resets.Sizes
open _root_.Real Graupel.Proof.Two.Flood Graupel.Sizes

theorem same : Same := fun _ _ => by simp only [calls, Graupel.calls]; push_cast; ring
theorem floor : Floor := by
  have p := rpow_nonneg zero_le_two (-136.6 : ℝ); have p' := rpow_nonneg zero_le_two (-130.91 : ℝ)
  have a := least_le; have e := Adaptive.Sizes.error_le'
  have n : 1 / 2 ^ 126 ≤ calls (2 ^ 128) (2 ^ 64) / 2 ^ 255 ∧ calls (2 ^ 128) (2 ^ 64) / 2 ^ 255 ≤ 1.0001 / 2 ^ 126 := by
    norm_num [calls]
  have n' : 0 ≤ calls (2 ^ 84) (2 ^ 64) / 2 ^ 255 ∧ calls (2 ^ 84) (2 ^ 64) / 2 ^ 255 ≤ 1 / 2 ^ 158 := by norm_num [calls]
  simp only [Floor, bound, rejection_zero, zero_add]
  refine ⟨?_, ?_, ?_⟩
  · have u := self_le_rpow_of_le_one (x := 1.048 * (calls (2 ^ 128) (2 ^ 64) / 2 ^ 255 + 2 ^ (-136.6 : ℝ))) (y := 4095 / 4096)
      (by linarith [n.1]) (by norm_num at a n ⊢; linarith [n.2]) (by norm_num)
    have d : (2 : ℝ) ^ (-126 : ℝ) = 1 / 2 ^ 126 := by rw [rpow_neg zero_le_two]; norm_num
    rw [d]; linarith [n.1]
  · have b := le_two (x := -126 + 1 / 14) (-126) 1 14 1.05 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have u : (1.048 * (calls (2 ^ 128) (2 ^ 64) / 2 ^ 255 + 2 ^ (-136.6 : ℝ)) : ℝ) ^ (4095 / 4096 : ℝ) ≤ 2 ^ (-126 + 1 / 9 : ℝ) :=
      power_le (a := -126 + 1 / 14) (by linarith [n.1]) (le_trans ((mul_le_mul_of_nonneg_left (add_le_add n.2 a)
        (by norm_num)).trans (by norm_num)) b) (by norm_num) (by norm_num)
    have d := two_le (x := -126 + 1 / 9) (-126) 1 9 1.081 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have c := le_two (x := -125.8) (-126) 1 5 1.148 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact le_trans (add_le_add e (u.trans d)) (le_trans (by norm_num) c)
  · have b := le_two (x := -136.5) (-137) 1 2 1.414 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have u : (1.048 * (calls (2 ^ 84) (2 ^ 64) / 2 ^ 255 + 2 ^ (-136.6 : ℝ)) : ℝ) ^ (4095 / 4096 : ℝ) ≤ 2 ^ (-136.4 : ℝ) :=
      power_le (a := -136.5) (by linarith [n'.1]) (le_trans ((mul_le_mul_of_nonneg_left (add_le_add n'.2 a)
        (by norm_num)).trans (by norm_num)) b) (by norm_num) (by norm_num)
    have d := two_le (x := -136.4) (-137) 3 5 1.516 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have c := le_two (x := -130.8) (-131) 1 5 1.148 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact le_trans (add_le_add e (u.trans d)) (le_trans (by norm_num) c)
theorem empty : Empty := by
  have p := rpow_nonneg zero_le_two (-136.6 : ℝ)
  have n : 1 ≤ calls (2 ^ 254) 0 / 2 ^ 255 := by norm_num [calls]
  simp only [Empty, bound, rejection_zero, zero_add]
  exact one_le_rpow (by linarith) (by norm_num)
theorem claims : Claims := ⟨same, floor, empty⟩
end Graupel.Resets.Sizes
