import Graupel.Adaptive.Whole.Witness.Bound
import Graupel.Moves.Witness.SizeSpec
/-! # Graupel under adaptive corruption across resharing: the size of the bound, proved -/
noncomputable section
namespace Graupel.Reshare.Moves.Sizes
open Real Finset Graupel.Proof.Two.Flood Graupel.Sizes
open Graupel.Adaptive.Sizes (error_le')
set_option exponentiation.threshold 300

theorem few (ε r : ℝ) : size (2 ^ 84) (2 ^ 64) ε r ≤ r + ε + 2 ^ (-137 : ℤ) * 1.517 := by
  have p := rpow_nonneg zero_le_two (-136.6 : ℝ)
  have a := least_le
  have n : 3 * Adaptive.calls (2 ^ 84) (2 ^ 64) / 2 ^ 257 ≤ 1 / 2 ^ 157 ∧ 0 ≤ Adaptive.calls (2 ^ 84) (2 ^ 64) / 2 ^ 255 ∧
      Adaptive.calls (2 ^ 84) (2 ^ 64) / 2 ^ 255 ≤ 1 / 2 ^ 158 := by norm_num [Adaptive.calls]
  have b := le_two (x := -136.5) (-137) 1 2 1.414 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have u : (1.048 * (Adaptive.calls (2 ^ 84) (2 ^ 64) / 2 ^ 255 + 2 ^ (-136.6 : ℝ)) : ℝ) ^ (4095 / 4096 : ℝ) ≤ 2 ^ (-136.4 : ℝ) :=
    power_le (a := -136.5) (by linarith [n.2.1]) (le_trans ((mul_le_mul_of_nonneg_left (add_le_add n.2.2 a)
      (by norm_num)).trans (by norm_num)) b) (by norm_num) (by norm_num)
  have d := two_le (x := -136.4) (-137) 3 5 1.516 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simp only [size, bound, rejection_zero, zero_add]
  refine (add_le_add (add_le_add (add_le_add le_rfl n.1) le_rfl) (u.trans d)).trans ?_
  norm_num; linarith
theorem floor : Floor := by
  have p := rpow_nonneg zero_le_two (-136.6 : ℝ); have p' := rpow_nonneg zero_le_two (-130.91 : ℝ)
  have a := least_le; have e := error_le'
  have n : 3 / 2 ^ 128 ≤ 3 * Adaptive.calls (2 ^ 128) (2 ^ 64) / 2 ^ 257 ∧ 3 * Adaptive.calls (2 ^ 128) (2 ^ 64) / 2 ^ 257 ≤ 3.0001 / 2 ^ 128 ∧
      1 / 2 ^ 126 ≤ Adaptive.calls (2 ^ 128) (2 ^ 64) / 2 ^ 255 ∧ Adaptive.calls (2 ^ 128) (2 ^ 64) / 2 ^ 255 ≤ 1.0001 / 2 ^ 126 := by
    norm_num [Adaptive.calls]
  refine ⟨?_, ?_, (few ..).trans ?_, (few ..).trans ?_⟩
  · have d := two_le (x := -125.2) (-126) 4 5 1.742 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have u := self_le_rpow_of_le_one (x := 1.048 * (Adaptive.calls (2 ^ 128) (2 ^ 64) / 2 ^ 255 + 2 ^ (-136.6 : ℝ))) (y := 4095 / 4096)
      (by linarith [n.2.2.1]) (by norm_num at a n ⊢; linarith [n.2.2.2]) (by norm_num)
    simp only [size, bound, rejection_zero, zero_add]
    refine d.trans (le_trans ?_ (add_le_add (add_le_add n.1 p') (le_trans (mul_le_mul_of_nonneg_left (add_le_add n.2.2.1 p) (by norm_num)) u)))
    norm_num
  · have b := le_two (x := -126 + 1 / 14) (-126) 1 14 1.05 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have u : (1.048 * (Adaptive.calls (2 ^ 128) (2 ^ 64) / 2 ^ 255 + 2 ^ (-136.6 : ℝ)) : ℝ) ^ (4095 / 4096 : ℝ) ≤ 2 ^ (-126 + 1 / 9 : ℝ) :=
      power_le (a := -126 + 1 / 14) (by linarith [n.2.2.1]) (le_trans ((mul_le_mul_of_nonneg_left (add_le_add n.2.2.2 a)
        (by norm_num)).trans (by norm_num)) b) (by norm_num) (by norm_num)
    have d := two_le (x := -126 + 1 / 9) (-126) 1 9 1.081 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have c := le_two (x := -125.1) (-126) 9 10 1.866 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [size, bound, rejection_zero, zero_add]
    exact le_trans (add_le_add (add_le_add n.2.1 e) (u.trans d)) (le_trans (by norm_num) c)
  · have c := le_two (x := -130.8) (-131) 1 5 1.148 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact (add_le_add (add_le_add le_rfl e) le_rfl).trans (le_trans (by norm_num) c)
  · have c := le_two (x := -129.8) (-130) 1 5 1.148 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left e zero_le_two)) le_rfl).trans (le_trans (by norm_num) c)
theorem even_eq (t last k) : even t last k = rates ((last + 1) * 128 * k) (256 * ((last + 1) * k)) (2 ^ (-174.8 : ℝ)) (1 / 2 ^ 256) := by
  simp [even, onLine, filter_true_of_mem, mul_assoc]
theorem failure_le : (2 : ℝ) ^ (-174.8 : ℝ) ≤ 2 ^ (-175 : ℤ) * 1.149 :=
  two_le (x := -174.8) (-175) 1 5 1.149 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem failures : Failures := fun t => by
  have e := error_le'; have d := failure_le
  have c := le_two (x := -130.7) (-131) 3 10 1.231 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c' := le_two (x := -129.7) (-130) 3 10 1.231 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have s : (2 : ℝ) ^ (-130.8 : ℝ) = 2 ^ 44 * 2 ^ (-174.8 : ℝ) := by
    rw [← rpow_natCast, ← rpow_add two_pos]; norm_num
  simp only [even_eq]
  refine ⟨(few ..).trans (le_trans ?_ c), ?_, (few ..).trans (le_trans ?_ c')⟩ <;> norm_num [rates] at e d s ⊢ <;> linarith
theorem chain : Chain := fun t => by
  have e := error_le'; have d := failure_le; have p := rpow_nonneg zero_le_two (-174.8 : ℝ)
  have c := le_two (x := -136.7) (-137) 3 10 1.231 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c' := le_two (x := -130.8) (-131) 1 5 1.148 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have s : (2 : ℝ) ^ (-136.8 : ℝ) = 2 ^ 38 * 2 ^ (-174.8 : ℝ) := by
    rw [← rpow_natCast, ← rpow_add two_pos]; norm_num
  rw [even_eq]
  refine ⟨?_, le_trans ?_ c, (few ..).trans (le_trans ?_ c')⟩ <;> norm_num [rates] at e d s p ⊢ <;> linarith
theorem reads : Reads := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h' h'' => by
  simp only [limit, size, onLine, rates, bound, advKem, h, h', h'', mul_zero, abs_zero, zero_add, sum_const, card_range, nsmul_eq_mul,
    ← sum_mul]
  push_cast; ring
theorem empty : Empty := by
  have p := rpow_nonneg zero_le_two (-136.6 : ℝ)
  have all (q M : ℕ) (r : ℝ) : r + 3 * Adaptive.calls q M / 2 ^ 257 ≤ size q M 0 r := by
    simp only [size, bound, rejection_zero, zero_add, add_zero]
    exact le_add_of_nonneg_right (rpow_nonneg (by unfold Adaptive.calls; positivity) _)
  refine ⟨le_trans (by norm_num [Adaptive.calls]) (all ..), fun L n h => le_trans ?_ (all ..)⟩
  rw [onLine, h]
  generalize ∑ s : Seat L with s.2.val < L.n s.1, n s.1 = m
  have : (0 : ℝ) ≤ m := m.cast_nonneg
  norm_num [rates, Adaptive.calls]; linarith
theorem claims : Claims := ⟨floor, failures, chain, reads, empty⟩
end Graupel.Reshare.Moves.Sizes
