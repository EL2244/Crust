import Graupel.Proof.FloodLock
import Graupel.Proof.FloodTheta
import Graupel.Proof.TwoFloodSpec
open Common
namespace Graupel.Proof.Two.Flood
export Graupel (realQ)
export Graupel.Proof.Flood (le_two noise part_le two_le two_small)
end Graupel.Proof.Two.Flood
noncomputable section
namespace Graupel.Proof.Two.Flood
open Classical Finset Real
open Shared.FlRgSmGraupel.Gadget.Fresh (rmul nega)

theorem added_le : 0 ≤ added ∧ added ≤ 729 / 2 ^ 122 + (1 / 2 ^ 107 + 1 / 2 ^ 110) := by
  have := two_small (k := 122.55) 122 (by norm_num)
  have := two_small (k := 107) 107 (by norm_num)
  have := two_small (k := 110.09) 110 (by norm_num)
  unfold added; exact ⟨by positivity, by linarith⟩
theorem lockShift : LockShift := fun a D El Eb n h i => by
  obtain ⟨n0, n1⟩ := added_le
  have l (k) := part_le (h.mult k) (h.ternary k) (h.lane k) h.onL n0 (h.const k) i
  have b := part_le (h.mult 4) (h.ternary 4) (h.lane 4) h.onB n0 (h.const 4) i
  have s : |∑ k : Fin 4, 769 ^ k.val * (a k.castSucc).real.dot (El • (D k.castSucc).real + n k.castSucc) i| ≤
      ∑ k : Fin 4, 769 ^ k.val * (384 * (729 * 2 ^ (-101.49 : ℝ) + 32 * added)) :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => by
      rw [abs_mul, abs_of_nonneg (by positivity)]; exact mul_le_mul_of_nonneg_left (l _) (by positivity))
  have e1 := two_le (x := -101.49) (-102) 51 100 1.42406 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e2 := two_small (k := 123) 123 (by norm_num)
  have e3 := le_two (x := -43.63) (-44) 37 100 1.2923 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [← sum_mul, show ∑ k : Fin 4, (769 : ℝ) ^ k.val = 455348740 by norm_num [Fin.sum_univ_four]] at s
  rw [abs_mul, abs_of_nonneg (by positivity), noise]
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add s b)) (by positivity)).trans ?_
  norm_num at e1 e2 e3 n1 ⊢; linarith
theorem noises : Noises := by
  have a1 := two_small (k := 120.5) 120 (by norm_num)
  have a2 := two_le (x := -104.3) (-105) 7 10 1.62451 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a3 := two_small (k := 142) 142 (by norm_num)
  have a4 := le_two (x := -101.49) (-102) 51 100 1.42404 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b1 := two_small (k := 121.5) 121 (by norm_num)
  have b2 := le_two (x := -93.3) (-94) 7 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c1 := two_le (x := -101.49) (-102) 51 100 1.42406 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c2 := two_small (k := 122.55) 122 (by norm_num)
  have c3 := le_two (x := -55.14) (-56) 43 50 1.815 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have d1 : √1280 ≤ 35.78 := sqrt_le_iff.2 (by norm_num)
  have d2 := le_two (x := -114.8) (-115) 1 5 1.1486 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e1 : √46080 ≤ 214.67 := sqrt_le_iff.2 (by norm_num)
  have e2 : √3 ≤ 1.7321 := sqrt_le_iff.2 (by norm_num)
  have e3 := le_two (x := 30.91) 30 91 100 1.879 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨le_trans ?_ a4, le_trans ?_ b2, le_trans ?_ c3, le_trans ?_ d2, le_trans ?_ e3⟩
  · exact le_trans (add_le_add (add_le_add (add_le_add a1 (mul_le_mul_of_nonneg_left a2 (by norm_num))) a3) le_rfl) (by norm_num [realQ])
  · exact le_trans (mul_le_mul_of_nonneg_left b1 (by positivity)) (by norm_num [q])
  · exact le_trans (mul_le_mul_of_nonneg_left (add_le_add c1 c2) (by positivity)) (by norm_num)
  · rw [div_le_iff₀ (by norm_num [realQ])]; norm_num [realQ, q]; linarith
  · exact le_trans (b := 128 * 214.67 * (1.7321 * 42200)) (by gcongr) (by norm_num)
end Graupel.Proof.Two.Flood
