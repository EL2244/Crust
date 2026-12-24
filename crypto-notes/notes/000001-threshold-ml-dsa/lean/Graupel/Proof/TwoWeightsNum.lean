import Graupel.Proof.FloodLock
import Graupel.Proof.TwoWeightsSpec
import Graupel.Proof.WeightsNum
namespace Graupel.Proof.Two.Weights
export Graupel.Proof.Weights (chance_map each_push each_unif mass root_mass)
end Graupel.Proof.Two.Weights
set_option exponentiation.threshold 600
noncomputable section
namespace Graupel.Proof.Two.Weights
open Classical Function Common
open Graupel.Reshare.Range (chance vectors weights weight chance_eq)
open scoped ENNReal

theorem eps_pos : 0 < eps := by unfold eps; positivity
theorem ofReal_eps : ENNReal.ofReal eps = 2 ^ (-233.5 : ℝ) := by
  rw [eps, ← ENNReal.ofReal_rpow_of_pos (by norm_num)]
  simp
theorem law_decode : (unif Drawn).map decode = vectors 46080 := by
  have one : weights 46080 = (unif (Fin 46080 → Fin 256)).map fun v k => ((v k).val : ℤ) - 128 := by
    rw [← each_unif]; exact each_push (fun _ => unif (Fin 256)) fun k => (k.val : ℤ) - 128
  rw [vectors, one, each_push, each_unif]; rfl
theorem decodes : Decodes := ⟨law_decode, fun E h => by rwa [← chance_map _ decode E, law_decode, ofReal_eps]⟩

theorem eps_le : eps ≤ 1.4143 / 2 ^ 234 :=
  (Flood.two_le (-234) 1 2 1.4143 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)
theorem root_eps : √eps ≤ 1.19 / 2 ^ 117 := Real.sqrt_le_iff.2 ⟨by positivity, eps_le.trans (by norm_num)⟩
theorem figures : Figures := by
  have m : 0 < mass := by unfold mass; positivity
  have e := eps_pos
  refine ⟨fun d q N hd hq hN => ?_, fun d q hd hq => ?_, fun d q hd hq => ?_, ?_⟩
  · refine pow_le_pow_left₀ (by positivity) ?_ 2
    have s : √(2 ^ 22 * (q + N) * mass) ≤ √(2 ^ 22 * q * mass) + √(2 ^ 22 * N * mass) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      have : 0 ≤ 2 * √(2 ^ 22 * q * mass) * √(2 ^ 22 * N * mass) := by positivity
      linarith
    rw [grows, floor, Real.sqrt_mul e.le, Real.sqrt_mul e.le]
    linarith
  · have t : 0 ≤ d * q := by positivity
    have s : √(2 ^ 22 * q * mass) ≤ 1 / 2 ^ 245 * √(d * q) := by
      rw [← root_mass, ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      have : 0 ≤ 2 ^ 22 * mass * ((d - 1) * q) := by have := sub_nonneg.2 hd; positivity
      linarith
    have g : grows d q ≤ 2.381 / 2 ^ 117 * √(d * q) := by
      rw [grows, Real.sqrt_mul e.le]
      have := mul_le_mul_of_nonneg_right root_eps (Real.sqrt_nonneg (d * q))
      have c : (2 * (1.19 / 2 ^ 117) + 2 * (1 / 2 ^ 245) : ℝ) ≤ 2.381 / 2 ^ 117 := by norm_num
      have := mul_le_mul_of_nonneg_right c (Real.sqrt_nonneg (d * q))
      linarith
    have := pow_le_pow_left₀ (by unfold grows; positivity) g 2
    rw [mul_pow, Real.sq_sqrt t] at this
    have k := Flood.two_le (x := 39.4) 39 2 5 1.32 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine (mul_le_mul k this (by positivity) (by positivity)).trans ?_
    norm_num; linarith
  · have t : 0 < d * q := by positivity
    have g : (2 * √(eps * (d * q))) ^ 2 ≤ grows d q ^ 2 :=
      pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (by positivity)) 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at g
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left g (by positivity))
    have k := Flood.le_two (x := 39.6) 39 3 5 1.515 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have j : 1.414 / 2 ^ 234 ≤ eps :=
      le_trans (by norm_num) (Flood.le_two (-234) 1 2 1.414 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    refine lt_of_lt_of_le ?_ (mul_le_mul k (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right j t.le) (by norm_num))
      (by positivity) (by positivity))
    norm_num; linarith
  · have a : √(eps * 2 ^ 84) = √eps * 2 ^ 42 := by
      rw [Real.sqrt_mul e.le, show (2 : ℝ) ^ 84 = (2 ^ 42) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
    have b : √(2 ^ 22 * 2 ^ 84 * mass) = 1 / 2 ^ 203 := by
      rw [mass, show (2 : ℝ) ^ 22 * 2 ^ 84 * (1 / 2 ^ 512) = (1 / 2 ^ 203) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
    have g : floor (2 ^ 84) ≤ 1.2 / 2 ^ 75 := by
      rw [floor, a, b]
      have := mul_le_mul_of_nonneg_right root_eps (show (0 : ℝ) ≤ 2 ^ 42 by positivity)
      exact (add_le_add_left this _).trans (by norm_num)
    exact (pow_le_pow_left₀ (by unfold floor; positivity) g 2).trans (by norm_num)
end Graupel.Proof.Two.Weights
