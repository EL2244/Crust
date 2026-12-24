import Graupel.Proof.StockRate
import Graupel.Proof.TwoFloodLock
import Graupel.Witness.BoundSpec
/-! # Graupel: the size of the bounds, proved -/
noncomputable section
namespace Graupel.Sizes
open Real Graupel.Proof.Two.Flood

theorem rate : Rate := Proof.Sign.Stock.rate
theorem rejection_zero : rejection 0 = 2 ^ (-136.6 : ℝ) := by
  rw [rejection, mul_zero, zero_rpow (by norm_num), mul_zero, zero_add]
theorem rejection_mono {c c' : ℝ} (c0 : 0 ≤ c) (l : c ≤ c') : 0 ≤ rejection c ∧ rejection c ≤ rejection c' := by
  have k : 0 ≤ keyTestRate := le_trans (by norm_num) rate
  unfold rejection; exact ⟨by positivity, by gcongr⟩
theorem rising : Rising := fun n n' ε ε' a a' b b' c c' n0 ε0 b0 c0 hn hε ha hb hc => by
  obtain ⟨r0, r⟩ := rejection_mono c0 hc
  simp only [bound, quantumBound]
  constructor <;> gcongr
theorem power_le {x a θ b : ℝ} (x0 : 0 ≤ x) (h : x ≤ 2 ^ a) (θ0 : 0 ≤ θ) (l : a * θ ≤ b) : x ^ θ ≤ 2 ^ b :=
  (rpow_le_rpow x0 h θ0).trans (by rw [← rpow_mul zero_le_two]; exact rpow_le_rpow_of_exponent_le one_le_two l)
theorem calls_le : 0 ≤ calls (2 ^ 84) (2 ^ 64) / 2 ^ 255 ∧ calls (2 ^ 84) (2 ^ 64) / 2 ^ 255 ≤ 1 / 2 ^ 168 := by
  norm_num [calls]
theorem least_le : (2 : ℝ) ^ (-136.6 : ℝ) ≤ 2 ^ (-137 : ℤ) * 1.3196 :=
  two_le (-137) 2 5 1.3196 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem error_le : (2 : ℝ) ^ (-130.9 : ℝ) ≤ 2 ^ (-131 : ℤ) * 1.0718 :=
  two_le (-131) 1 10 1.0718 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem floor : Floor := by
  obtain ⟨n0, n⟩ := calls_le
  have p := rpow_nonneg zero_le_two (-136.6 : ℝ)
  have a := least_le; have e := error_le
  have b := le_two (x := -136.5) (-137) 1 2 1.414 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c := le_two (x := -130.8) (-131) 1 5 1.148 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have d := two_le (x := -136.4) (-137) 3 5 1.516 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have u : (1.048 * (0 + calls (2 ^ 84) (2 ^ 64) / 2 ^ 255 + 2 ^ (-136.6 : ℝ)) : ℝ) ^ (4095 / 4096 : ℝ) ≤ 2 ^ (-136.4 : ℝ) :=
    power_le (a := -136.5) (by linarith) (le_trans (by norm_num at a n ⊢; linarith) b) (by norm_num) (by norm_num)
  simp only [Floor, bound, rejection_zero]
  exact ⟨by linarith, le_trans (add_le_add (add_le_add le_rfl e) (u.trans d)) (le_trans (by norm_num) c)⟩
theorem least : Least := fun n n0 => by
  have p := rpow_nonneg zero_le_two (-136.6 : ℝ)
  have q : 0 ≤ n / 2 ^ 255 := by positivity
  simp only [bound, rejection_zero, zero_add]
  exact (self_le_rpow_of_le_one p (least_le.trans (by norm_num)) (by norm_num)).trans (rpow_le_rpow p (by linarith) (by norm_num))
theorem loss : Loss := by
  obtain ⟨n0, n⟩ := calls_le
  have k : 0 < keyTestRate := lt_of_lt_of_le (by norm_num) rate
  have y : 2 ^ (0.0001 : ℝ) / keyTestRate * 2 ^ (-128 : ℝ) ≤ 2 ^ (-127.58 : ℝ) := by
    have t : (4 / 3 : ℝ) ≤ 2 ^ (0.419 : ℝ) := le_trans (by norm_num) ((le_two (x := 5 / 12) 0 5 12 1.3334 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).trans (rpow_le_rpow_of_exponent_le one_le_two (by norm_num)))
    have i : keyTestRate⁻¹ ≤ 2 ^ (0.419 : ℝ) := (inv_le_of_inv_le₀ (by norm_num) (by rw [inv_div]; exact rate)).trans t
    calc _ ≤ (2 : ℝ) ^ (0.0001 : ℝ) * 2 ^ (0.419 : ℝ) * 2 ^ (-128 : ℝ) := by rw [div_eq_mul_inv]; gcongr
      _ ≤ _ := by rw [← rpow_add two_pos, ← rpow_add two_pos]; exact rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  have z := power_le (θ := 449 / 450) (b := -127.29) (by positivity) y (by norm_num) (by norm_num)
  have r : rejection (2 ^ (-128 : ℝ)) ≤ 2 ^ (-128 : ℤ) * 1.782 + 2 ^ (-137 : ℤ) * 1.3196 := by
    refine add_le_add ((mul_le_mul_of_nonneg_left z (by positivity)).trans ?_) least_le
    rw [← rpow_add two_pos]
    exact (rpow_le_rpow_of_exponent_le one_le_two (by norm_num)).trans
      (two_le (x := -128 + 5 / 6) (-128) 5 6 1.782 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have r0 := (rejection_mono (c := 2 ^ (-128 : ℝ)) (by positivity) le_rfl).1
  have b := le_two (x := -128 + 10 / 11) (-128) 10 11 1.877 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have u : (1.048 * (0 + calls (2 ^ 84) (2 ^ 64) / 2 ^ 255 + rejection (2 ^ (-128 : ℝ))) : ℝ) ^ (4095 / 4096 : ℝ) ≤
      2 ^ (-127.05 : ℝ) :=
    power_le (a := -128 + 10 / 11) (mul_nonneg (by norm_num) (add_nonneg (add_nonneg le_rfl n0) r0))
      (le_trans ((mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl n) r) (by norm_num)).trans (by norm_num)) b) (by norm_num) (by norm_num)
  have d := two_le (x := -127.05) (-128) 19 20 1.932 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c := le_two (x := -126.9) (-127) 1 10 1.07 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact le_trans (add_le_add (add_le_add le_rfl error_le) (u.trans d)) (le_trans (by norm_num) c)
set_option exponentiation.threshold 400 in
theorem quantumFloor : QuantumFloor := by
  have root {x y : ℝ} (y0 : 0 ≤ y) (h : x ≤ y ^ 2) : √x ≤ y := sqrt_le_iff.2 ⟨y0, h⟩
  have a : √(0 + 2 ^ (-136.6 : ℝ)) ≤ 0.21 / 2 ^ 66 := root (by norm_num) (by
    rw [zero_add]; exact least_le.trans (by norm_num))
  have b : √(2 ^ 120 / 2 ^ 252) ≤ 1 / 2 ^ 66 := root (by norm_num) (by norm_num)
  have z : (√(0 + 2 ^ (-136.6 : ℝ)) + √(2 ^ 120 / 2 ^ 252)) ^ 2 ≤ (1.21 / 2 ^ 66) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have c := le_two (x := -132 + 5 / 8) (-132) 5 8 1.54 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have u := power_le (a := -132 + 5 / 8) (θ := 4095 / 4096) (b := -132 + 2 / 3) (by positivity)
    ((mul_le_mul_of_nonneg_left z (show (0 : ℝ) ≤ 1.048 by norm_num)).trans (le_trans (by norm_num) c)) (by norm_num) (by norm_num)
  have d := two_le (x := -132 + 2 / 3) (-132) 2 3 1.588 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e := two_small (k := 193) 193 (by norm_num)
  have f := root (y := 0.97 / 2 ^ 65) (by norm_num) ((add_le_add (add_le_add error_le e) (u.trans d)).trans (by norm_num))
  have g : √(2 ^ 120 / 2 ^ 316) ≤ 1 / 2 ^ 98 := root (by norm_num) (by norm_num)
  have h : (1 / 2 ^ 65 : ℝ) ^ 2 = 2 ^ (-130 : ℝ) := by rw [rpow_neg zero_le_two]; norm_num
  simp only [QuantumFloor, quantumBound, rejection_zero, ← h]
  rw [zero_add]
  exact pow_le_pow_left₀ (by positivity) ((add_le_add (add_le_add f g) le_rfl).trans (by norm_num)) 2
theorem empty : Empty := by
  have p := rpow_nonneg zero_le_two (-136.6 : ℝ); have p' := rpow_nonneg zero_le_two (-193 : ℝ)
  simp only [Empty, bound, quantumBound, rejection_zero, zero_add, div_self (pow_ne_zero _ (two_ne_zero (α := ℝ))), sqrt_one]
  refine ⟨one_le_rpow (by linarith) (by norm_num), one_le_pow₀ ?_⟩
  have : (1 : ℝ) ≤ 2 ^ 252 / 2 ^ 250 := by norm_num
  linarith [sqrt_nonneg (2 ^ (-193 : ℝ) + (1.048 * (√(2 ^ (-136.6 : ℝ)) + 1) ^ 2) ^ (4095 / 4096 : ℝ)),
    sqrt_nonneg (2 ^ 252 / 2 ^ 316 : ℝ)]
theorem claims : Claims := ⟨rate, rising, floor, least, loss, quantumFloor, empty⟩
end Graupel.Sizes
