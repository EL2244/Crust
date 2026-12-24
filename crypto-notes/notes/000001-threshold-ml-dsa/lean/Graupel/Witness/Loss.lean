import Common.Tools.ChallengeLaw
import Graupel.Witness.Bound
import Graupel.Witness.LossSpec
/-! # Graupel: the size of the bounds for the count at the last message, proved -/
noncomputable section
namespace Graupel.Sizes
open Real Graupel.Proof.Two.Flood

theorem rejection_le {a b : ℝ} (l : (1.6291 + a) * (449 / 450) + 0.1151 ≤ b) :
    rejection (2 ^ (1.21 : ℝ) * 2 ^ a) ≤ 2 ^ b + 2 ^ (-137 : ℤ) * 1.3196 := by
  have k : 0 < keyTestRate := lt_of_lt_of_le (by norm_num) rate
  have t : (4 / 3 : ℝ) ≤ 2 ^ (0.419 : ℝ) := le_trans (by norm_num) ((le_two (x := 5 / 12) 0 5 12 1.3334 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).trans (rpow_le_rpow_of_exponent_le one_le_two (by norm_num)))
  have i : keyTestRate⁻¹ ≤ 2 ^ (0.419 : ℝ) := (inv_le_of_inv_le₀ (by norm_num) (by rw [inv_div]; exact rate)).trans t
  have y : 2 ^ (0.0001 : ℝ) / keyTestRate * (2 ^ (1.21 : ℝ) * 2 ^ a) ≤ 2 ^ (1.6291 + a) :=
    calc _ ≤ (2 : ℝ) ^ (0.0001 : ℝ) * 2 ^ (0.419 : ℝ) * (2 ^ (1.21 : ℝ) * 2 ^ a) := by rw [div_eq_mul_inv]; gcongr
      _ ≤ _ := by
        rw [← rpow_add two_pos, ← rpow_add two_pos, ← rpow_add two_pos]
        exact rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have z := power_le (θ := 449 / 450) (by positivity) y (by norm_num) le_rfl
  refine add_le_add ((mul_le_mul_of_nonneg_left z (by positivity)).trans ?_) least_le
  rw [← rpow_add two_pos]
  exact rpow_le_rpow_of_exponent_le one_le_two (by linarith)
set_option exponentiation.threshold 400 in
theorem atLastMessage : AtLastMessage := by
  obtain ⟨n0, n⟩ := calls_le
  have r0 (a : ℝ) := (rejection_mono (c := 2 ^ (1.21 : ℝ) * 2 ^ a) (by positivity) le_rfl).1
  have r := (rejection_le (a := -128) (b := -126 + 1 / 39) (by norm_num)).trans (add_le_add_left
    (two_le (-126) 1 39 1.018 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) _)
  have inside (a : ℝ) : (0 : ℝ) ≤ 1.048 * (0 + calls (2 ^ 84) (2 ^ 64) / 2 ^ 255 + rejection (2 ^ (1.21 : ℝ) * 2 ^ a)) :=
    mul_nonneg (by norm_num) (add_nonneg (add_nonneg le_rfl n0) (r0 a))
  refine ⟨?_, ⟨(zero_add _).ge.trans (le_add_of_nonneg_right (rpow_nonneg (inside _) _)), ?_⟩, ?_⟩
  · have b := le_two (x := -126 + 1 / 10) (-126) 1 10 1.0717 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have u := power_le (θ := 4095 / 4096) (b := -126 + 2 / 15) (inside (-128)) (le_trans ((mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add le_rfl n) r) (by norm_num)).trans (by norm_num)) b) (by norm_num) (by norm_num)
    have d := two_le (x := -126 + 2 / 15) (-126) 2 15 1.0969 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have c := le_two (x := -125.8) (-126) 1 5 1.148 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact le_trans (add_le_add (add_le_add le_rfl error_le) (u.trans d)) (le_trans (by norm_num) c)
  · have s := (rejection_le (a := -139) (b := -137 + 1 / 10) (by norm_num)).trans (add_le_add_left
      (two_le (-137) 1 10 1.0718 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) _)
    have u := power_le (θ := 4095 / 4096) (b := -136 + 2 / 5) (inside (-139)) (le_trans ((mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add le_rfl n) s) (by norm_num)).trans (by norm_num))
      (le_two (x := -136 + 1 / 3) (-136) 1 3 1.259 (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num) (by norm_num)
    have d := two_le (x := -136 + 2 / 5) (-136) 2 5 1.3196 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have c := le_two (x := -130.8) (-131) 1 5 1.148 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact le_trans (add_le_add (add_le_add le_rfl error_le) (u.trans d)) (le_trans (by norm_num) c)
  · have root {x y : ℝ} (y0 : 0 ≤ y) (h : x ≤ y ^ 2) : √x ≤ y := sqrt_le_iff.2 ⟨y0, h⟩
    have a : √(0 + rejection (2 ^ (1.21 : ℝ) * 2 ^ (-128 : ℝ))) ≤ 1.0093 / 2 ^ 63 := root (by norm_num) (by
      rw [zero_add]; exact r.trans (by norm_num))
    have b : √(2 ^ 90 / 2 ^ 252) ≤ 1 / 2 ^ 81 := root (by norm_num) (by norm_num)
    have z := pow_le_pow_left₀ (by positivity) (add_le_add a b) 2
    have c := le_two (x := -126 + 1 / 10) (-126) 1 10 1.0717 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have u := power_le (θ := 4095 / 4096) (b := -126 + 2 / 15) (by positivity)
      ((mul_le_mul_of_nonneg_left z (show (0 : ℝ) ≤ 1.048 by norm_num)).trans (le_trans (by norm_num) c)) (by norm_num)
      (by norm_num)
    have d := two_le (x := -126 + 2 / 15) (-126) 2 15 1.0969 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have e := two_small (k := 193) 193 (by norm_num)
    have f := root (y := 1.0633 / 2 ^ 63) (by norm_num)
      ((add_le_add (add_le_add error_le e) (u.trans d)).trans (by norm_num))
    have g : √(2 ^ 90 / 2 ^ 316) ≤ 1 / 2 ^ 113 := root (by norm_num) (by norm_num)
    have h := le_two (x := -125.8) (-126) 1 5 1.148 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [quantumBound]
    rw [zero_add]
    exact (pow_le_pow_left₀ (by positivity) (add_le_add (add_le_add f g) le_rfl) 2).trans (le_trans (by norm_num) h)
set_option exponentiation.threshold 400 in
theorem withMsis : WithMsis := by
  unfold WithMsis
  intro n
  have n0 : 0 ≤ n / 2 ^ 255 ∧ n / 2 ^ 255 ≤ 1 / 2 ^ 168 ∧ n ^ 2 / 2 ^ 387 ≤ 1 / 2 ^ 200 := by norm_num [n, calls]
  have r0 := (rejection_mono (c := 2 ^ (1.21 : ℝ) * 2 ^ (-128 : ℝ)) (by positivity) le_rfl).1
  have r := (rejection_le (a := -128) (b := -126 + 1 / 39) (by norm_num)).trans (add_le_add_left
    (two_le (-126) 1 39 1.018 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) _)
  have b := le_two (x := -126 + 1 / 10) (-126) 1 10 1.0717 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have u := power_le (θ := 4095 / 4096) (b := -126 + 2 / 15) (mul_nonneg (by norm_num) (add_nonneg (add_nonneg le_rfl n0.1) r0))
    (le_trans ((mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl n0.2.1) r) (show (0 : ℝ) ≤ 1.048 by norm_num)).trans
      (by norm_num)) b) (by norm_num) (by norm_num)
  have d := two_le (x := -126 + 2 / 15) (-126) 2 15 1.0969 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c := le_two (x := -125.5) (-126) 1 2 1.414 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact le_trans (add_le_add (add_le_add (two_small 128 (by norm_num)) n0.2.2)
    (add_le_add (add_le_add le_rfl error_le) (u.trans d))) (le_trans (by norm_num) c)
set_option exponentiation.threshold 800 in
theorem replaced : Replaced := by
  unfold Replaced
  intro x m c
  obtain ⟨n0, n⟩ := calls_le
  have x1 : x ≤ 1 / 2 ^ 128 := two_small 128 (by norm_num)
  have x0 : 0 ≤ x := by positivity
  have m0 : 0 ≤ m := by positivity
  have m1 : m ≤ 67 * (1 / 2 ^ 128) + 1 / 2 ^ 200 := add_le_add (by linarith) (by norm_num)
  have e : c = 2 ^ (1.21 : ℝ) * 2 ^ (-127 : ℝ) := congrArg _ (by
    rw [show (-127 : ℝ) = 1 + -128 by norm_num, rpow_add two_pos, rpow_one])
  have r0 := (rejection_mono (c := c) (by positivity) le_rfl).1
  have r : rejection c ≤ _ := e ▸ (rejection_le (a := -127) (b := -125 + 1 / 39) (by norm_num)).trans (add_le_add_left
    (two_le (-125) 1 39 1.018 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) _)
  have inner {n : ℝ} (n0 : 0 ≤ n / 2 ^ 255) (n1 : n / 2 ^ 255 ≤ 1 / 2 ^ 168) :
      (1.048 * (m + n / 2 ^ 255 + rejection c)) ^ (4095 / 4096 : ℝ) ≤ 2 ^ (-122 : ℤ) * 1.26 :=
    (power_le (θ := 4095 / 4096) (b := -122 + 1 / 3) (mul_nonneg (by norm_num) (add_nonneg (add_nonneg m0 n0) r0))
      (le_trans ((mul_le_mul_of_nonneg_left (add_le_add (add_le_add m1 n1) r) (show (0 : ℝ) ≤ 1.048 by norm_num)).trans
        (by norm_num)) (le_two (x := -122 + 3 / 10) (-122) 3 10 1.2311 (by norm_num) (by norm_num) (by norm_num) (by norm_num)))
      (by norm_num) (by norm_num)).trans
      (two_le (x := -122 + 1 / 3) (-122) 1 3 1.26 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have f := le_two (x := -121.5) (-122) 1 2 1.414 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨le_trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left x1 (by norm_num)) error_le) (inner n0 n))
    (le_trans (by norm_num) f), ?_, ?_⟩
  rotate_left
  · intro k
    have k0 : 0 ≤ k / 2 ^ 255 ∧ k / 2 ^ 255 ≤ 1 / 2 ^ 168 ∧ k ^ 2 / 2 ^ 387 ≤ 1 / 2 ^ 200 := by norm_num [k, calls]
    exact le_trans (add_le_add (add_le_add x1 k0.2.2) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left x1 (by norm_num))
      error_le) (inner k0.1 k0.2.1))) (le_trans (by norm_num) f)
  · have root {x y : ℝ} (y0 : 0 ≤ y) (h : x ≤ y ^ 2) : √x ≤ y := sqrt_le_iff.2 ⟨y0, h⟩
    have a : √(m + rejection c) ≤ 8.6688 / 2 ^ 64 := root (by norm_num) ((add_le_add m1 r).trans (by norm_num))
    have b : √(2 ^ 88 / 2 ^ 252) ≤ 1 / 2 ^ 81 := root (by norm_num) (by norm_num)
    have z := pow_le_pow_left₀ (by positivity) (add_le_add a b) 2
    have k := le_two (x := -122 + 3 / 10) (-122) 3 10 1.2311 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have u := power_le (θ := 4095 / 4096) (b := -122 + 1 / 3) (by positivity)
      ((mul_le_mul_of_nonneg_left z (show (0 : ℝ) ≤ 1.048 by norm_num)).trans (le_trans (by norm_num) k)) (by norm_num)
      (by norm_num)
    have d := two_le (x := -122 + 1 / 3) (-122) 1 3 1.26 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have y := root (y := 8.9876 / 2 ^ 64) (by norm_num)
      ((add_le_add (add_le_add error_le (two_small (k := 193) 193 (by norm_num))) (u.trans d)).trans (by norm_num))
    have g : √(2 ^ 88 / 2 ^ 316) ≤ 1 / 2 ^ 113 := root (by norm_num) (by norm_num)
    simp only [quantumBound]
    exact (add_le_add (mul_le_mul_of_nonneg_left x1 (by norm_num))
      (pow_le_pow_left₀ (by positivity) (add_le_add (add_le_add y g) le_rfl) 2)).trans (le_trans (by norm_num) f)
set_option exponentiation.threshold 400 in
theorem collisionsSize : Collisions := by norm_num [Collisions, collisions, calls]
set_option exponentiation.threshold 400 in
theorem searched : Searched := by
  unfold Searched
  intro N
  have ball : 9 * 2 ^ 222 ≤ Common.Ball.card ∧ Common.Ball.card < 2 ^ 226 := by
    rw [Common.card_Ball, Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
  have low : (9 * 2 ^ 222 : ℝ) ≤ N := by simp only [N]; exact_mod_cast ball.1
  have high : N < (2 : ℝ) ^ 226 := by simp only [N]; exact_mod_cast ball.2
  have N0 : 0 < N := lt_of_lt_of_le (by positivity) low
  have root {x y : ℝ} (y0 : 0 ≤ y) (h : x ≤ y ^ 2) : √x ≤ y := sqrt_le_iff.2 ⟨y0, h⟩
  refine ⟨⟨(div_le_iff₀ N0).2 (by linarith), (lt_div_iff₀ N0).2 (by linarith)⟩,
    ⟨(div_le_iff₀ N0).2 (by linarith), (lt_div_iff₀ N0).2 (by linarith)⟩, ⟨(div_le_iff₀ N0).2 (by linarith), ?_⟩, ?_⟩
  · have r := (rejection_le (a := -103) (b := -101) (by norm_num)).trans (add_le_add_left (two_small 101 (by norm_num)) _)
    have a : √(0 + rejection (2 ^ (1.21 : ℝ) * 2 ^ (-103 : ℝ))) ≤ 1.4143 / 2 ^ 51 := root (by norm_num) (by
      rw [zero_add]; exact r.trans (by norm_num))
    have b : √(2 ^ 120 / 2 ^ 252) ≤ 1 / 2 ^ 66 := root (by norm_num) (by norm_num)
    have z := pow_le_pow_left₀ (by positivity) (add_le_add a b) 2
    have c := le_two (x := -101 + 1 / 10) (-101) 1 10 1.0717 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have u := power_le (θ := 4095 / 4096) (b := -101 + 2 / 15) (by positivity)
      ((mul_le_mul_of_nonneg_left z (show (0 : ℝ) ≤ 1.048 by norm_num)).trans (le_trans (by norm_num) c)) (by norm_num)
      (by norm_num)
    have d := two_le (x := -101 + 2 / 15) (-101) 2 15 1.0969 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have f := root (y := 1.4812 / 2 ^ 51) (by norm_num)
      ((add_le_add (add_le_add error_le (two_small (k := 193) 193 (by norm_num))) (u.trans d)).trans (by norm_num))
    have g : √(2 ^ 120 / 2 ^ 316) ≤ 1 / 2 ^ 98 := root (by norm_num) (by norm_num)
    have h := le_two (x := -100.8) (-101) 1 5 1.148 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [quantumBound]
    rw [zero_add]
    exact (pow_le_pow_left₀ (by positivity) (add_le_add (add_le_add f g) le_rfl) 2).trans (le_trans (by norm_num) h)
  · obtain ⟨n0, n⟩ := calls_le
    have r0 := (rejection_mono (c := 2 ^ (1.21 : ℝ) * 2 ^ (84 - 181 : ℝ)) (by positivity) le_rfl).1
    have r := (rejection_le (a := 84 - 181) (b := -95) (by norm_num)).trans (add_le_add_left (two_small 95 (by norm_num)) _)
    have u := power_le (θ := 4095 / 4096) (b := -95 + 2 / 15) (mul_nonneg (by norm_num) (add_nonneg (add_nonneg le_rfl n0) r0))
      (le_trans ((mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl n) r) (show (0 : ℝ) ≤ 1.048 by norm_num)).trans
        (by norm_num)) (le_two (x := -95 + 1 / 10) (-95) 1 10 1.0717 (by norm_num) (by norm_num) (by norm_num) (by norm_num)))
      (by norm_num) (by norm_num)
    have d := two_le (x := -95 + 2 / 15) (-95) 2 15 1.0969 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have c := le_two (x := -94.8) (-95) 1 5 1.148 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact le_trans (add_le_add (add_le_add le_rfl error_le) (u.trans d)) (le_trans (by norm_num) c)
end Graupel.Sizes
