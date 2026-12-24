import Pingo.Scores.Proof.Fixed.CentreRing

/-! # The integers behind `inv` and `phi` at one root -/
noncomputable section
namespace Pingo.Scores.Fixed
open Finset hiding val
open Real Pingo.Relation Pingo.Squares

theorem floor_near (a : ℤ) {b : ℤ} (hb : 0 < b) : |((a / b : ℤ) : ℝ) - a / b| ≤ 1 := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h1 : ((a / b : ℤ) : ℝ) * b ≤ a := by exact_mod_cast Int.ediv_mul_le a hb.ne'
  have h2 : (a : ℝ) < (a / b : ℤ) * b + b := by
    exact_mod_cast (by have := Int.lt_ediv_add_one_mul_self a hb; linarith : a < a / b * b + b)
  rw [abs_le]
  constructor
  · rw [neg_le_sub_iff_le_add, div_le_iff₀ hb']; linarith
  · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hb']; linarith

theorem floor_pow (a : ℤ) (n : ℕ) : |((a / 2 ^ n : ℤ) : ℝ) - a / 2 ^ n| ≤ 1 := by
  simpa using floor_near a (b := 2 ^ n) (by positivity)

theorem inverse_near {k ϖ : ℝ} {A : ℤ} (k0 : 2⁻¹ ^ 10 ≤ k) (k1 : k ≤ 0.086) (hϖ : 6000000 ≤ ϖ) (hA : |A - 2 ^ 120 * (ϖ * k)| ≤ 2 ^ 25) :
    |((round (2 ^ 96 * ϖ) * 2 ^ 96 / (A / 2 ^ 24) : ℤ) : ℝ) - 2 ^ 96 / k| ≤ 2 := by
  have kp : 0 < k := lt_of_lt_of_le (by positivity) k0
  have q : 5800 ≤ ϖ * k := le_trans (by norm_num) (mul_le_mul hϖ k0 (by positivity) (by linarith))
  have b := abs_le.1 (floor_pow A 24)
  have a := abs_le.1 hA
  have p := abs_le.1 (abs_sub_round (2 ^ 96 * ϖ))
  set B : ℤ := A / 2 ^ 24
  set P : ℤ := round (2 ^ 96 * ϖ)
  have b1 : 2 ^ 96 * (ϖ * k) - 3 ≤ B := by norm_num at a b ⊢; linarith
  have b2 : B ≤ 2 ^ 96 * (ϖ * k) + 3 := by norm_num at a b ⊢; linarith
  have b3 : (2 ^ 96 * 5799 : ℝ) ≤ B := by norm_num at b1 ⊢; linarith
  have B0 : (0 : ℝ) < B := lt_of_lt_of_le (by norm_num) b3
  have f := floor_near (P * 2 ^ 96) (show 0 < B by exact_mod_cast B0)
  have g : |((P * 2 ^ 96 : ℤ) : ℝ) / B - 2 ^ 96 / k| ≤ 1 := by
    have e : ((P * 2 ^ 96 : ℤ) : ℝ) / B - 2 ^ 96 / k = 2 ^ 96 * (P * k - B) / (B * k) := by
      rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat]; field_simp
    have n : |P * k - B| ≤ 4 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    have m : (2 ^ 96 * 4 : ℝ) ≤ B * k := le_trans (by norm_num) (mul_le_mul b3 k0 (by positivity) B0.le)
    rw [e, abs_div, abs_mul, abs_of_pos (mul_pos B0 kp), abs_of_pos (by positivity), div_le_one (mul_pos B0 kp)]
    exact (mul_le_mul_of_nonneg_left n (by positivity)).trans m
  exact (abs_sub_le _ _ _).trans ((add_le_add f g).trans (by norm_num))

theorem phi_near {K Γ : ℝ} {i G : ℤ} (K0 : 11 ≤ K) (K1 : K ≤ 1024) (Γ0 : 0 ≤ Γ) (Γ1 : Γ * K ^ 2 ≤ 0.99) (hi : |i - 2 ^ 96 * K| ≤ 2)
    (hG : |G - 2 ^ 120 * Γ| ≤ 514) :
    |((i ^ 2 / 2 ^ 96 * 2 ^ 96 / (2 ^ 96 + isqrt ((2 ^ 96 - G * (i ^ 2 / 2 ^ 96) / 2 ^ 120) * 2 ^ 96)) : ℤ) : ℝ) -
      2 ^ 96 * (K ^ 2 / (1 + √(1 - Γ * K ^ 2)))| ≤ 700 * K ^ 2 := by
  set j : ℤ := i ^ 2 / 2 ^ 96 with ej
  obtain ⟨T, eT⟩ : ∃ T : ℝ, T = 2 ^ 96 := ⟨_, rfl⟩
  have cT : ((2 ^ 96 : ℤ) : ℝ) = T := by rw [eT, Int.cast_pow, Int.cast_ofNat]
  rw [← eT] at hi ⊢
  have T0 : 1000 ≤ T := by norm_num [eT]
  have hj : |j - T * K ^ 2| ≤ 5 * K := by
    have a := floor_pow (i ^ 2) 96
    rw [← ej, Int.cast_pow, ← eT] at a
    have b : |(i : ℝ) ^ 2 / T - T * K ^ 2| ≤ 4 * K + 1 := by
      have c := abs_le.1 hi
      rw [show (i : ℝ) ^ 2 / T - T * K ^ 2 = (i - T * K) * (i - T * K + 2 * (T * K)) / T by field_simp; ring, abs_div,
        abs_of_pos (by linarith : 0 < T), div_le_iff₀ (by linarith), abs_mul]
      refine (mul_le_mul hi (show |i - T * K + 2 * (T * K)| ≤ 2 + 2 * (T * K) from abs_le.2 ⟨by nlinarith, by linarith⟩)
        (abs_nonneg _) zero_le_two).trans (by nlinarith)
    exact (abs_sub_le _ _ _).trans ((add_le_add a b).trans (by linarith))
  have KK : K ^ 2 ≤ 1024 ^ 2 := by gcongr
  have j1 : |(j : ℝ)| ≤ 2 ^ 117 := by
    have := abs_le.1 hj
    have : T * K ^ 2 ≤ 2 ^ 116 := (mul_le_mul_of_nonneg_left KK (by linarith)).trans_eq (by rw [eT]; norm_num)
    have : 0 ≤ T * K ^ 2 := by positivity
    have : (5 * 1024 + 2 ^ 116 : ℝ) ≤ 2 ^ 117 := by norm_num
    rw [abs_le]; constructor <;> linarith
  set u := Γ * K ^ 2 with eu
  set m : ℤ := G * j / 2 ^ 120 with em
  have hm : |m - T * u| ≤ 66 := by
    have a := floor_pow (G * j) 120
    rw [← em, Int.cast_mul] at a
    have b : |(G : ℝ) * j / 2 ^ 120 - T * u| ≤ 65 := by
      rw [show (G : ℝ) * j / 2 ^ 120 - T * u = (G - 2 ^ 120 * Γ) * j / 2 ^ 120 + Γ * (j - T * K ^ 2) by rw [eu]; field_simp; ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_div, abs_mul, abs_mul, abs_of_nonneg Γ0, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 120)]
      have c : |G - 2 ^ 120 * Γ| * |(j : ℝ)| / 2 ^ 120 ≤ 514 * 2 ^ 117 / 2 ^ 120 := by gcongr
      have d : Γ * |j - T * K ^ 2| ≤ Γ * (5 * K) := by gcongr
      have e : Γ * (5 * K) ≤ 0.5 := by nlinarith [mul_nonneg Γ0 (show 0 ≤ K by linarith)]
      exact (add_le_add (c.trans_eq (by norm_num : _ = (64.25 : ℝ))) (d.trans e)).trans (by norm_num)
    exact (abs_sub_le _ _ _).trans ((add_le_add a b).trans (by norm_num))
  set ρ := √(1 - u) with eρ
  have ρ2 : ρ ^ 2 = 1 - u := sq_sqrt (by linarith)
  have ρ0 : 0.1 ≤ ρ := le_sqrt_of_sq_le (by linarith)
  have mm := abs_le.1 hm
  have big : (10 ^ 6 : ℝ) ≤ T := by norm_num [eT]
  have y0 : 0 ≤ (2 ^ 96 - m) * 2 ^ 96 := by
    have : (0 : ℝ) ≤ T - m := by nlinarith
    refine mul_nonneg ?_ (by positivity)
    rwa [← cT, ← Int.cast_sub, Int.cast_nonneg_iff] at this
  have s0 : (0 : ℝ) ≤ isqrt ((2 ^ 96 - m) * 2 ^ 96) := by exact_mod_cast isqrt_nonneg _
  have s1 : (isqrt ((2 ^ 96 - m) * 2 ^ 96) : ℝ) ^ 2 ≤ (T - m) * T := by
    rw [← cT, ← Int.cast_sub, ← Int.cast_mul, ← Int.cast_pow, Int.cast_le]; exact isqrt_sq_le y0
  have s2 : (T - m) * T < ((isqrt ((2 ^ 96 - m) * 2 ^ 96) : ℝ) + 1) ^ 2 := by
    rw [← cT, ← Int.cast_sub, ← Int.cast_mul, ← Int.cast_one, ← Int.cast_add, ← Int.cast_pow, Int.cast_lt]
    exact lt_isqrt_succ_sq y0
  set s : ℤ := isqrt ((2 ^ 96 - m) * 2 ^ 96)
  have Tρ : 0.1 * T ≤ T * ρ := by nlinarith
  have e2 : (T * ρ) ^ 2 = T * T - T * (T * u) := by rw [mul_pow, ρ2]; ring
  have hs : |s - T * ρ| ≤ 670 := by
    rw [abs_le]; constructor
    · by_contra c
      have : (s : ℝ) + 1 < T * ρ - 669 := by linarith
      have := pow_lt_pow_left₀ this (by linarith) two_ne_zero
      nlinarith
    · by_contra c
      have : T * ρ + 670 < s := by linarith
      have := pow_lt_pow_left₀ this (by linarith) two_ne_zero
      nlinarith
  have d0 : (0 : ℝ) < T + s := by linarith
  have f := floor_near (j * 2 ^ 96) (show 0 < 2 ^ 96 + s by rwa [← cT, ← Int.cast_add, Int.cast_pos] at d0)
  have g : |((j * 2 ^ 96 : ℤ) : ℝ) / (2 ^ 96 + s : ℤ) - T * (K ^ 2 / (1 + ρ))| ≤ 5 * K + 670 * K ^ 2 := by
    have e : ((j * 2 ^ 96 : ℤ) : ℝ) / (2 ^ 96 + s : ℤ) - T * (K ^ 2 / (1 + ρ)) =
        (j - T * K ^ 2) * (T / (T + s)) + K ^ 2 * ((T * ρ - s) * (T / (T + s)) / (1 + ρ)) := by
      rw [Int.cast_mul, Int.cast_add, cT]; field_simp; ring
    have r0 : 0 ≤ T / (T + s) := by positivity
    have r1 : T / (T + s) ≤ 1 := (div_le_one d0).2 (by linarith)
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg r0]; exact (mul_le_of_le_one_right (abs_nonneg _) r1).trans hj
    · rw [abs_mul, abs_of_nonneg (sq_nonneg K), mul_comm, abs_div, abs_mul, abs_of_nonneg r0, abs_of_pos (by linarith : 0 < 1 + ρ),
        abs_sub_comm]
      refine mul_le_mul_of_nonneg_right ((div_le_self (by positivity) (by linarith)).trans
        ((mul_le_of_le_one_right (abs_nonneg _) r1).trans hs)) (sq_nonneg K)
  exact (abs_sub_le _ _ _).trans ((add_le_add f g).trans (by nlinarith))

theorem val_le {e : Fin 128 → ℝ} (h : ∀ t, |e t| ≤ 2) (k : ℕ) : |val e k| ≤ 512 := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 4 fun t _ => ?_).trans_eq (by norm_num))
  have : |wave k t| ≤ 1 := abs_cos_le_one _
  rw [abs_mul, abs_mul]
  refine (mul_le_mul (h t) (show _ ≤ 2 from ?_) (by positivity) zero_le_two).trans_eq (by norm_num)
  split_ifs <;> simp <;> linarith

theorem val_sub (a b : Fin 128 → ℝ) (j : ℕ) : val a j - val b j = val (a - b) j := by
  simp only [val, Pi.sub_apply, sub_mul, sum_sub_distrib]

theorem back_near {a : Fin 128 → ℤ} (h : ∀ k, |(a k : ℝ)| ≤ 2 ^ 120) (k : Fin 128) :
    |val (fun t => (fromRoots a t / 2 ^ 127 : ℤ)) k - a k| ≤ 512 := by
  rw [← val_back (fun k => (a k : ℝ)) k, val_sub]
  refine val_le (fun t => ?_) k
  have f := floor_pow (fromRoots a t) 127
  have g : |(fromRoots a t : ℝ) / 2 ^ 127 - back (fun k => (a k : ℝ)) t| ≤ 1 := by
    have e : (fromRoots a t : ℝ) / 2 ^ 127 - back (fun k => (a k : ℝ)) t =
        (∑ k, a k * (cosine ((2 * k + 1) * t) - 2 ^ 120 * wave k t)) / 2 ^ 127 := by
      simp only [fromRoots, back, Int.cast_sum, Int.cast_mul, mul_sub, sum_sub_distrib, sub_div, mul_left_comm _ (2 ^ 120 : ℝ),
        ← mul_sum]
      ring
    rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 127), div_le_one (by positivity)]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (2 ^ 120 * (1 / 2)) fun k _ => ?_).trans (by norm_num))
    rw [abs_mul]
    exact mul_le_mul (h k) (by rw [abs_sub_comm]; exact abs_sub_round _) (abs_nonneg _) (by positivity)
  exact (abs_sub_le _ _ _).trans ((add_le_add f g).trans (by norm_num))

end Pingo.Scores.Fixed
