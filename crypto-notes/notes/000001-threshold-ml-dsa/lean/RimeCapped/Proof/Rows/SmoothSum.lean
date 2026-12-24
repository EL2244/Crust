import RimeCapped.Proof.Rows.SmoothDual
/-! # The mean dual sum at the variances 126,000,000 and 2,380,000 -/
namespace RimeCapped.Rows
open Real Finset Common Common.Smoothing

/-- Bounds for an ideal of j slots: on the sum of the first part over the size of the ideal, and on the sums of the second part less 1. -/
def firstBound (j : ℕ) : ℚ :=
  if j ≤ 56 then 2 / 791280000 ^ 128 else if j < 126 then 2 / 791280000 ^ 128 * q ^ 200 / q ^ (256 - j) else 2 / q ^ (256 - j)
def secondBound (j : ℕ) : ℚ := if j < 185 then (2172 ^ (256 - j) * 2) ^ 6 else 24 / 2 ^ 2000
def sumBound : ℚ := 22528 / 2 ^ 2000 + ((List.range 257).map fun j =>
  ((Nat.descFactorial 256 j / j.factorial : ℕ) : ℚ) * (secondBound j * firstBound j ^ 5)).sum
theorem sumBound_le : sumBound ≤ 1 / 2 ^ 1800 := by decide +kernel

theorem q_pos : (0 : ℝ) < q := by norm_num [q]
theorem first_top {J : Finset (Fin 256)} (h : #J ≤ 56) :
    SJ (th (dualVar 126000000)) J ≤ 2 / 791280000 ^ 128 * (q : ℝ) ^ (256 - #J) := by
  have s : SJ (th 126000000) (J.image Fin.rev)ᶜ ≤ 1 + 2 / 2 ^ 1 :=
    SJ_le_short (r := 50000000000) (j := 200) (by norm_num) le_rfl (by decide +kernel) le_rfl (by norm_num) (by rw [card_dual]; omega)
  have c : (791280000 : ℝ) ^ 128 ≤ (2 * π * 126000000) ^ 128 := pow_le_pow_left₀ (by norm_num) (by linarith [pi_gt_d2]) _
  have p : (0 : ℝ) < 791280000 ^ 128 := by positivity
  have := pow_pos q_pos (256 - #J)
  refine (SJ_le_dual (by norm_num) J).trans ?_
  generalize (791280000 : ℝ) ^ 128 = a at *
  calc _ ≤ (q : ℝ) ^ (256 - #J) / a * (1 + 2 / 2 ^ 1) :=
        mul_le_mul (div_le_div_of_nonneg_left this.le p c) s (by linarith [one_le_SJ (u := 126000000) (by norm_num) (J.image Fin.rev)ᶜ])
          (by positivity)
    _ = _ := by ring

theorem first_le (J : Finset (Fin 256)) : SJ (th (dualVar 126000000)) J / (q : ℝ) ^ (256 - #J) ≤ firstBound #J := by
  have p := pow_pos q_pos (256 - #J)
  unfold firstBound
  split_ifs with h1 h2
  · rw [div_le_iff₀ p, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_ofNat]; exact first_top h1
  · obtain ⟨J₀, hs, hc⟩ := exists_subset_card_eq (show 56 ≤ #J by omega)
    have := (SJ_anti _ hs).trans (first_top hc.le)
    rw [hc] at this
    rw [Rat.cast_div, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_pow, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_ofNat]
    exact div_le_div_of_nonneg_right this p.le
  · have u : dualVar 126000000 ≤ ((14200 : ℚ) : ℝ) := dualVar_le (by norm_num) (by norm_num) (by norm_num)
    have s : SJ (th (dualVar 126000000)) J ≤ 1 + 2 / 2 ^ 1 :=
      SJ_le_short (r := 6000000) (j := 126) (dualVar_pos (by norm_num)) u (by decide +kernel) le_rfl (by norm_num) (by omega)
    rw [Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat]
    exact div_le_div_of_nonneg_right (s.trans_eq (by norm_num)) p.le

theorem second_le (J : Finset (Fin 256)) : SJ (th (dualVar 2380000)) J ^ 6 - 1 ≤ secondBound #J := by
  have u0 : 0 < dualVar 2380000 := dualVar_pos (by norm_num)
  have u : dualVar 2380000 ≤ ((750000 : ℚ) : ℝ) := dualVar_le (by norm_num) (by norm_num) (by norm_num)
  have o := one_le_SJ u0 J
  unfold secondBound
  split_ifs with h
  · have t := theta_le_P (U := 750000) (P0 := 2171) (by norm_num) (by norm_num) (by norm_num)
    have U0 : (0 : ℝ) < (750000 : ℚ) := by norm_num
    have w : th ((750000 : ℚ) : ℝ) 0 ^ #J ≤ 2 :=
      (th_pow_le U0 (by norm_num) (by omega)).trans (by exact_mod_cast (by decide +kernel : Wq ≤ 2))
    have s : SJ (th (dualVar 2380000)) J ≤ 2172 ^ (256 - #J) * 2 := ((SJ_mono u0 u J).trans (SJ_le_i U0 J)).trans
      (mul_le_mul (pow_le_pow_left₀ (theta_pos U0 0).le (t.trans (by norm_num)) _) w (pow_nonneg (th_nonneg _ _) _) (by positivity))
    rw [Rat.cast_pow, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_ofNat]
    linarith [pow_le_pow_left₀ (by linarith) s 6]
  · have s := SJ_le_short (r := 5000000000) (j := 185) (k := 2000) u0 u (by decide +kernel) (by norm_num) (by norm_num) (not_lt.1 h)
    have b : (2 : ℝ) ^ 4 ≤ 2 ^ 2000 := pow_le_pow_right₀ one_le_two (by norm_num)
    rw [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_ofNat]
    generalize (2 : ℝ) ^ 2000 = y at s b ⊢
    have y0 : 0 < y := by linarith
    refine (pow_sub_one_le (n := 6) (zero_le_one.trans o) s (div_nonneg zero_le_two y0.le) ?_).trans_eq (by push_cast; ring)
    rw [← mul_div_assoc, div_le_one y0]; push_cast; linarith

theorem zero_le : th (dualVar 126000000) 0 ^ 1280 * th (dualVar 2380000) 0 ^ 1536 - 1 ≤ 22528 / 2 ^ 2000 := by
  have key : ∀ v : ℝ, 200 ≤ v → 0 ≤ th (dualVar v) 0 ∧ th (dualVar v) 0 ≤ 1 + 4 / 2 ^ 2000 := fun v hv => by
    have v0 : 0 < v := by linarith
    refine ⟨th_nonneg _ _, ?_⟩
    rw [th_zero (dualVar_pos v0), dualVar_dualVar v0]
    exact add_le_add_right (eps_le_pow (by norm_num) (by push_cast; linarith)) 1
  obtain ⟨a0, a⟩ := key 126000000 (by norm_num)
  obtain ⟨b0, b⟩ := key 2380000 (by norm_num)
  have c : (2 : ℝ) ^ 14 ≤ 2 ^ 2000 := pow_le_pow_right₀ one_le_two (by norm_num)
  generalize (2 : ℝ) ^ 2000 = y at a b c ⊢
  have y0 : 0 < y := by linarith
  have gen : ∀ m n : ℕ, m + n = 2816 → th (dualVar 126000000) 0 ^ m * th (dualVar 2380000) 0 ^ n - 1 ≤ 22528 / y := fun m n h => by
    have d := mul_le_mul (pow_le_pow_left₀ a0 a m) (pow_le_pow_left₀ b0 b n) (pow_nonneg b0 n) (by positivity)
    have e := pow_sub_one_le (x := 1 + 4 / y) (y := 4 / y) (n := m + n) (by positivity) le_rfl (by positivity)
      (by rw [h, ← mul_div_assoc, div_le_one y0]; push_cast; linarith)
    rw [← pow_add] at d
    have f : (2 : ℝ) * ((m + n : ℕ) * (4 / y)) = 22528 / y := by rw [h]; push_cast; ring
    linarith
  exact gen 1280 1536 rfl

theorem avgBound_le : avgBound (th (dualVar 126000000)) (th (dualVar 2380000)) ≤ 1 / 2 ^ 1800 := by
  have t := (Rat.cast_le (K := ℝ)).2 sumBound_le
  rw [Rat.cast_div, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat] at t
  refine le_trans ?_ t
  unfold avgBound sumBound
  rw [sum_map_range, Rat.cast_add, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_ofNat]
  refine add_le_add zero_le ?_
  have key : ∀ J : Finset (Fin 256),
      0 ≤ (SJ (th (dualVar 2380000)) J ^ 6 - 1) * (SJ (th (dualVar 126000000)) J / (q : ℝ) ^ (256 - #J)) ^ 5 ∧
      (SJ (th (dualVar 2380000)) J ^ 6 - 1) * (SJ (th (dualVar 126000000)) J / (q : ℝ) ^ (256 - #J)) ^ 5 ≤
        ((secondBound #J * firstBound #J ^ 5 : ℚ) : ℝ) := fun J => by
    have o1 := one_le_SJ (dualVar_pos (v := 126000000) (by norm_num)) J
    have p6 := sub_nonneg.2 (one_le_pow₀ (n := 6) (one_le_SJ (dualVar_pos (v := 2380000) (by norm_num)) J))
    have p5 : 0 ≤ SJ (th (dualVar 126000000)) J / (q : ℝ) ^ (256 - #J) := div_nonneg (by linarith) (pow_pos q_pos _).le
    refine ⟨mul_nonneg p6 (pow_nonneg p5 5), ?_⟩
    rw [Rat.cast_mul, Rat.cast_pow]
    exact mul_le_mul (second_le J) (pow_le_pow_left₀ p5 (first_le J) 5) (pow_nonneg p5 5) (p6.trans (second_le J))
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun J _ _ => (key J).1).trans ?_
  refine (sum_le_sum fun J _ => (key J).2).trans ?_
  rw [← powerset_univ, sum_powerset_apply_card (fun j => ((secondBound j * firstBound j ^ 5 : ℚ) : ℝ)), card_univ,
    Fintype.card_fin, Rat.cast_sum]
  refine le_of_eq (sum_congr rfl fun j _ => ?_)
  rw [← Nat.choose_eq_descFactorial_div_factorial, nsmul_eq_mul, Rat.cast_mul (_ : ℚ) (_ * _), Rat.cast_natCast]
end RimeCapped.Rows
