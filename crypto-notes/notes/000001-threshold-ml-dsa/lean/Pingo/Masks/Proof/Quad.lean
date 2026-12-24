import Pingo.Masks.Proof.Cells
/-! # The sum of the second-order terms -/
noncomputable section
namespace Pingo.Masks.Proof
open Finset Real Classical
variable {k d : ℕ} {a : ℝ} {D : ℤ}

/-- The bound at place `x` of the cell that begins at knot `c`. -/
def bound (k d c x : ℕ) : ℝ := (if x < d ∨ 2 ^ k < x + d then 992 / (2 ^ k * 4 ^ k) else 0) +
  (if c = 0 ∨ c = 33 then 1.5 else 0.501) *
    if d ≤ x ∧ x + d ≤ 2 ^ k then slope k c ^ 2 / (knot c / 2 ^ k + slope k c * x) else 0

theorem slope_zero (k : ℕ) : slope k 0 = 1 / 2 ^ 32 / 4 ^ k := by rw [slope, zero_add, knot_one, knot, sub_zero]
theorem slope_last (k : ℕ) : slope k 33 = -(1 / 2 ^ 32 / 4 ^ k) := by rw [slope, knot_end, knot_last, zero_sub, neg_div]
theorem line_zero (k : ℕ) (x : ℝ) : knot 0 / 2 ^ k + slope k 0 * x = 1 / 2 ^ 32 / 4 ^ k * x := by
  rw [slope_zero, knot, zero_div, zero_add]
theorem line_last (k : ℕ) (x : ℝ) : knot 33 / 2 ^ k + slope k 33 * x = 1 / 2 ^ 32 / 4 ^ k * (2 ^ k - x) := by
  rw [slope_last, knot_last, four_pow]; field_simp; ring

theorem gap_le (hd : 2 ^ k = 2 ^ 39 * d) (a0 : 0 < a) (a1 : a ≤ 2 ^ 12) (hD : |D| ≤ d) {c x : ℕ} (hc : c < 34)
    (hx : x < 2 ^ k) (hin : Inside k (2 ^ k * (c - 17) + x)) :
    gap k a D (2 ^ k * (c - 17) + x) ≤ a ^ 2 * D ^ 2 * bound k d c x := by
  have wz : (2 : ℤ) ^ k = 2 ^ 39 * d := by exact_mod_cast hd
  have wr : (2 : ℝ) ^ k = 2 ^ 39 * d := by exact_mod_cast hd
  have xz : (x : ℤ) < 2 ^ k := by exact_mod_cast hx
  have W0 : (0 : ℝ) < 2 ^ k := by positivity
  have d0 : 0 < d := Nat.pos_of_mul_pos_left (hd ▸ Nat.two_pow_pos k)
  have d0' : (0 : ℝ) < d := by exact_mod_cast d0
  have i0 : c = 0 → 2 ^ 11 * d ≤ x := by
    rintro rfl
    have := neg_le_abs ((2 : ℤ) ^ k * ((0 : ℕ) - 17) + x)
    unfold Inside at hin; push_cast at *; omega
  have i1 : c = 33 → x + 2 ^ 11 * d ≤ 2 ^ k := by
    rintro rfl
    have := le_abs_self ((2 : ℤ) ^ k * ((33 : ℕ) - 17) + x)
    unfold Inside at hin; push_cast at *; omega
  unfold bound
  by_cases n1 : x < d
  · obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    rw [if_pos (.inl n1), if_neg (show ¬ (d ≤ x ∧ x + d ≤ 2 ^ k) by omega), mul_zero, add_zero]
    exact gap_knot hd a0 a1 hD (by omega) (by rw [Nat.abs_cast]; omega)
  by_cases n2 : 2 ^ k < x + d
  · rw [if_pos (.inr n2), if_neg (show ¬ (d ≤ x ∧ x + d ≤ 2 ^ k) by omega), mul_zero, add_zero,
      show (2 : ℤ) ^ k * (c - 17) + x = 2 ^ k * ((c + 1 : ℕ) - 17) + (x - 2 ^ k) by push_cast; ring]
    exact gap_knot hd a0 a1 hD (by omega) (abs_le.2 ⟨by omega, by omega⟩)
  rw [if_neg (by omega), if_pos (show d ≤ x ∧ x + d ≤ 2 ^ k by omega), zero_add]
  have b0 : (0 : ℝ) < 1 / 2 ^ 32 / 4 ^ k := by positivity
  split_ifs with e
  · rcases e with rfl | rfl
    · have : (2 ^ 11 * d : ℝ) ≤ x := by exact_mod_cast i0 rfl
      refine gap_mid hd a0 hD 0 (by omega) (by omega) (fun _ => exp_two) ?_ ?_ <;> rw [line_zero]
      · exact mul_pos b0 (by linarith)
      · rw [slope_zero, abs_of_pos b0]
        nlinarith [mul_le_mul_of_nonneg_right a1 (mul_pos d0' b0).le, mul_le_mul_of_nonneg_left this b0.le]
    · have : (x + 2 ^ 11 * d : ℝ) ≤ 2 ^ k := by exact_mod_cast i1 rfl
      refine gap_mid hd a0 hD 33 (by omega) (by omega) (fun _ => exp_two) ?_ ?_ <;> rw [line_last]
      · exact mul_pos b0 (by linarith)
      · rw [slope_last, abs_neg, abs_of_pos b0]
        nlinarith [mul_le_mul_of_nonneg_right a1 (mul_pos d0' b0).le, mul_le_mul_of_nonneg_left this b0.le]
  · have K0 : 0 < knot c := knot_pos (by omega) (by omega)
    have K1 : 0 < knot (c + 1) := knot_pos (by omega) (by omega)
    have u := knot_up (c := c) (by omega) (by omega)
    have v := knot_down (c := c) (by omega)
    have m0 : 0 < min (knot c) (knot (c + 1)) := lt_min K0 K1
    have m1 : |knot (c + 1) - knot c| ≤ 31 * min (knot c) (knot (c + 1)) := by
      rw [abs_le, min_def]; split_ifs <;> constructor <;> linarith
    have xr : (x : ℝ) ≤ 2 ^ k := by exact_mod_cast hx.le
    have F0 : (0 : ℝ) < 4 ^ k := by positivity
    have m2 : min (knot c) (knot (c + 1)) * 2 ^ k / 4 ^ k ≤ knot c / 2 ^ k + slope k c * x := by
      rw [show knot c / 2 ^ k + slope k c * x = (knot c * (2 ^ k - x) + knot (c + 1) * x) / 4 ^ k by
        rw [slope, four_pow]; field_simp; ring]
      gcongr
      nlinarith [mul_le_mul_of_nonneg_right (min_le_left (knot c) (knot (c + 1))) (sub_nonneg.2 xr),
        mul_le_mul_of_nonneg_right (min_le_right (knot c) (knot (c + 1))) x.cast_nonneg]
    refine gap_mid hd a0 hD c (by omega) (by omega) (fun _ => exp_small) (lt_of_lt_of_le (by positivity) m2) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left m2 (by norm_num))
    rw [slope, abs_div, abs_of_pos F0]
    calc a * (d * (|knot (c + 1) - knot c| / 4 ^ k)) ≤ 2 ^ 12 * (d * (31 * min (knot c) (knot (c + 1)) / 4 ^ k)) := by gcongr
      _ ≤ _ := by
        rw [wr, ← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc]
        gcongr ?_ / _
        nlinarith [mul_pos d0' m0]

theorem sum_near (hd : 2 ^ k = 2 ^ 39 * d) : ∑ x ∈ range (2 ^ k),
    (if x < d ∨ 2 ^ k < x + d then 992 / (2 ^ k * 4 ^ k) else 0 : ℝ) ≤ 1984 / 2 ^ 39 / 4 ^ k := by
  have wr : (2 : ℝ) ^ k = 2 ^ 39 * d := by exact_mod_cast hd
  have d0 : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_mul_pos_left (hd ▸ Nat.two_pow_pos k)
  have c : #{x ∈ range (2 ^ k) | x < d ∨ 2 ^ k < x + d} ≤ d + d :=
    calc _ ≤ #(range d ∪ Ico (2 ^ k - d) (2 ^ k)) := card_le_card fun x hx => by
          simp only [mem_filter, mem_range, mem_union, mem_Ico] at hx ⊢; omega
      _ ≤ _ := (card_union_le ..).trans (by rw [card_range, Nat.card_Ico]; omega)
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  calc _ ≤ ((d + d : ℕ) : ℝ) * (992 / (2 ^ k * 4 ^ k)) := by gcongr
    _ = _ := by rw [wr]; push_cast; field_simp; ring

theorem log_ends (hd : 2 ^ k = 2 ^ 39 * d) (d2 : 2 ≤ d) : log ((2 ^ k - (d - 1)) / (d - 1 : ℝ)) ≤ 40 := by
  have wr : (2 : ℝ) ^ k = 2 ^ 39 * d := by exact_mod_cast hd
  have d2' : (2 : ℝ) ≤ d := by exact_mod_cast d2
  calc _ ≤ log (2 ^ 40) := log_le_log (div_pos (by rw [wr]; linarith) (by linarith)) (by
        rw [div_le_iff₀ (by linarith), wr]; linarith)
    _ ≤ 40 := by rw [log_pow]; push_cast; linarith [log_two_lt_d9]

theorem sum_bound (hd : 2 ^ k = 2 ^ 39 * d) (d2 : 2 ≤ d) :
    ∑ c ∈ range 34, ∑ x ∈ range (2 ^ k), bound k d c x ≤ 0.51 * J / 4 ^ k := by
  have wr : (2 : ℝ) ^ k = 2 ^ 39 * d := by exact_mod_cast hd
  have d2' : (2 : ℝ) ≤ d := by exact_mod_cast d2
  have W0 : (0 : ℝ) < 2 ^ k := by positivity
  have F0 : (0 : ℝ) < 4 ^ k := by positivity
  have b0 : (0 : ℝ) < 1 / 2 ^ 32 / 4 ^ k := by positivity
  have e1 : ((d - 1 : ℕ) : ℝ) = d - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have e2 : ((2 ^ k : ℕ) : ℝ) = 2 ^ k := by push_cast; rfl
  have L := log_ends hd d2
  have p1 : (0 : ℝ) < d - 1 := by linarith
  have p2 : (0 : ℝ) < 2 ^ k - (d - 1) := by rw [wr]; linarith
  set S : ℕ → ℝ := fun c => ∑ x ∈ range (2 ^ k),
    if d ≤ x ∧ x + d ≤ 2 ^ k then slope k c ^ 2 / (knot c / 2 ^ k + slope k c * x) else 0 with hS
  have s0 : S 0 ≤ 40 / 2 ^ 32 / 4 ^ k := by
    refine (sum_cell (l := d - 1) (by omega) (by omega) ?_ ?_).trans ?_ <;> simp only [line_zero, e1, e2]
    · positivity
    · positivity
    · rw [mul_div_mul_left _ _ b0.ne', slope_zero]
      exact (mul_le_mul_of_nonneg_left L b0.le).trans (le_of_eq (by ring))
  have s1 : S 33 ≤ 40 / 2 ^ 32 / 4 ^ k := by
    refine (sum_cell (l := d - 1) (by omega) (by omega) ?_ ?_).trans ?_ <;> simp only [line_last, e1, e2, sub_sub_cancel]
    · positivity
    · positivity
    · rw [mul_div_mul_left _ _ b0.ne', slope_last, neg_mul, ← mul_neg, ← log_inv, inv_div]
      exact (mul_le_mul_of_nonneg_left L b0.le).trans (le_of_eq (by ring))
  have s2 (β : ℕ) (h : β < 32) : S (β + 1) ≤ (binom (β + 1) - binom β) * log (binom (β + 1) / binom β) / 4 ^ k := by
    have t : knot (β + 1) / 2 ^ k + slope k (β + 1) * (2 ^ k : ℝ) = binom (β + 1) / 2 ^ k := by
      rw [slope, four_pow]; simp only [knot]; field_simp; ring
    refine (sum_cell (l := 0) (by omega) (by omega) ?_ ?_).trans (le_of_eq ?_) <;>
      simp only [e2, Nat.cast_zero, mul_zero, add_zero, sub_zero, t]
    · exact div_pos (binom_pos h.le) W0
    · exact div_pos (binom_pos h) W0
    · rw [div_div_div_cancel_right₀ W0.ne', slope]; simp only [knot]; ring
  simp only [bound, sum_add_distrib, ← mul_sum]
  have t1 := sum_le_card_nsmul (range 34) _ _ fun c _ => sum_near hd
  have t2 : ∑ β ∈ range 32, (if β + 1 = 0 ∨ β + 1 = 33 then 1.5 else 0.501) * S (β + 1) ≤ 0.501 * (J / 4 ^ k) := by
    rw [J, sum_div, mul_sum]
    refine sum_le_sum fun β hβ => ?_
    have := mem_range.1 hβ
    rw [if_neg (by omega)]
    exact mul_le_mul_of_nonneg_left (s2 β this) (by norm_num)
  refine (add_le_add t1 (show ∑ c ∈ range 34, (if c = 0 ∨ c = 33 then 1.5 else 0.501) * S c ≤
    0.501 * (J / 4 ^ k) + 1.5 * (40 / 2 ^ 32 / 4 ^ k) + 1.5 * (40 / 2 ^ 32 / 4 ^ k) from ?_)).trans ?_
  · rw [sum_range_succ _ 33, sum_range_succ' _ 32, if_pos (.inl rfl), if_pos (.inr rfl)]
    linarith
  · have j := mul_le_mul_of_nonneg_right eighth_lt.le (inv_pos.2 F0).le
    rw [card_range, nsmul_eq_mul]
    simp only [div_eq_mul_inv _ ((4 : ℝ) ^ k)]
    push_cast
    linarith [inv_pos.2 F0]

end Pingo.Masks.Proof
