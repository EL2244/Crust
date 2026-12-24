import Refine.Glaze.Proof.Tables.Sizes
import Refine.GlazeNamed.Proof.Tables.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
/-! # KEEP and LOG2 -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Rust glaze Real Nat
namespace Tb

theorem exp_sum (w : ℝ) : poly w ((List.range 30).map expTerm) = 16 ^ 29 * (29)! * ∑ m ∈ Finset.range 30, (w / 16) ^ m / m ! := by
  rw [poly_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm : m ≤ 29 := by simpa [Nat.lt_succ_iff] using hm
  have : (16 : ℝ) ^ 29 = 16 ^ (29 - m) * 16 ^ m := by rw [← pow_add]; congr 1; omega
  rw [expTerm, Int.cast_mul, Int.cast_natCast, Nat.cast_div (factorial_dvd_factorial hm) (by positivity), this]
  rw [div_pow]; push_cast; field_simp
theorem keep_near (t : ℤ) (h : |t| ≤ 2 ^ 112) : |series (ints tables.KEEP.val) t - exp (t / 2 ^ 112 / 2 - 7 / 16)| ≤ 9 / 2 ^ 79 := by
  have c := angle h
  have a := chebyshev_near _ c (ints tables.KEEP.val)
  have b := near_poly (arccos (t / 2 ^ 112)) _ _ _ _ _ _ _ keep_size.1
  have hx : |(t : ℝ) / 2 ^ 112| ≤ 1 := c ▸ abs_cos_le_one _
  rw [exp_sum, c, keep_size.2] at *
  unfold series
  generalize (t : ℝ) / 2 ^ 112 = x at *
  have x' := abs_le.1 hx
  have u : |x / 2 - 7 / 16| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have e := exp_bound u (n := 30) (by norm_num)
  have e' : |x / 2 - 7 / 16| ^ 30 * ((succ 30 : ℕ) / ((30)! * (30 : ℕ))) ≤ (1 : ℝ) / 2 ^ 100 :=
    (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (abs_nonneg _) u)).trans (by norm_num [factorial])
  rw [show (((4 : ℤ) : ℝ) * (2 * x) + ((-7 : ℤ) : ℝ)) / 16 = x / 2 - 7 / 16 by push_cast; ring] at b
  generalize ∑ m ∈ Finset.range 30, (x / 2 - 7 / 16) ^ m / (m ! : ℝ) = S at *
  generalize ev _ 0 _ = E at *
  have D : (0 : ℝ) < 16 ^ 29 * (29)! := by positivity
  have b' : |E - 2 ^ 112 * S| ≤ 71 * 2 ^ 30 := by
    refine le_of_mul_le_mul_left ?_ D
    rw [← abs_of_pos D, ← abs_mul, abs_of_pos D]
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast] at b
    exact (congrArg abs (by ring)).trans_le b
  have := abs_le.1 a; have := abs_le.1 b'; have := abs_le.1 (e.trans e')
  push_cast at *
  rw [abs_le]; constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]; linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]; linarith

theorem log_sum (w : ℝ) : poly w ((List.range 111).map logTerm) =
    8 ^ 110 * (110)! * ∑ m ∈ Finset.range 110, (w / 8) ^ (m + 1) / (m + 1) := by
  rw [poly_range, Finset.sum_range_succ', Finset.mul_sum]
  simp only [logTerm, if_pos, Int.cast_zero, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm : m + 1 ≤ 110 := by simpa [Nat.succ_le_iff] using hm
  have : (8 : ℝ) ^ 110 = 8 ^ (110 - (m + 1)) * 8 ^ (m + 1) := by rw [← pow_add]; congr 1; omega
  rw [if_neg (by omega), Int.cast_mul, Int.cast_natCast, Nat.cast_div (dvd_factorial (by omega) hm) (by positivity), this]
  rw [div_pow]; push_cast; field_simp
theorem log_near {u : ℝ} (h0 : 0 ≤ u) (h : u ≤ 1 / 2) :
    |∑ m ∈ Finset.range 110, u ^ (m + 1) / (m + 1) + Real.log (1 - u)| ≤ 1 / 2 ^ 110 := by
  have a : |u| ≤ 1 / 2 := by rwa [abs_of_nonneg h0]
  refine (abs_log_sub_add_sum_range_le (a.trans_lt (by norm_num)) 110).trans ?_
  rw [div_le_iff₀ (by linarith)]
  have := pow_le_pow_left₀ (abs_nonneg _) a 111
  refine this.trans ?_
  have : (1 : ℝ) / 2 ≤ 1 - |u| := by linarith
  calc ((1 : ℝ) / 2) ^ 111 = 1 / 2 ^ 110 * (1 / 2) := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
theorem lnTwo_eq : (lnTwo : ℝ) = poly 4 ((List.range 111).map logTerm) := by
  rw [poly_range, lnTwo, Int.cast_list_sum, List.map_map, Finset.sum_eq_multiset_sum, Finset.range_val, Multiset.range,
    Multiset.map_coe, Multiset.sum_coe]
  congr 2; funext m; simp
theorem log2_near (t : ℤ) (h : |t| ≤ 2 ^ 112) : |series (ints tables.LOG2.val) t + logb 2 ((3 + t / 2 ^ 112) / 4)| ≤ 11 / 2 ^ 88 := by
  have c := angle h
  have a := chebyshev_near _ c (ints tables.LOG2.val)
  have b := near_poly (arccos (t / 2 ^ 112)) _ _ _ _ _ _ _ log_size.1
  have s := (ev_le (arccos (t / 2 ^ 112)) _ 0).trans (Int.cast_le.2 log_size.2.2)
  have hx : |(t : ℝ) / 2 ^ 112| ≤ 1 := c ▸ abs_cos_le_one _
  rw [lnTwo_eq, log_sum, log_sum, c] at b
  rw [log_size.2.1] at a
  unfold series
  generalize (t : ℝ) / 2 ^ 112 = x at *
  have x' := abs_le.1 hx
  have l₁ := log_near (u := (1 - x) / 4) (by linarith) (by linarith)
  have l₂ := log_near (u := 4 / 8) (by norm_num) (by norm_num)
  rw [show (((-1 : ℤ) : ℝ) * (2 * x) + ((2 : ℤ) : ℝ)) / 8 = (1 - x) / 4 by push_cast; ring] at b
  rw [show 1 - (1 - x) / 4 = (3 + x) / 4 by ring] at l₁
  rw [show (1 : ℝ) - 4 / 8 = 2⁻¹ by norm_num, log_inv] at l₂
  generalize ∑ m ∈ Finset.range 110, ((1 - x) / 4) ^ (m + 1) / ((m : ℝ) + 1) = S at *
  generalize ∑ m ∈ Finset.range 110, ((4 : ℝ) / 8) ^ (m + 1) / ((m : ℝ) + 1) = T at *
  generalize ev _ 0 _ = E at *
  have D : (0 : ℝ) < 8 ^ 110 * (110)! := by positivity
  have b' : |T * E - 2 ^ 112 * S| ≤ 237 * 2 ^ 19 := by
    refine le_of_mul_le_mul_left ?_ D
    rw [← abs_of_pos D, ← abs_mul, abs_of_pos D]
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast] at b
    exact (congrArg abs (by ring)).trans_le b
  have k : |(T + -Real.log 2) * E| ≤ 1 / 2 ^ 110 * 2 ^ 113 := by
    rw [abs_mul]; exact mul_le_mul l₂ (by exact_mod_cast s) (abs_nonneg _) (by positivity)
  have two := log_two_gt_d9
  have two' := log_two_lt_d9
  have a' : |(((Normal.chebyshev (ints tables.LOG2.val) t : ℤ) : ℝ) - E) * Real.log 2| ≤ 32 * 1 := by
    rw [abs_mul]; exact mul_le_mul (by exact_mod_cast a) (by rw [abs_le]; constructor <;> linarith) (abs_nonneg _) (by positivity)
  generalize ((Normal.chebyshev (ints tables.LOG2.val) t : ℤ) : ℝ) = V at *
  have p : 0 < Real.log 2 := by linarith
  have e : V / 2 ^ 112 + logb 2 ((3 + x) / 4) = (V * Real.log 2 + 2 ^ 112 * Real.log ((3 + x) / 4)) / (2 ^ 112 * Real.log 2) := by
    rw [logb]; field_simp
  rw [e, abs_div, abs_of_pos (show 0 < 2 ^ 112 * Real.log 2 by positivity), div_le_iff₀ (by positivity)]
  have := abs_le.1 a'; have := abs_le.1 b'; have := abs_le.1 k; have := abs_le.1 l₁
  rw [abs_le]; constructor <;> nlinarith
end Tb
theorem seriesNear : Series := fun t h => ⟨Tb.keep_near t h, Tb.log2_near t h⟩

end Refine.Glaze
