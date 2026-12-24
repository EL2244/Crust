/- The moment bound for the rounding error, D = 2^m. -/
import Round
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.Slope
set_option linter.deprecated false
namespace DiversifiedKem
open Real Finset Filter Topology

/-- mean of exp(a eps), eps uniform on 2^m centred points -/
noncomputable def M (m : ℕ) (a : ℝ) : ℝ :=
  (1 / 2 ^ m) * ∑ x ∈ range (2 ^ m), exp (a * (((2 : ℝ) ^ m - 1) / 2 - (x : ℝ)))

theorem M_zero (a : ℝ) : M 0 a = 1 := by simp [M]
theorem M_succ (m : ℕ) (a : ℝ) : M (m + 1) a = M m a * cosh (a * 2 ^ m / 2) := by
  unfold M
  have e : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
  rw [e, sum_range_add, ← sum_add_distrib, mul_assoc, sum_mul, mul_sum, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have h1 : a * (((2 : ℝ) ^ (m + 1) - 1) / 2 - x) = a * ((2 ^ m - 1) / 2 - x) + a * 2 ^ m / 2 := by ring
  have h2 : a * (((2 : ℝ) ^ (m + 1) - 1) / 2 - ((2 ^ m + x : ℕ) : ℝ))
      = a * ((2 ^ m - 1) / 2 - x) + -(a * 2 ^ m / 2) := by push_cast; ring
  rw [h1, h2, exp_add, exp_add, cosh_eq]
  have h3 : (1 : ℝ) / 2 ^ (m + 1) = 1 / 2 ^ m / 2 := by rw [pow_succ, div_div]
  rw [h3]; ring

theorem M_pos (a : ℝ) : ∀ m, 0 < M m a
  | 0 => by rw [M_zero]; exact one_pos
  | m + 1 => by rw [M_succ]; exact mul_pos (M_pos a m) (cosh_pos _)

theorem M_le_exp' (a : ℝ) : ∀ m, M m a ≤ exp (a ^ 2 * ((2 ^ m) ^ 2 - 1) / 24)
  | 0 => by simp [M_zero]
  | m + 1 => by
    rw [M_succ]
    refine (mul_le_mul (M_le_exp' a m) (cosh_le_exp_half_sq _) (cosh_pos _).le (exp_pos _).le).trans
      (le_of_eq ?_)
    rw [← exp_add]; congr 1; rw [pow_succ (2 : ℝ) m]; generalize (2 : ℝ) ^ m = d; ring

theorem M_le_exp (m : ℕ) (a : ℝ) : M m a ≤ exp (a ^ 2 * (2 ^ m) ^ 2 / 24) :=
  (M_le_exp' a m).trans (exp_le_exp.mpr (by nlinarith [sq_nonneg a]))

theorem M_sinh (a : ℝ) : ∀ m, 2 ^ m * sinh (a / 2) * M m a = sinh (a * 2 ^ m / 2)
  | 0 => by simp [M_zero]
  | m + 1 => by
    have e : a * 2 ^ (m + 1) / 2 = 2 * (a * 2 ^ m / 2) := by ring
    rw [e, sinh_two_mul, ← M_sinh a m, M_succ]; ring

theorem M_ratio (m : ℕ) (a : ℝ) (ha : a ≠ 0) :
    sinh (a * 2 ^ m / 2) / (a * 2 ^ m / 2) = sinh (a / 2) / (a / 2) * M m a := by
  rw [← M_sinh]; field_simp

theorem M_le_sinh (m : ℕ) (a : ℝ) (ha : a ≠ 0) :
    M m a ≤ sinh (a * 2 ^ m / 2) / (a * 2 ^ m / 2) := by
  rw [M_ratio m a ha]
  refine le_mul_of_one_le_left (M_pos a m).le ?_
  rcases lt_or_gt_of_ne ha with h | h
  · exact (one_le_div_of_neg (by linarith)).mpr (sinh_le_self_iff.mpr (by linarith))
  · exact (one_le_div (by linarith)).mpr (self_le_sinh_iff.mpr (by linarith))

/-- sinh x / x ≤ exp(x²/6) -/
theorem sinh_div_le (x : ℝ) (hx : x ≠ 0) : sinh x / x ≤ exp (x ^ 2 / 6) := by
  have t0 : Tendsto (fun m : ℕ => x / 2 ^ m) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨(tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_div_atTop x,
      Eventually.of_forall fun m => div_ne_zero hx (by positivity)⟩
  have t1 := ((hasDerivAt_sinh 0).tendsto_slope_zero.comp t0).mul_const (exp (x ^ 2 / 6))
  rw [cosh_zero, one_mul] at t1
  refine ge_of_tendsto' t1 fun m => ?_
  have hu : x / 2 ^ m ≠ 0 := div_ne_zero hx (by positivity)
  have r := M_ratio m (2 * (x / 2 ^ m)) (mul_ne_zero two_ne_zero hu)
  have b := M_le_exp m (2 * (x / 2 ^ m))
  have p := (M_pos _ 0).le.trans (M_le_sinh 0 (2 * (x / 2 ^ m)) (mul_ne_zero two_ne_zero hu))
  have e1 : 2 * (x / 2 ^ m) * 2 ^ m / 2 = x := by field_simp
  have e2 : 2 * (x / 2 ^ m) / 2 = x / 2 ^ m := by ring
  have e3 : (2 * (x / 2 ^ m)) ^ 2 * (2 ^ m) ^ 2 / 24 = x ^ 2 / 6 := by field_simp; ring
  rw [e1, e2] at r
  rw [e3] at b
  rw [pow_zero, mul_one, e2] at p
  simp only [Function.comp, zero_add, sinh_zero, sub_zero, smul_eq_mul]
  rw [r, ← div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left b p

/-- the mean over the dither t of exp(a (D/2 - ((y + t) mod D) - 1/2)), whatever y is -/
theorem round_err_mean (B : ℕ) (hB : B ≤ 31) (y : ℤ) (a : ℝ) :
    (1 / 2 ^ (32 - B)) * ∑ t ∈ Finset.Ico (0 : ℤ) (2 ^ (32 - B)),
      exp (a * (((2 ^ (31 - B) - (y + t) % 2 ^ (32 - B) : ℤ) : ℝ) - 1 / 2)) = M (32 - B) a := by
  have h := round_err_unif B hB y
  have e : (2 : ℝ) ^ (32 - B) = 2 ^ (31 - B) * 2 := by
    rw [← pow_succ]; congr 1; omega
  have c : ((2 ^ (32 - B) : ℕ) : ℤ) = 2 ^ (32 - B) := by push_cast; rfl
  unfold M
  congr 1
  refine sum_bij (fun t _ => ((y + t) % 2 ^ (32 - B)).toNat) ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨p, q⟩ := h.mapsTo (Finset.mem_Ico.mp ht)
    rw [mem_range, Int.toNat_lt p, c]; exact q
  · intro t ht t' ht' hh
    refine h.injOn (Finset.mem_Ico.mp ht) (Finset.mem_Ico.mp ht') ?_
    rw [← Int.toNat_of_nonneg (h.mapsTo (Finset.mem_Ico.mp ht)).1,
      ← Int.toNat_of_nonneg (h.mapsTo (Finset.mem_Ico.mp ht')).1]
    exact congrArg Nat.cast hh
  · intro x hx
    obtain ⟨t, ht, et⟩ := h.surjOn (show (x : ℤ) ∈ Set.Ico (0 : ℤ) (2 ^ (32 - B)) from
      ⟨Int.natCast_nonneg x, by rw [← c]; exact_mod_cast mem_range.mp hx⟩)
    exact ⟨t, Finset.mem_Ico.mpr ht, by simp only at et; rw [et]; rfl⟩
  · intro t ht
    have p : 0 ≤ (y + t) % 2 ^ (32 - B) := (h.mapsTo (Finset.mem_Ico.mp ht)).1
    generalize (y + t) % 2 ^ (32 - B) = w at p
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le p
    rw [e, Int.toNat_natCast]; congr 2; push_cast; ring

/-- the moment bound, by the chain of inequalities above -/
theorem round_err_moment (B : ℕ) (hB : B ≤ 31) (y : ℤ) (a : ℝ) (ha : a ≠ 0) :
    (1 / 2 ^ (32 - B)) * ∑ t ∈ Finset.Ico (0 : ℤ) (2 ^ (32 - B)),
      exp (a * (((2 ^ (31 - B) - (y + t) % 2 ^ (32 - B) : ℤ) : ℝ) - 1 / 2))
        ≤ sinh (a * 2 ^ (32 - B) / 2) / (a * 2 ^ (32 - B) / 2) ∧
    sinh (a * 2 ^ (32 - B) / 2) / (a * 2 ^ (32 - B) / 2) ≤ exp (a ^ 2 * (2 ^ (32 - B)) ^ 2 / 24) := by
  refine ⟨by rw [round_err_mean B hB]; exact M_le_sinh _ a ha,
    (sinh_div_le _ (div_ne_zero (mul_ne_zero ha (by positivity)) two_ne_zero)).trans (le_of_eq ?_)⟩
  congr 1; generalize (2 : ℝ) ^ (32 - B) = d; ring

#print axioms M_le_exp
#print axioms M_le_sinh
#print axioms sinh_div_le
#print axioms round_err_mean
#print axioms round_err_moment
end DiversifiedKem
