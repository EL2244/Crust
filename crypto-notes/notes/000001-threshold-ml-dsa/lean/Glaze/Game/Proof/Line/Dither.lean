import Glaze.Game.Proof.Line.Cos
import Common.Tools.GaussCentre
import Common.Tools.GaussTail
/-! # The dither of a score -/
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 5000
namespace Glaze.Game.Line
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical JointTest Heavy
open Finset hiding image
open scoped ENNReal
namespace Dither
open Common.Gauss

theorem evenBy_apply (lo : ℤ) (k : ℕ) (n : ℤ) : evenBy lo k n = ind (n ∈ Set.Ico lo (lo + 2 ^ k)) / 2 ^ k := by
  have c : ((2 : ℤ) ^ k) = (2 ^ k : ℕ) := by push_cast; rfl
  rw [← mean_ind_eq, evenBy, mean_map, mean_unif, Fintype.card_fin, Fin.sum_univ_eq_sum_range (fun i => ind (lo + i = n)), Nat.cast_pow,
    Nat.cast_ofNat, c, Set.mem_Ico]
  generalize 2 ^ k = N
  congr 1
  by_cases m : lo ≤ n ∧ n < lo + N
  · rw [ind_pos m, sum_eq_single (n - lo).toNat (fun i _ h => ind_neg (by omega)) fun h => (h (mem_range.2 (by omega))).elim, ind_pos (by omega)]
  · rw [ind_neg m]
    exact sum_eq_zero fun i h => ind_neg (by have := mem_range.1 h; omega)
theorem delta_two : delta 2 ≤ 1 / 4 := delta_two_le.trans ((rpow_le_rpow_of_exponent_le one_le_two
  (by norm_num : -(112.9 : ℝ) ≤ -2)).trans_eq (by rw [rpow_neg zero_le_two, rpow_two]; norm_num))
/-- Both tails, at any centre. -/
theorem tail {s T : ℝ} (hs : 2 ≤ s) (u : ℝ) (hT : 0 ≤ T) :
    mean (gauss s u) (fun x => ind (T ≤ |x - u|)) ≤ .ofReal (2 * exp (1 - T ^ 2 / (2 * s ^ 2))) := by
  have d := delta_two
  have d0 := delta_nonneg 2
  have one (e : ℝ) (he : e ^ 2 = 1) : mean (gauss s u) (fun x => ind (T ≤ e * (x - u))) ≤ .ofReal (exp (1 - T ^ 2 / (2 * s ^ 2))) := by
    have h := mgf_le_centre one_le_two hs u (T / s ^ 2 * e)
    simp only [mul_assoc (T / s ^ 2)] at h
    refine (chernoff _ (fun x : ℤ => e * (x - u)) (l := T / s ^ 2) (K := 1 + (T / s ^ 2 * e) ^ 2 * s ^ 2 / 2) (by positivity)
      (h.trans (ENNReal.ofReal_le_ofReal ?_))).trans_eq ?_
    · rw [exp_add]
      refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
      rw [div_le_iff₀ (by linarith)]
      nlinarith [add_one_le_exp (1 : ℝ)]
    · congr 2; rw [mul_pow, he]; field_simp; ring
  rw [two_mul, ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le]
  refine le_trans (mean_ind_mono _ fun x _ hx => ?_) ((mean_ind_or_le _ _ _).trans (add_le_add (one 1 (by norm_num)) (one (-1) (by norm_num))))
  simpa only [one_mul, neg_one_mul] using le_abs.1 hx

/-- Rejection from the integers of a window gives the discrete Gaussian. -/
theorem window_near {s c : ℝ} {lo : ℤ} {y : ℤ → ℤ} (s1 : 2 ^ 25 ≤ s) (s2 : s ^ 2 ≤ 14 * 10 ^ 14) (l : (lo : ℝ) + 2 ^ 30 ≤ c) (r : c < lo + 2 ^ 30 + 1)
    (hy : ∀ n : ℤ, |n - c| ≤ 2 ^ 31 → |y n / 2 ^ 640 - (n - c) ^ 2 / (2 * s ^ 2)| ≤ 2⁻¹ ^ 500) :
    Common.excess (gauss s c) (retry (2 ^ 13) (evenBy lo 31) (fun n => coin (y n)) 0) ≤ 2⁻¹ ^ 251 := by
  have s0 : 0 < s := by linarith
  have t0 := theta_pos s0 c
  have low : 0.028 ≤ theta s c / 2 ^ 31 := by
    have := (theta_mem two_pos (by linarith : 2 ≤ s) c).1
    have p : 2.4 ≤ √(2 * π) := le_sqrt_of_sq_le (by linarith [pi_gt_three])
    have q : 2 ^ 25 * 2.4 * (3 / 4) ≤ s * √(2 * π) * (1 - delta 2) := by have := delta_two; gcongr; linarith
    rw [le_div_iff₀ (by positivity)]
    linarith
  have inside {n : ℤ} (h : n ∈ (evenBy lo 31).support) : |n - c| ≤ 2 ^ 31 := by
    rw [PMF.mem_support_iff, evenBy_apply] at h
    have m : n ∈ Set.Ico lo (lo + 2 ^ 31) := by_contra fun m => h (by rw [ind_neg m, ENNReal.zero_div])
    have a : (lo : ℝ) ≤ n := by exact_mod_cast m.1
    have b : (n : ℝ) < lo + 2 ^ 31 := by exact_mod_cast m.2
    rw [abs_le]; constructor <;> linarith
  have out : (gauss s c).toMeasure (Set.Ico lo (lo + 2 ^ 31))ᶜ ≤ .ofReal (2⁻¹ ^ 300) := by
    rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ .of_discrete]
    refine le_trans (b := mean (gauss s c) fun n => ind (2 ^ 30 - 1 ≤ |n - c|)) ?_ ((tail (by linarith) c (by norm_num)).trans (ENNReal.ofReal_le_ofReal ?_))
    · rw [mean_ind]
      refine (gauss s c).toOuterMeasure.mono fun n h => show (2 : ℝ) ^ 30 - 1 ≤ |n - c| from ?_
      rcases not_and_or.1 h with m | m
      · have a : (n : ℝ) < lo := by exact_mod_cast not_le.1 m
        exact le_abs.2 (.inr (by linarith))
      · have a : (lo : ℝ) + 2 ^ 31 ≤ n := by exact_mod_cast not_lt.1 m
        exact le_abs.2 (.inl (by linarith))
    · have e : exp (1 - (2 ^ 30 - 1) ^ 2 / (2 * s ^ 2)) ≤ exp (-(301 : ℕ)) := exp_le_exp.2 (by
        have : 302 ≤ (2 ^ 30 - 1) ^ 2 / (2 * s ^ 2) := by rw [le_div_iff₀ (by positivity)]; linarith
        push_cast; linarith)
      linarith [Draws.exp_neg_le 301]
  have e : (evenBy lo 31).toMeasure.withDensity (fun n => .ofReal (rho s (n - c))) =
      ENNReal.ofReal (theta s c / 2 ^ 31) • (gauss s c).toMeasure.restrict (Set.Ico lo (lo + 2 ^ 31)) := Measure.ext_of_singleton fun n => by
    rw [withDensity_apply _ (measurableSet_singleton n), lintegral_singleton, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton n), evenBy_apply,
      Measure.smul_apply, Measure.restrict_apply (measurableSet_singleton n), smul_eq_mul]
    by_cases m : n ∈ Set.Ico lo (lo + 2 ^ 31)
    · rw [ind_pos m, Set.inter_eq_left.2 (Set.singleton_subset_iff.2 m), PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton n), gauss_apply s0.ne',
        ← ENNReal.ofReal_mul (by positivity), one_div, ENNReal.inv_pow, Cos.halves, ← ENNReal.ofReal_mul (rho_pos ..).le]
      congr 1; field_simp
    · rw [ind_neg m, Set.singleton_inter_eq_empty.2 m]; simp
  have main := ((Shadows.self (evenBy lo 31)).mono (R₁ := fun b x : ℤ => b = x ∧ |b - c| ≤ 2 ^ 31) (fun b hb x h => ⟨h, inside hb⟩) le_rfl).target
    (ν := (gauss s c).toMeasure) (φ := fun n => .ofReal (rho s (n - c))) (η := 2⁻¹ ^ 480) (a := .ofReal (1 / 40)) (ok := fun n => coin (y n))
    .of_discrete (fun n => ENNReal.ofReal_le_one.2 (rho_le_one ..)) (fun b x ⟨h, m⟩ => by
      subst h
      have := coin_near ((hy b m).trans (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (abs_nonneg _))))
      rwa [← neg_div, ← rho, min_eq_left (ENNReal.ofReal_le_one.2 (rho_le_one s _))] at this)
    .of_discrete out e (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top (by
      rw [zero_add, Cos.halves, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by norm_num) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith)) (2 ^ 13) 0
  refine (main.mono (fun b _ x h => h.1.1) ?_).excess
  have t := tries_le (a := .ofReal (1 / 40)) (n := 2 ^ 13) (k := 253) (by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by norm_num))
  refine (add_le_add_left (add_le_add_left t _) _).trans ?_
  rw [zero_add, Cos.halves, Cos.halves, Cos.halves, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_div_of_pos (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

/-- A quotient by a power of two, on the real scale. -/
theorem quot_close (b : ℤ) (k j : ℕ) : |((b / 2 ^ k : ℤ) : ℝ) / 2 ^ j - b / 2 ^ k / 2 ^ j| ≤ 2⁻¹ ^ j := by
  obtain ⟨l, r⟩ := Cos.quot_near b (d := 2 ^ k) (by positivity)
  rw [Int.cast_pow, Int.cast_ofNat] at l r
  rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ j), inv_pow, ← one_div]
  exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) (by positivity)
theorem exponent_near (d : ℤ) (κ : ℝ) (b : |(d : ℝ) / 2 ^ 640| ≤ 2 ^ 31) :
    |((d ^ 2 * fix 700 κ / 2 ^ 1340 : ℤ) : ℝ) / 2 ^ 640 - (d / 2 ^ 640) ^ 2 * κ| ≤ 2⁻¹ ^ 500 := by
  have q := quot_close (d ^ 2 * fix 700 κ) 1340 640
  have f := fix_near 700 κ
  rw [Int.cast_mul, Int.cast_pow, show (d : ℝ) ^ 2 * fix 700 κ / 2 ^ 1340 / 2 ^ 640 = (d / 2 ^ 640) ^ 2 * (fix 700 κ / 2 ^ 700) by ring] at q
  refine (abs_sub_le _ _ _).trans ((add_le_add q (le_trans (b := (2 ^ 31) ^ 2 * 2⁻¹ ^ 700) ?_ le_rfl)).trans (by norm_num))
  rw [← mul_sub, abs_mul, abs_pow]
  gcongr
theorem centre_near {θ' : ℤ} {θ : ℝ} (b : |θ| ≤ 2 ^ 10) (h : |θ' / 2 ^ 640 - θ| ≤ 2⁻¹ ^ 560) :
    |(θ - 2⁻¹ ^ 29) / unit - (((θ' - 2 ^ 611) * fix 640 (1 / unit) / 2 ^ 640 : ℤ) : ℝ) / 2 ^ 640| ≤ 2⁻¹ ^ 500 := by
  have q := quot_close ((θ' - 2 ^ 611) * fix 640 (1 / unit)) 640 640
  have f := fix_near 640 (1 / unit)
  have u : |1 / unit| ≤ 2 ^ 40 := by
    rw [abs_of_pos (one_div_pos.2 Qty.unit_pos), div_le_iff₀ Qty.unit_pos]; linarith [Qty.unit_mem.1]
  rw [Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_ofNat] at q
  rw [div_eq_mul_one_div _ unit]
  generalize (((θ' - 2 ^ 611) * fix 640 (1 / unit) / 2 ^ 640 : ℤ) : ℝ) / 2 ^ 640 = w at *
  generalize (fix 640 (1 / unit) : ℝ) = F at *
  generalize 1 / unit = v at *
  rw [show ((θ' : ℝ) - 2 ^ 611) * F / 2 ^ 640 / 2 ^ 640 = (θ' / 2 ^ 640 - 2⁻¹ ^ 29) * (F / 2 ^ 640) by ring] at q
  generalize (θ' : ℝ) / 2 ^ 640 = a at *
  generalize F / 2 ^ 640 = x at *
  have a1 : |a - 2⁻¹ ^ 29| ≤ 2 ^ 11 := by rw [abs_le] at *; constructor <;> linarith [b.1, b.2, h.1, h.2]
  have t1 : |(a - θ) * v| ≤ 2⁻¹ ^ 560 * 2 ^ 40 := by rw [abs_mul]; gcongr
  have t2 : |(a - 2⁻¹ ^ 29) * (x - v)| ≤ 2 ^ 11 * 2⁻¹ ^ 640 := by rw [abs_mul]; gcongr
  rw [abs_le] at q t1 t2 ⊢
  constructor <;> linarith [q.1, q.2, t1.1, t1.2, t2.1, t2.2]
end Dither

open Dither in
theorem ditherNear : DitherNear := fun θ' θ b h => by
  have u0 := Qty.unit_pos
  have u1 := pow_le_pow_left₀ (by norm_num) Qty.unit_mem.1 2
  have u2 := pow_le_pow_left₀ u0.le Qty.unit_mem.2 2
  have c := centre_near b h
  unfold dithered ditherBy
  generalize (θ' - 2 ^ 611) * fix 640 (1 / unit) / 2 ^ 640 = u at *
  have sq : (√(2⁻¹ ^ 28 + unit ^ 2 / 12) / unit) ^ 2 = (2⁻¹ ^ 28 + unit ^ 2 / 12) / unit ^ 2 := by rw [div_pow, sq_sqrt (by positivity)]
  have s1 : 2 ^ 25 ≤ √(2⁻¹ ^ 28 + unit ^ 2 / 12) / unit := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [sq, le_div_iff₀ (by positivity)]; linarith
  have s2 : (√(2⁻¹ ^ 28 + unit ^ 2 / 12) / unit) ^ 2 ≤ 14 * 10 ^ 14 := by rw [sq, div_le_iff₀ (by positivity)]; linarith
  have k : unit ^ 2 / (2 * (2⁻¹ ^ 28 + unit ^ 2 / 12)) = 1 / (2 * (√(2⁻¹ ^ 28 + unit ^ 2 / 12) / unit) ^ 2) := by rw [sq]; field_simp
  rw [k]
  generalize √(2⁻¹ ^ 28 + unit ^ 2 / 12) / unit = s at *
  obtain ⟨l, r⟩ := Cos.quot_near u (d := 2 ^ 640) (by positivity)
  rw [Int.cast_pow, Int.cast_ofNat] at l r
  refine (excess_triangle _ (gauss s (u / 2 ^ 640)) _).trans ((add_le_add (excess_le_ofReal (ε := 2⁻¹ ^ 251)
    ((Gauss.statDist_gauss_centre (s := s) (by linarith) ..).trans ?_)) (window_near s1 s2 ?_ ?_ fun n m => ?_)).trans ?_)
  · rw [div_le_iff₀ (by linarith)]; linarith
  · rw [Int.cast_sub, Int.cast_pow, Int.cast_ofNat]; linarith
  · rw [Int.cast_sub, Int.cast_pow, Int.cast_ofNat]; linarith
  · have e : ((n * 2 ^ 640 - u : ℤ) : ℝ) / 2 ^ 640 = n - u / 2 ^ 640 := by
      rw [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, sub_div, mul_div_cancel_right₀ _ (by positivity)]
    have := exponent_near (n * 2 ^ 640 - u) (1 / (2 * s ^ 2)) (e ▸ m)
    rwa [e, mul_one_div] at this
  · rw [Cos.halves, Cos.halves, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)

end Glaze.Game.Line
