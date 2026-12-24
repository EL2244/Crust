import Glaze.Game.Proof.Line.Target
import Glaze.Game.Proof.Figures.SphereTails
/-! # One coordinate of a uniform direction -/
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 5000
namespace Glaze.Game.Line
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical JointTest Heavy
open Finset hiding image
open Cost.Leak (expNeg squared)
open scoped ENNReal
namespace Cos

theorem quot_near (b : ℤ) {d : ℤ} (hd : 0 < d) : ((b / d : ℤ) : ℝ) ≤ b / d ∧ (b : ℝ) / d < (b / d : ℤ) + 1 := by
  have d0 : (0 : ℝ) < d := by exact_mod_cast hd
  have e : (d : ℝ) * (b / d : ℤ) + (b % d : ℤ) = b := by exact_mod_cast Int.mul_ediv_add_emod b d
  have l : (0 : ℝ) ≤ (b % d : ℤ) := by exact_mod_cast Int.emod_nonneg b hd.ne'
  have u : ((b % d : ℤ) : ℝ) < d := by exact_mod_cast Int.emod_lt_of_pos b hd
  rw [le_div_iff₀ d0, div_lt_iff₀ d0]
  constructor <;> nlinarith
theorem cut_near (k j : ℕ) {b : ℤ} {u : ℝ} (h : |b / 2 ^ (k + j) - u| ≤ 2⁻¹ ^ (k + j)) : |((b / 2 ^ k : ℤ) : ℝ) / 2 ^ j - u| ≤ 2 / 2 ^ j := by
  obtain ⟨l, r⟩ := quot_near b (d := 2 ^ k) (by positivity)
  rw [Int.cast_pow, Int.cast_ofNat] at l r
  rw [inv_pow, pow_add, ← div_div, mul_inv] at h
  have D1 : ((2 : ℝ) ^ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  have S0 : (0 : ℝ) < (2 ^ j)⁻¹ := by positivity
  simp only [div_eq_mul_inv _ ((2 : ℝ) ^ j)] at h ⊢
  generalize ((2 : ℝ) ^ j)⁻¹ = s at *
  generalize ((2 : ℝ) ^ k)⁻¹ = t at h D1
  generalize (b : ℝ) / 2 ^ k = z at *
  generalize ((b / 2 ^ k : ℤ) : ℝ) = q at *
  rw [abs_le] at h ⊢
  constructor <;> nlinarith [h.1, h.2]
theorem short_near {b : ℤ} {u : ℝ} (h : Within (2⁻¹ ^ P) b u) : |(short b : ℝ) / 2 ^ 640 - u| ≤ 2 / 2 ^ 640 := by
  unfold Within at h
  rw [show P = P - 640 + 640 from rfl] at h
  exact cut_near (P - 640) 640 h
theorem cap_near {b : ℤ} {u : ℝ} (h : Within (2⁻¹ ^ P) b u) (hu : |u| ≤ 1) :
    cap b ≤ 2 ^ 640 ∧ |(cap b : ℝ) / 2 ^ 640 - (1 - u ^ 2) ^ 127| ≤ 2⁻¹ ^ 620 := by
  have s := short_near h
  unfold cap
  generalize short b = q at *
  obtain ⟨l, r⟩ := quot_near (q ^ 2) (d := 2 ^ 640) (by positivity)
  have w0 : 0 ≤ q ^ 2 / 2 ^ 640 := Int.ediv_nonneg (sq_nonneg q) (by positivity)
  obtain ⟨w, hw⟩ := Int.eq_ofNat_of_zero_le w0
  rw [hw, Int.cast_pow, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast] at l r
  rw [hw, Int.toNat_natCast]
  have u2 : u ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg u) hu
  have near : |((2 ^ 640 - w : ℕ) : ℝ) / 2 ^ 640 - (1 - u ^ 2)| ≤ 7 / 2 ^ 640 := by
    have c : ((2 ^ 640 : ℕ) : ℝ) = 2 ^ 640 := Cost.Leak.cast640
    have S1 : (2 : ℝ) ≤ 2 ^ 640 := by norm_num
    have cases : ((2 ^ 640 - w : ℕ) : ℝ) = 2 ^ 640 - w ∨ (((2 ^ 640 - w : ℕ) : ℝ) = 0 ∧ (2 : ℝ) ^ 640 ≤ w) := by
      rcases le_total w (2 ^ 640) with k | k
      · rw [Nat.cast_sub k, c]; exact .inl rfl
      · rw [Nat.sub_eq_zero_of_le k, ← c]; exact .inr ⟨Nat.cast_zero, by exact_mod_cast k⟩
    generalize ((2 ^ 640 - w : ℕ) : ℝ) = x at *
    clear c w0 hw h
    generalize (2 : ℝ) ^ 640 = S at *
    have S0 : 0 < S := by linarith
    have i0 : 0 < S⁻¹ := inv_pos.2 S0
    have i1 : S * S⁻¹ = 1 := mul_inv_cancel₀ S0.ne'
    have i2 : S⁻¹ ≤ 1 / 2 := by nlinarith
    simp only [div_eq_mul_inv] at *
    have sq : |(q * S⁻¹) ^ 2 - u ^ 2| ≤ 6 * S⁻¹ := by
      rw [sq_sub_sq, abs_mul]
      have : |q * S⁻¹ + u| ≤ 3 := by rw [abs_le] at *; constructor <;> linarith [s.1, s.2, hu.1, hu.2]
      nlinarith [abs_nonneg (q * S⁻¹ - u), abs_nonneg (q * S⁻¹ + u)]
    have l' := mul_le_mul_of_nonneg_right l i0.le
    have r' := mul_le_mul_of_nonneg_right r.le i0.le
    rw [abs_le] at sq ⊢
    rcases cases with rfl | ⟨rfl, k⟩
    · constructor <;> nlinarith [sq.1, sq.2]
    · have := mul_le_mul_of_nonneg_right k i0.le
      constructor <;> nlinarith [sq.1, sq.2]
  obtain ⟨a, e⟩ := power127_near (Nat.sub_le _ w) (by linarith) (by nlinarith [sq_nonneg u]) near
  exact ⟨a, e.trans (by norm_num)⟩

theorem halves (k : ℕ) : (2⁻¹ : ℝ≥0∞) ^ k = .ofReal (2⁻¹ ^ k) := by
  rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
/-- A chance that a fraction gives, against a real. -/
theorem chance_close {a b : ℕ} {y η : ℝ} (hb : 0 < b) (y0 : 0 ≤ y) (y1 : y ≤ 1) (h : |(a : ℝ) / b - y| ≤ η) :
    chance a b true ≤ .ofReal y + .ofReal η ∧ .ofReal y ≤ chance a b true + .ofReal η := by
  have b0 : (0 : ℝ) < b := by exact_mod_cast hb
  have η0 := (abs_nonneg _).trans h
  have e : chance a b true = .ofReal (min ((a : ℝ) / b) 1) := by
    rw [chance_apply hb, ENNReal.ofReal_min, ENNReal.ofReal_div_of_pos b0, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  rw [e, ← ENNReal.ofReal_add y0 η0, ← ENNReal.ofReal_add (le_min (by positivity) zero_le_one) η0]
  rw [abs_le] at h
  refine ⟨ENNReal.ofReal_le_ofReal ((min_le_left ..).trans (by linarith [h.2])), ENNReal.ofReal_le_ofReal ?_⟩
  rcases le_total ((a : ℝ) / b) 1 with k | k
  · rw [min_eq_left k]; linarith [h.1]
  · rw [min_eq_right k]; linarith
theorem even_unit (p : ℕ) : Shadows (evenBy (-2 ^ p) (p + 1)) volume[|Set.Ico (-1 : ℝ) 1]
    (fun b x => |b / 2 ^ p - x| ≤ 2⁻¹ ^ p ∧ |x| ≤ 1) 0 := by
  have S0 : (0 : ℝ) < 2 ^ p := by positivity
  have h := Shadows.even (-2 ^ p) (p + 1) p
  rw [show ((-2 ^ p : ℤ) : ℝ) / 2 ^ p = -1 by push_cast; field_simp,
    show (((-2 ^ p : ℤ) : ℝ) + 2 ^ (p + 1)) / 2 ^ p = 1 by push_cast; rw [pow_succ]; field_simp; ring] at h
  have z : volume[|Set.Ico (-1 : ℝ) 1] (Set.Icc (-1) 1)ᶜ ≤ 0 := by
    rw [cond_apply measurableSet_Ico, ← Set.diff_eq, Set.diff_eq_empty.2 Set.Ico_subset_Icc_self, measure_empty, mul_zero]
  refine (h.avoid z).mono (fun b _ x ⟨⟨l, r⟩, m⟩ => ⟨?_, abs_le.2 (not_not.1 m)⟩) (by simp)
  rw [inv_pow, show (b : ℝ) / 2 ^ p - x = (b - 2 ^ p * x) * (2 ^ p)⁻¹ by field_simp, abs_mul, abs_of_pos (inv_pos.2 S0)]
  exact mul_le_of_le_one_left (inv_pos.2 S0).le (abs_le.2 ⟨by linarith, by linarith⟩)
end Cos

open Cos in
theorem cosNear : CosNear := by
  have := projLaw_prob 256 1
  have : IsProbabilityMeasure volume[|Set.Ico (-1 : ℝ) 1] := cond_isProbabilityMeasure_of_finite (by simp) (by simp)
  have d0 := Qty.dens_pos
  have d1 := Qty.dens_le
  have e : (volume[|Set.Ico (-1 : ℝ) 1]).withDensity (fun u => .ofReal ((1 - u ^ 2) ^ 127)) =
      ENNReal.ofReal (1 / (2 * Qty.dens)) • (projLaw 256 1).restrict Set.univ := by
    rw [Measure.restrict_univ, Qty.projLaw_eq, ProbabilityTheory.cond, withDensity_smul_measure, Measure.restrict_congr_set Ico_ae_eq_Icc,
      show (fun t : ℝ => ENNReal.ofReal (Qty.dens * (1 - t ^ 2) ^ 127)) = ENNReal.ofReal Qty.dens • fun t : ℝ => ENNReal.ofReal ((1 - t ^ 2) ^ 127) from
        funext fun t => ENNReal.ofReal_mul d0.le, withDensity_smul' _ _ ENNReal.ofReal_ne_top, smul_smul,
      ← ENNReal.ofReal_mul (by positivity), Real.volume_Ico, ← ENNReal.ofReal_inv_of_pos (by norm_num)]
    congr 2; field_simp; norm_num
  have one (u : ℝ) : ENNReal.ofReal ((1 - u ^ 2) ^ 127) ≤ 1 := ENNReal.ofReal_le_one.2 (by
    rcases le_total 0 (1 - u ^ 2) with k | k
    · exact pow_le_one₀ k (by nlinarith [sq_nonneg u])
    · exact (Odd.pow_nonpos (by decide) k).trans zero_le_one)
  have main := (even_unit P).target (ν := projLaw 256 1) (φ := fun u => .ofReal ((1 - u ^ 2) ^ 127)) (η := .ofReal (2⁻¹ ^ 620)) (τ := 0)
    (a := .ofReal (1 / 16)) (ok := fun u => chance (cap u) (2 ^ 640)) (by fun_prop) one (fun b u h => by
      have u2 : u ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg u) h.2
      exact chance_close (by positivity) (pow_nonneg (by linarith) _) (ENNReal.ofReal_le_one.1 (one u))
        (by rw [Cost.Leak.cast640]; exact (cap_near h.1 h.2).2))
    MeasurableSet.univ (by simp) e (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top (by
      rw [zero_add, mul_zero, add_zero, ← ENNReal.ofReal_add (by norm_num) (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_trans (b := 1 / 14) (by norm_num) ?_)
      exact one_div_le_one_div_of_le (by positivity) (by linarith)) (2 ^ 12) 0
  refine main.mono (fun b _ u h => h.1) ?_
  have t := tries_le (a := .ofReal (1 / 16)) (n := 2 ^ 12) (k := 251) (by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by norm_num))
  rw [add_zero, zero_add]
  refine (add_le_add t le_rfl).trans ?_
  rw [halves, halves, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_div_of_pos (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

end Glaze.Game.Line
