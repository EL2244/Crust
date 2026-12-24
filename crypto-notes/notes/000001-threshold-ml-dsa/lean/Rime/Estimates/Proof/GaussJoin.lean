import Common.Tools.GaussTheta
open Common Common.Gauss
noncomputable section
namespace Rime.Estimates.Grid
open Classical Real
open scoped ENNReal

def keep (x : ℝ) : ℝ≥0∞ := .ofReal (1 - delta √x)
def bell (D x : ℝ) : ℝ≥0∞ := .ofReal (rho √D x / √D)

theorem one_sub_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ENNReal.ofReal (1 - (a + b)) ≤ .ofReal (1 - a) * .ofReal (1 - b) := by
  by_cases h1 : 1 - a < 0
  · rw [ENNReal.ofReal_of_nonpos (by linarith)]; exact zero_le
  by_cases h2 : 1 - b < 0
  · rw [ENNReal.ofReal_of_nonpos (by linarith)]; exact zero_le
  rw [← ENNReal.ofReal_mul (not_lt.1 h1)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [not_lt.1 h1, not_lt.1 h2])
theorem one_sub_mul {a : ℝ} (ha : 0 ≤ a) (m : ℕ) : ENNReal.ofReal (1 - m * a) ≤ .ofReal (1 - a) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    calc ENNReal.ofReal (1 - ((m + 1 : ℕ) : ℝ) * a) = .ofReal (1 - (m * a + a)) := by congr 1; push_cast; ring
      _ ≤ .ofReal (1 - m * a) * .ofReal (1 - a) := one_sub_add (by positivity) ha
      _ ≤ _ := by gcongr
theorem rho_sqrt {v : ℝ} (hv : 0 ≤ v) (x : ℝ) : rho √v x = exp (-x ^ 2 / (2 * v)) := by
  unfold rho; rw [Real.sq_sqrt hv]
theorem join {v D : ℝ} (hv : 0 < v) (hD : 0 < D) (c x z : ℝ) : rho √v z * rho √D (x - c * z) =
    rho √(D + c ^ 2 * v) x * rho √(v * D / (D + c ^ 2 * v)) (z - c * v * x / (D + c ^ 2 * v)) := by
  have hE : 0 < D + c ^ 2 * v := by positivity
  rw [rho_sqrt hv.le, rho_sqrt hD.le, rho_sqrt hE.le, rho_sqrt (by positivity), ← Real.exp_add, ← Real.exp_add]
  congr 1
  field_simp
  ring
theorem keep_mul (a : ℝ) {y : ℝ} (hy : 0 ≤ y) : keep a * .ofReal y = .ofReal ((1 - delta √a) * y) := by
  rw [keep, ENNReal.ofReal_mul' hy]
theorem theta_keep_le {a v : ℝ} (ha : 0 < a) (hav : a ≤ v) (u : ℝ) : (1 - delta √a) * theta √v u ≤ √v * √(2 * π) := by
  have hm := theta_mem (Real.sqrt_pos.2 ha) (Real.sqrt_le_sqrt hav) u
  have hc : 0 ≤ √v * √(2 * π) := by positivity
  have ht := theta_pos (Real.sqrt_pos.2 (ha.trans_le hav)) u
  by_cases h1 : 1 - delta √a < 0
  · nlinarith
  · have h1 := not_lt.1 h1
    nlinarith [mul_le_mul_of_nonneg_left hm.2 h1, mul_nonneg hc (sq_nonneg (delta √a))]
theorem le_theta_keep {a v : ℝ} (ha : 0 < a) (hav : a ≤ v) (u : ℝ) : (1 - delta √a) * (√v * √(2 * π)) ≤ theta √v u := by
  have hm := theta_mem (Real.sqrt_pos.2 ha) (Real.sqrt_le_sqrt hav) u
  linarith [hm.1]
theorem keep_theta_le {a v : ℝ} (ha : 0 < a) (hav : a ≤ v) (u : ℝ) :
    keep a * .ofReal (theta √v u) ≤ .ofReal (√v * √(2 * π)) := by
  rw [keep_mul _ (theta_pos (Real.sqrt_pos.2 (ha.trans_le hav)) u).le]
  exact ENNReal.ofReal_le_ofReal (theta_keep_le ha hav u)
theorem keep_le_theta {a v : ℝ} (ha : 0 < a) (hav : a ≤ v) (u : ℝ) :
    keep a * .ofReal (√v * √(2 * π)) ≤ .ofReal (theta √v u) := by
  rw [keep_mul _ (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_theta_keep ha hav u)
theorem tsum_rho {s : ℝ} (hs : s ≠ 0) (m : ℝ) : ∑' z : ℤ, ENNReal.ofReal (rho s (z - m)) = .ofReal (theta s m) :=
  tsum_weights hs m
theorem smooth {v D a b c : ℝ} (hD : 0 < D) (ha : 0 < a) (haw : 1 / v + c ^ 2 / D ≤ 1 / a) (hb : 0 < b) (hbv : b ≤ v) (x : ℝ) :
    keep a * keep b * mean (gauss √v) (fun z => bell D (x - c * z)) ≤ bell (D + c ^ 2 * v) x := by
  have hv : 0 < v := hb.trans_le hbv
  have hE : 0 < D + c ^ 2 * v := by positivity
  have hW : 0 < v * D / (D + c ^ 2 * v) := by positivity
  have haW : a ≤ v * D / (D + c ^ 2 * v) := by
    have e : 1 / v + c ^ 2 / D = 1 / (v * D / (D + c ^ 2 * v)) := by field_simp
    rw [e] at haw
    exact (one_div_le_one_div hW ha).1 haw
  have hs : √v ≠ 0 := (Real.sqrt_pos.2 hv).ne'
  have hθ := theta_pos (Real.sqrt_pos.2 hv) 0
  have hsD := Real.sqrt_pos.2 hD
  have hsE := Real.sqrt_pos.2 hE
  have e : ∀ z : ℤ, gauss √v 0 z * bell D (x - c * z) = .ofReal (rho √(D + c ^ 2 * v) x / (theta √v 0 * √D)) *
      .ofReal (rho √(v * D / (D + c ^ 2 * v)) (z - c * v * x / (D + c ^ 2 * v))) := by
    intro z
    rw [gauss_apply hs, bell, ← ENNReal.ofReal_mul (div_pos (rho_pos _ _) hθ).le,
      ← ENNReal.ofReal_mul (div_pos (rho_pos _ _) (mul_pos hθ hsD)).le, sub_zero, div_mul_div_comm, join hv hD c x z]
    congr 1; ring
  have hm : mean (gauss √v) (fun z => bell D (x - c * z)) = .ofReal (rho √(D + c ^ 2 * v) x / (theta √v 0 * √D)) *
      .ofReal (theta √(v * D / (D + c ^ 2 * v)) (c * v * x / (D + c ^ 2 * v))) := by
    unfold mean
    simp only [e]
    rw [ENNReal.tsum_mul_left, tsum_rho (Real.sqrt_pos.2 hW).ne']
  rw [hm]
  calc keep a * keep b * (.ofReal (rho √(D + c ^ 2 * v) x / (theta √v 0 * √D)) *
        .ofReal (theta √(v * D / (D + c ^ 2 * v)) (c * v * x / (D + c ^ 2 * v))))
      = (keep a * .ofReal (theta √(v * D / (D + c ^ 2 * v)) (c * v * x / (D + c ^ 2 * v)))) *
        (keep b * .ofReal (rho √(D + c ^ 2 * v) x / (theta √v 0 * √D))) := by ring
    _ ≤ .ofReal (√(v * D / (D + c ^ 2 * v)) * √(2 * π)) * (keep b * .ofReal (rho √(D + c ^ 2 * v) x / (theta √v 0 * √D))) := by
      gcongr; exact keep_theta_le ha haW _
    _ = .ofReal (√(v * D / (D + c ^ 2 * v)) * √(2 * π) * ((1 - delta √b) * (rho √(D + c ^ 2 * v) x / (theta √v 0 * √D)))) := by
      rw [keep_mul _ (div_pos (rho_pos _ _) (mul_pos hθ hsD)).le, ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ bell (D + c ^ 2 * v) x := by
      refine ENNReal.ofReal_le_ofReal ?_
      have hk := le_theta_keep hb hbv 0
      have hR := rho_pos √(D + c ^ 2 * v) x
      have e2 : √(v * D / (D + c ^ 2 * v)) = √v * √D / √(D + c ^ 2 * v) := by
        rw [Real.sqrt_div' _ hE.le, Real.sqrt_mul hv.le]
      rw [e2]
      have e3 : √v * √D / √(D + c ^ 2 * v) * √(2 * π) * ((1 - delta √b) * (rho √(D + c ^ 2 * v) x / (theta √v 0 * √D))) =
          ((1 - delta √b) * (√v * √(2 * π)) / theta √v 0) * (rho √(D + c ^ 2 * v) x / √(D + c ^ 2 * v)) := by
        field_simp
      rw [e3]
      exact mul_le_of_le_one_left (div_pos hR hsE).le ((div_le_one hθ).2 hk)
theorem sum_bell {a D : ℝ} (ha : 0 < a) (haD : a ≤ D) (x : ℝ) : keep a * ∑' j : ℤ, bell D (j - x) ≤ .ofReal √(2 * π) := by
  have hD : 0 < D := ha.trans_le haD
  have hs := Real.sqrt_pos.2 hD
  have e : ∀ j : ℤ, bell D (j - x) = .ofReal (rho √D (j - x)) * .ofReal (√D)⁻¹ := by
    intro j; rw [bell, div_eq_mul_inv, ENNReal.ofReal_mul (rho_pos _ _).le]
  simp only [e]
  rw [ENNReal.tsum_mul_right, tsum_rho hs.ne', ← mul_assoc]
  calc keep a * .ofReal (theta √D x) * .ofReal (√D)⁻¹ ≤ .ofReal (√D * √(2 * π)) * .ofReal (√D)⁻¹ := by
        gcongr; exact keep_theta_le ha haD x
    _ = .ofReal √(2 * π) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
end Rime.Estimates.Grid
