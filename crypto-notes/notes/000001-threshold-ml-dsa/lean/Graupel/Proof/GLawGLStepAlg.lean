import Graupel.Proof.GLawGLStepBase

set_option linter.unusedSectionVars false

namespace Mldsa.LawG.Lb.LStepP

lemma kap_case {a b e e' z r M m zs zh cb gbx θ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (he : |e| ≤ r * a) (hr : 0 ≤ r) (he' : |e' - z| ≤ r * m) (hz : |z| ≤ zh) (hm0 : 0 ≤ m)
    (hmM : m ≤ M) (hMc : M ≤ cb) (hcbz : cb + zs < 1) (hbm : 1 - m - zs ≤ b) (hzs : 0 ≤ zs)
    (haM : a ≤ gbx) (hθ : 0 < θ) :
    e ^ 2 / a + e' ^ 2 / b ≤ r ^ 2 * (gbx + (1 + 1 / θ) * M ^ 2 / (1 - M - zs)) +
      (1 + θ) * zh ^ 2 / (1 - cb - zs) := by
  have hq : 0 < 1 - cb - zs := by linarith
  have h1 : e ^ 2 / a ≤ r ^ 2 * gbx := by
    rw [div_le_iff₀ ha]
    have : e ^ 2 ≤ (r * a) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) he 2
    nlinarith [mul_le_mul_of_nonneg_left haM (mul_nonneg (sq_nonneg r) ha.le)]
  have h2 : e' ^ 2 ≤ (1 + θ) * zh ^ 2 + (1 + 1 / θ) * (r * m) ^ 2 := by
    have k1 : (e' - z) ^ 2 ≤ (r * m) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) he' 2
    have k2 : z ^ 2 ≤ zh ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hz 2
    have k3 : e' ^ 2 ≤ (1 + θ) * z ^ 2 + (1 + 1 / θ) * (e' - z) ^ 2 := by
      have : e' = z + (e' - z) := by ring
      have h4 : 2 * (z * (e' - z)) ≤ θ * z ^ 2 + (e' - z) ^ 2 / θ := by
        have : 0 ≤ (θ * z - (e' - z)) ^ 2 / θ := by positivity
        have e5 : (θ * z - (e' - z)) ^ 2 / θ = θ * z ^ 2 - 2 * (z * (e' - z)) + (e' - z) ^ 2 / θ := by
          field_simp; ring
        linarith
      have e6 : (1 + 1 / θ) * (e' - z) ^ 2 = (e' - z) ^ 2 + (e' - z) ^ 2 / θ := by ring
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left k2 (by linarith : (0:ℝ) ≤ 1 + θ),
      mul_le_mul_of_nonneg_left k1 (by positivity : (0:ℝ) ≤ 1 + 1 / θ)]
  have hbq : 1 - cb - zs ≤ b := by linarith
  have hMz : M + zs < 1 := by linarith
  have hmb : 0 < 1 - m - zs := by linarith
  have h3 : e' ^ 2 / b ≤ (1 + θ) * zh ^ 2 / (1 - cb - zs) + (1 + 1 / θ) * r ^ 2 * (m ^ 2 / (1 - m - zs)) := by
    rw [div_le_iff₀ hb]
    have t1 : (1 + θ) * zh ^ 2 ≤ (1 + θ) * zh ^ 2 / (1 - cb - zs) * b := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hq]
      exact mul_le_mul_of_nonneg_left hbq (by positivity)
    have t2 : (1 + 1 / θ) * (r * m) ^ 2 ≤ (1 + 1 / θ) * r ^ 2 * (m ^ 2 / (1 - m - zs)) * b := by
      have : m ^ 2 ≤ m ^ 2 / (1 - m - zs) * b := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hmb]
        exact mul_le_mul_of_nonneg_left hbm (sq_nonneg m)
      have e7 : (1 + 1 / θ) * (r * m) ^ 2 = (1 + 1 / θ) * r ^ 2 * m ^ 2 := by ring
      rw [e7, mul_assoc ((1 + 1 / θ) * r ^ 2)]
      exact mul_le_mul_of_nonneg_left this (by positivity)
    nlinarith
  have h4 : m ^ 2 / (1 - m - zs) ≤ M ^ 2 / (1 - M - zs) := frac_mono hm0 hmM hMz
  have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : (0:ℝ) ≤ (1 + 1 / θ) * r ^ 2)
  have e8 : r ^ 2 * (gbx + (1 + 1 / θ) * M ^ 2 / (1 - M - zs)) =
      r ^ 2 * gbx + (1 + 1 / θ) * r ^ 2 * (M ^ 2 / (1 - M - zs)) := by ring
  rw [e8]
  linarith

end Mldsa.LawG.Lb.LStepP
