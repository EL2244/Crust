import Moulin.Proof.Renyi.AdStepNumH

open MeasureTheory ProbabilityTheory Matrix Finset

set_option linter.unusedSectionVars false

namespace Moulin.Proof.Renyi.Ad.StepLP

open Moulin.Proof.Renyi.Ad Moulin.Proof.Renyi.Ad.StepP

noncomputable def P5 (y : ℝ) : ℝ := 1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 + y ^ 5 / 100
noncomputable def ExpB (m : ℕ) (y : ℝ) : ℝ := 1 / (2 ^ m * (1 + y + y ^ 2 / 2 + y ^ 3 / 6))
noncomputable def EpsiB (τ0 s1 : ℝ) (m : ℕ) (y : ℝ) : ℝ :=
  39895 / 100000 * (s1 / (τ0 ^ 2 - s1 ^ 2 / 4)) * ExpB m y
noncomputable def EpsiSqB (τ0 s1 : ℝ) (m : ℕ) (y : ℝ) : ℝ :=
  2 * (39895 / 100000) * (s1 ^ 2 / (τ0 * (τ0 - s1 / 2) * (τ0 - 3 * s1 / 2))) * ExpB m y
noncomputable def PtB (z0 : ℝ) (m : ℕ) (y : ℝ) : ℝ := 39895 / 100000 * (1 / z0) * ExpB m y

lemma exp_neg_B {x y : ℝ} {m : ℕ} (hy : 0 ≤ y) (hxy : y + m * 0.6931471808 ≤ x) :
    Real.exp (-x) ≤ ExpB m y := exp_neg_le m hy hxy

lemma xexp_sq {x gb bb bmax c q : ℝ} (hx0 : 0 < x) (hx : x ≤ gb) (hbb : 0 < bb) (hbm : bb ≤ bmax)
    (hc : 0 ≤ c) (hy : c * bmax ^ 2 ≤ 1) (hq : gb * P5 (c * bmax ^ 2) ≤ q) :
    x * Real.exp (c * bb ^ 2) ≤ q := by
  have h1 : c * bb ^ 2 ≤ c * bmax ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbb.le hbm 2) hc
  have h2 := NumC.exp_le5 (by positivity : 0 ≤ c * bmax ^ 2) hy
  calc x * Real.exp (c * bb ^ 2) ≤ gb * Real.exp (c * bmax ^ 2) :=
        mul_le_mul hx (Real.exp_le_exp.2 h1) (Real.exp_pos _).le (hx0.le.trans hx)
    _ ≤ gb * P5 (c * bmax ^ 2) := mul_le_mul_of_nonneg_left h2 (hx0.le.trans hx)
    _ ≤ q := hq

lemma epsi_B {τ0 s1 : ℝ} {m : ℕ} {y : ℝ} (hs : 0 < s1) (h2 : 2 * s1 ≤ τ0) (hy : 0 ≤ y)
    (hx : y + m * 0.6931471808 ≤ τ0 ^ 2 / 2 + s1 ^ 2 / 8 - τ0 * s1 / 2) :
    Epsi τ0 s1 ≤ EpsiB τ0 s1 m y := by
  unfold Epsi EpsiB
  have hA : 0 ≤ s1 / (τ0 ^ 2 - s1 ^ 2 / 4) := div_nonneg hs.le (by nlinarith)
  have hE : Real.exp (τ0 * s1 / 2 - τ0 ^ 2 / 2 - s1 ^ 2 / 8) ≤ ExpB m y := by
    have := exp_neg_B (x := τ0 ^ 2 / 2 + s1 ^ 2 / 8 - τ0 * s1 / 2) hy hx
    rwa [show -(τ0 ^ 2 / 2 + s1 ^ 2 / 8 - τ0 * s1 / 2) = τ0 * s1 / 2 - τ0 ^ 2 / 2 - s1 ^ 2 / 8 by ring]
      at this
  exact mul_le_mul (mul_le_mul_of_nonneg_right inv_sqrt_two_pi_le hA) hE (Real.exp_pos _).le
    (mul_nonneg (by norm_num) hA)

lemma epsiSq_B {τ0 s1 : ℝ} {m : ℕ} {y : ℝ} (hs : 0 < s1) (h2 : 2 * s1 ≤ τ0)
    (hy : 0 ≤ y) (hx : y + m * 0.6931471808 ≤ τ0 ^ 2 / 2 + s1 ^ 2 / 8 - 3 * τ0 * s1 / 2) :
    EpsiSq τ0 s1 ≤ EpsiSqB τ0 s1 m y := by
  unfold EpsiSq EpsiSqB
  have hA : 0 ≤ s1 ^ 2 / (τ0 * (τ0 - s1 / 2) * (τ0 - 3 * s1 / 2)) := by
    have : 0 < τ0 - 3 * s1 / 2 := by linarith
    have : 0 < τ0 - s1 / 2 := by linarith
    have : 0 < τ0 := by linarith
    positivity
  have hE : Real.exp (3 * τ0 * s1 / 2 - τ0 ^ 2 / 2 - s1 ^ 2 / 8) ≤ ExpB m y := by
    have := exp_neg_B (x := τ0 ^ 2 / 2 + s1 ^ 2 / 8 - 3 * τ0 * s1 / 2) hy hx
    rwa [show -(τ0 ^ 2 / 2 + s1 ^ 2 / 8 - 3 * τ0 * s1 / 2) = 3 * τ0 * s1 / 2 - τ0 ^ 2 / 2 - s1 ^ 2 / 8 by
      ring] at this
  have h0 : 2 * (√(2 * Real.pi))⁻¹ ≤ 2 * (39895 / 100000) := by linarith [inv_sqrt_two_pi_le]
  exact mul_le_mul (mul_le_mul_of_nonneg_right h0 hA) hE (Real.exp_pos _).le
    (mul_nonneg (by norm_num) hA)

lemma pt_B {z0 : ℝ} {m : ℕ} {y : ℝ} (hz : 0 < z0) (hy : 0 ≤ y) (hx : y + m * 0.6931471808 ≤ z0 ^ 2 / 2) :
    Pt z0 ≤ PtB z0 m y := by
  unfold Pt PtB
  have hE : Real.exp (-z0 ^ 2 / 2) ≤ ExpB m y := by
    have := exp_neg_B (x := z0 ^ 2 / 2) hy hx
    rwa [neg_div]
  have hz1 : 0 ≤ 1 / z0 := by rw [one_div]; exact inv_nonneg.2 hz.le
  exact mul_le_mul (mul_le_mul_of_nonneg_right inv_sqrt_two_pi_le hz1) hE
    (Real.exp_pos _).le (mul_nonneg (by norm_num) hz1)

lemma q_of {x bb gb bmax q : ℝ} {N : ℕ} (h0 : 0 < x) (h1 : x ≤ gb) (hbb : 0 < bb) (hbm : bb ≤ bmax)
    (n_N : 1 ≤ N) (n_yq : ((N : ℝ) - 1) / 2 * bmax ^ 2 ≤ 1)
    (n_q : gb * P5 (((N : ℝ) - 1) / 2 * bmax ^ 2) ≤ q) : x * Real.exp (((N : ℝ) - 1) * bb ^ 2 / 2) ≤ q := by
  have hN1 : (0 : ℝ) ≤ ((N : ℝ) - 1) / 2 := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast n_N
    linarith
  have := xexp_sq h0 h1 hbb hbm hN1 n_yq n_q
  convert this using 3; ring

lemma q2_of {x bb gb bmax q2 Aρ : ℝ} {N : ℕ} (h0 : 0 < x) (h1 : x ≤ gb) (hbb : 0 < bb)
    (hbm : bb ≤ bmax) (n_N : 1 ≤ N) (hA : 0 ≤ Aρ)
    (n_yq2 : (((N : ℝ) - 1) + N * Aρ) / 2 * bmax ^ 2 ≤ 1)
    (n_q2 : gb * P5 ((((N : ℝ) - 1) + N * Aρ) / 2 * bmax ^ 2) ≤ q2) :
    x * Real.exp (bb ^ 2 * (((N : ℝ) - 1) + N * Aρ) / 2) ≤ q2 := by
  have hN1 : (0 : ℝ) ≤ (((N : ℝ) - 1) + N * Aρ) / 2 := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast n_N
    have : 0 ≤ (N : ℝ) * Aρ := by positivity
    linarith
  have := xexp_sq h0 h1 hbb hbm hN1 n_yq2 n_q2
  convert this using 3; ring

lemma r_of {x bb gb bmax k1 r : ℝ} (h1 : x ≤ gb) (hbm : bb ≤ bmax) (n_gb0 : 0 ≤ gb)
    (n_k1 : 0 < k1) (n_yr : k1 * bmax ≤ 1) (n_r : gb * P5 (k1 * bmax) ≤ r) (hbb : 0 < bb) :
    x * Real.exp (k1 * bb) ≤ r := by
  have hk : k1 * bb ≤ k1 * bmax := mul_le_mul_of_nonneg_left hbm n_k1.le
  have h2 := NumC.exp_le5 (mul_nonneg n_k1.le (hbb.le.trans hbm)) n_yr
  calc x * Real.exp (k1 * bb) ≤ gb * Real.exp (k1 * bmax) :=
        mul_le_mul h1 (Real.exp_le_exp.2 hk) (Real.exp_pos _).le n_gb0
    _ ≤ gb * P5 (k1 * bmax) := mul_le_mul_of_nonneg_left h2 n_gb0
    _ ≤ r := n_r

lemma c1_of {gb ρ0 ρ0m cb kc κ τ0 s1 m1c yE yC : ℝ} {mE mC : ℕ} (n_gb0 : 0 ≤ gb) (hρ0 : 0 ≤ ρ0)
    (hρ0m : ρ0 ≤ ρ0m) (n_cb0 : 0 ≤ cb) (hEp : Epsi τ0 s1 ≤ EpsiB τ0 s1 mE yE) (n_yC : 0 ≤ yC)
    (n_xC : yC + mC * 0.6931471808 ≤ kc * κ - kc ^ 2 / 2)
    (n_c1 : gb * EpsiB τ0 s1 mE yE + 2 * ρ0m * cb * ExpB mC yC ≤ m1c) :
    gb * Epsi τ0 s1 + 2 * ρ0 * cb * Real.exp (-(kc * κ) + kc ^ 2 / 2) ≤ m1c := by
  have hx := exp_neg_B (x := kc * κ - kc ^ 2 / 2) n_yC n_xC
  rw [show -(kc * κ - kc ^ 2 / 2) = -(kc * κ) + kc ^ 2 / 2 by ring] at hx
  refine le_trans ?_ n_c1
  have b1 := mul_le_mul_of_nonneg_left hEp n_gb0
  have b2 : 2 * ρ0 * cb * Real.exp (-(kc * κ) + kc ^ 2 / 2) ≤ 2 * ρ0m * cb * ExpB mC yC :=
    mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) n_cb0) hx (Real.exp_pos _).le
      (mul_nonneg (mul_nonneg (by norm_num) (hρ0.trans hρ0m)) n_cb0)
  linarith

lemma c2_of {gb ρ0 ρ0m cb kc κ τ0 s1 e2 Aρ m2c yS yC2 : ℝ} {mS mC2 : ℕ} (hρ0 : 0 ≤ ρ0)
    (hρ0m : ρ0 ≤ ρ0m) (n_cb0 : 0 ≤ cb) (n_e2 : 0 < e2) (hEs : EpsiSq τ0 s1 ≤ EpsiSqB τ0 s1 mS yS)
    (n_yC2 : 0 ≤ yC2) (n_xC2 : yC2 + mC2 * 0.6931471808 ≤ kc * κ - kc ^ 2 / 2 - kc ^ 2 * Aρ / 2)
    (n_c2 : (1 + e2) * (gb ^ 2 * EpsiSqB τ0 s1 mS yS) +
      (1 + 1 / e2) * (2 * ρ0m * cb * ExpB mC2 yC2) ^ 2 ≤ m2c ^ 2) :
    (1 + e2) * (gb ^ 2 * EpsiSq τ0 s1) + (1 + 1 / e2) *
      (2 * ρ0 * cb * Real.exp (-(kc * κ) + kc ^ 2 / 2 + kc ^ 2 * Aρ / 2)) ^ 2 ≤ m2c ^ 2 := by
  have hx := exp_neg_B (x := kc * κ - kc ^ 2 / 2 - kc ^ 2 * Aρ / 2) n_yC2 n_xC2
  rw [show -(kc * κ - kc ^ 2 / 2 - kc ^ 2 * Aρ / 2) = -(kc * κ) + kc ^ 2 / 2 + kc ^ 2 * Aρ / 2 by ring]
    at hx
  refine le_trans ?_ n_c2
  have b1 := mul_le_mul_of_nonneg_left hEs (sq_nonneg gb)
  have b0 : 0 ≤ 2 * ρ0 * cb * Real.exp (-(kc * κ) + kc ^ 2 / 2 + kc ^ 2 * Aρ / 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hρ0) n_cb0) (Real.exp_pos _).le
  have b2 : 2 * ρ0 * cb * Real.exp (-(kc * κ) + kc ^ 2 / 2 + kc ^ 2 * Aρ / 2) ≤
      2 * ρ0m * cb * ExpB mC2 yC2 :=
    mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) n_cb0) hx (Real.exp_pos _).le
      (mul_nonneg (mul_nonneg (by norm_num) (hρ0.trans hρ0m)) n_cb0)
  have b3 := pow_le_pow_left₀ b0 b2 2
  have e1p : 0 ≤ 1 + e2 := by linarith
  have e2p : 0 ≤ 1 + 1 / e2 := by positivity
  have c1 := mul_le_mul_of_nonneg_left b1 e1p
  have c2 := mul_le_mul_of_nonneg_left b3 e2p
  linarith

lemma m1r_of {q r cb k1 kK m1r yR : ℝ} {N mR : ℕ} (n_cb0 : 0 ≤ cb) (n_cb : cb < 1) (n_yR : 0 ≤ yR)
    (n_xR : yR + mR * 0.6931471808 ≤ k1 * kK - kK ^ 2 / 2)
    (n_m1r : q / (1 - q) + r ^ (N + 1) / (1 - r) + cb ^ 2 / (1 - cb) * ExpB mR yR ≤ m1r) :
    q / (1 - q) + r ^ (N + 1) / (1 - r) + cb ^ 2 / (1 - cb) * Real.exp (-(k1 * kK) + kK ^ 2 / 2) ≤
      m1r := by
  have hx := exp_neg_B (x := k1 * kK - kK ^ 2 / 2) n_yR n_xR
  rw [show -(k1 * kK - kK ^ 2 / 2) = -(k1 * kK) + kK ^ 2 / 2 by ring] at hx
  refine le_trans ?_ n_m1r
  have : 0 ≤ cb ^ 2 / (1 - cb) := div_nonneg (sq_nonneg _) (by linarith)
  linarith [mul_le_mul_of_nonneg_left hx this]

lemma m2r_of {q2 r cb k1 kK Aρ m2r yR2 : ℝ} {N mR2 : ℕ} (n_cb0 : 0 ≤ cb) (n_cb : cb < 1)
    (n_yR2 : 0 ≤ yR2) (n_xR2 : yR2 + mR2 * 0.6931471808 ≤ k1 * kK - kK ^ 2 * (1 + Aρ) / 2)
    (n_m2r : q2 / (1 - q2) + r ^ (N + 1) / (1 - r) + cb ^ 2 / (1 - cb) * ExpB mR2 yR2 ≤ m2r) :
    q2 / (1 - q2) + r ^ (N + 1) / (1 - r) + cb ^ 2 / (1 - cb) *
      Real.exp (-(k1 * kK) + kK ^ 2 * (1 + Aρ) / 2) ≤ m2r := by
  have hx := exp_neg_B (x := k1 * kK - kK ^ 2 * (1 + Aρ) / 2) n_yR2 n_xR2
  rw [show -(k1 * kK - kK ^ 2 * (1 + Aρ) / 2) = -(k1 * kK) + kK ^ 2 * (1 + Aρ) / 2 by ring] at hx
  refine le_trans ?_ n_m2r
  have : 0 ≤ cb ^ 2 / (1 - cb) := div_nonneg (sq_nonneg _) (by linarith)
  linarith [mul_le_mul_of_nonneg_left hx this]

lemma zc_of {z0 Aρ ccap bb bmax : ℝ} (hbb : 0 < bb) (hbm : bb ≤ bmax) (n_zc2 : bmax / 2 ≤ ccap)
    (n_zc : z0 ^ 2 * Aρ ≤ (ccap - bmax / 2) ^ 2) : z0 ^ 2 * Aρ ≤ (ccap - bb / 2) ^ 2 :=
  le_trans n_zc (pow_le_pow_left₀ (by linarith) (by linarith) 2)

end Moulin.Proof.Renyi.Ad.StepLP
