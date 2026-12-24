import Graupel.Proof.GCloseData
import Graupel.Proof.GLawGLS2X
import Graupel.Proof.GLawGLStepCom
import Graupel.Proof.GStepNum
import Graupel.Proof.Rejection.AdStepNumH
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace Mldsa.LawG.At120.Step
open Mldsa.LawG.Ad
open Mldsa.LawG.Lb Mldsa.LawG.Lb.LStepP Mldsa.LawG.Ad.StepP Mldsa.LawG.Ad.StepP.NumC

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J] {Y : Layout ι J}
variable {V Λ Ξ : Type} [Fintype Λ] [Fintype Ξ]

noncomputable def cV : StepC := ⟨63259 / 2 ^ 24, 1313 / 1000, 50163 / 50000, 21 / 2 ^ 35, 37 / 2 ^ 36, 139 / 2 ^ 72, 179 / 2 ^ 43,
  227 / 2 ^ 85, 83 / 2 ^ 61, 89 / 2 ^ 211, 151 / 2 ^ 109⟩

theorem stepLe : VC.StepLe Close.bounds cV := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [cV, Close.bounds] <;> norm_num

lemma n_r : (5675 / 10000 : ℝ) * Real.exp (7 / 25) < 1 := by
  have := exp_le5 (x := 7 / 25) (by norm_num) (by norm_num)
  nlinarith [this]

lemma n_epsi : Epsi (2141 / 250) (6141 / 100000) ≤ 61 / 2 ^ 70 := by
  unfold Epsi
  have hE : Real.exp (2141 / 250 * (6141 / 100000) / 2 - (2141 / 250) ^ 2 / 2 - (6141 / 100000) ^ 2 / 8) ≤
      1 / (2 ^ 52 * (1 + 3649 / 10000 + (3649 / 10000) ^ 2 / 2 + (3649 / 10000) ^ 3 / 6)) := by
    have := exp_neg_le (x := -(2141 / 250 * (6141 / 100000) / 2 - (2141 / 250) ^ 2 / 2 - (6141 / 100000) ^ 2 / 8)) (y := 3649 / 10000) 52
      (by norm_num) (by norm_num)
    rwa [neg_neg] at this
  have hA : (0 : ℝ) ≤ (6141 / 100000) / ((2141 / 250) ^ 2 - (6141 / 100000) ^ 2 / 4) := by norm_num
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_right inv_sqrt_two_pi_le hA) hE (Real.exp_pos _).le
    (by norm_num)) ?_
  norm_num

lemma n_epsiSq : EpsiSq (2141 / 250) (6141 / 100000) ≤ (157 / 2 ^ 42) ^ 2 := by
  unfold EpsiSq
  have hE : Real.exp (3 * (2141 / 250) * (6141 / 100000) / 2 - (2141 / 250) ^ 2 / 2 - (6141 / 100000) ^ 2 / 8) ≤
      1 / (2 ^ 51 * (1 + 5321 / 10000 + (5321 / 10000) ^ 2 / 2 + (5321 / 10000) ^ 3 / 6)) := by
    have := exp_neg_le (x := -(3 * (2141 / 250) * (6141 / 100000) / 2 - (2141 / 250) ^ 2 / 2 - (6141 / 100000) ^ 2 / 8)) (y := 5321 / 10000) 51
      (by norm_num) (by norm_num)
    rwa [neg_neg] at this
  have hA : (0 : ℝ) ≤ (6141 / 100000) ^ 2 / (2141 / 250 * (2141 / 250 - (6141 / 100000) / 2) * (2141 / 250 - 3 * (6141 / 100000) / 2)) := by norm_num
  have hI := inv_sqrt_two_pi_le
  have hI0 : (0 : ℝ) ≤ (√(2 * Real.pi))⁻¹ := by positivity
  calc 2 * (√(2 * Real.pi))⁻¹ * ((6141 / 100000) ^ 2 / (2141 / 250 * (2141 / 250 - (6141 / 100000) / 2) * (2141 / 250 - 3 * (6141 / 100000) / 2))) *
        Real.exp (3 * (2141 / 250) * (6141 / 100000) / 2 - (2141 / 250) ^ 2 / 2 - (6141 / 100000) ^ 2 / 8) ≤
      2 * (39895 / 100000) * ((6141 / 100000) ^ 2 / (2141 / 250 * (2141 / 250 - (6141 / 100000) / 2) * (2141 / 250 - 3 * (6141 / 100000) / 2))) *
        (1 / (2 ^ 51 * (1 + 5321 / 10000 + (5321 / 10000) ^ 2 / 2 + (5321 / 10000) ^ 3 / 6))) := by gcongr
    _ ≤ _ := by norm_num

lemma n_pt : Pt (16699 / 1000) ≤ 39895 / 100000 * (1 / (16699 / 1000)) *
    (1 / (2 ^ 201 * (1 + 1057 / 10000 + (1057 / 10000) ^ 2 / 2 + (1057 / 10000) ^ 3 / 6))) := by
  unfold Pt
  have hE : Real.exp (-(16699 / 1000) ^ 2 / 2) ≤ 1 / (2 ^ 201 * (1 + 1057 / 10000 + (1057 / 10000) ^ 2 / 2 + (1057 / 10000) ^ 3 / 6)) := by
    have := exp_neg_le (x := (16699 / 1000) ^ 2 / 2) (y := 1057 / 10000) 201 (by norm_num) (by norm_num)
    rw [neg_div]; exact this
  exact mul_le_mul (mul_le_mul_of_nonneg_right inv_sqrt_two_pi_le (by norm_num)) hE (Real.exp_pos _).le (by norm_num)

lemma n_m1t : 4 * Pt (16699 / 1000) ≤ 89 / 2 ^ 211 := by
  refine le_trans (mul_le_mul_of_nonneg_left n_pt (by norm_num)) ?_
  norm_num

lemma n_m2t : √(8 * Pt (16699 / 1000)) ≤ 151 / 2 ^ 109 := by
  rw [show (151 / 2 ^ 109 : ℝ) = √((151 / 2 ^ 109) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
  refine Real.sqrt_le_sqrt ?_
  refine le_trans (mul_le_mul_of_nonneg_left n_pt (by norm_num)) ?_
  norm_num

lemma n_clip1 : (5675 / 10000 : ℝ) * (61 / 2 ^ 70) + 2 * (33 / 2 ^ 38) * (5675 / 10000) *
    Real.exp (-(23 / 5 * (43 / 5)) + ((23 / 5) ^ 2 + 23 / 5 * (6115 / 100000)) / 2) ≤ 139 / 2 ^ 72 := by
  have hE : Real.exp (-(23 / 5 * (43 / 5)) + ((23 / 5) ^ 2 + 23 / 5 * (6115 / 100000)) / 2) ≤
      1 / (2 ^ 41 * (1 + 0 + 0 ^ 2 / 2 + 0 ^ 3 / 6)) := by
    have := exp_neg_le (x := 23 / 5 * (43 / 5) - ((23 / 5) ^ 2 + 23 / 5 * (6115 / 100000)) / 2) (y := 0) 41
      (by norm_num) (by norm_num)
    rw [neg_sub] at this
    convert this using 2; ring
  have h2 := mul_le_mul_of_nonneg_left hE (by norm_num : (0:ℝ) ≤ 2 * (33 / 2 ^ 38) * (5675 / 10000))
  refine le_trans (add_le_add (le_refl _) h2) ?_
  norm_num

lemma n_clip2 : (5675 / 10000 : ℝ) * (157 / 2 ^ 42) + 2 * (33 / 2 ^ 38) * (5675 / 10000) *
    Real.exp (-(23 / 5 * (43 / 5)) + ((23 / 5) ^ 2 + 23 / 5 * (6115 / 100000)) / 2 +
      (23 / 5 + 6115 / 100000) ^ 2 / (2 * (120 / 121))) ≤ 179 / 2 ^ 43 := by
  have hE : Real.exp (-(23 / 5 * (43 / 5)) + ((23 / 5) ^ 2 + 23 / 5 * (6115 / 100000)) / 2 +
      (23 / 5 + 6115 / 100000) ^ 2 / (2 * (120 / 121))) ≤ 1 / (2 ^ 25 * (1 + 0 + 0 ^ 2 / 2 + 0 ^ 3 / 6)) := by
    have := exp_neg_le (x := 23 / 5 * (43 / 5) - ((23 / 5) ^ 2 + 23 / 5 * (6115 / 100000)) / 2 -
      (23 / 5 + 6115 / 100000) ^ 2 / (2 * (120 / 121))) (y := 0) 25 (by norm_num) (by norm_num)
    convert this using 2; ring
  have h2 := mul_le_mul_of_nonneg_left hE (by norm_num : (0:ℝ) ≤ 2 * (33 / 2 ^ 38) * (5675 / 10000))
  refine le_trans (add_le_add (le_refl _) h2) ?_
  norm_num

set_option maxRecDepth 100000
theorem rm1v : RM1v (5675 / 10000) (9602 / 10000) (1 / 2 ^ 32) (3 / 2 ^ 45) (17 / 2 ^ 39) (33 / 2 ^ 38) (1 / 2 ^ 50) 256 (3 / 20) (7 / 25) 80
    (23 / 5) (43 / 5) (6115 / 100000) (120 / 121) ((6115 / 100000) ^ 2) ((6115 / 100000) ^ 2 * (121 / 120)) 71 ≤ 227 / 2 ^ 85 := by
  have := rm1_of (5675 / 10000) (9602 / 10000) (1 / 2 ^ 32) (3 / 2 ^ 45) (17 / 2 ^ 39) (33 / 2 ^ 38) (1 / 2 ^ 50) (3 / 20) (7 / 25) (6115 / 100000) 80
    (227 / 2 ^ 85) (by decide +kernel) (by decide +kernel)
  convert this using 2 <;> push_cast <;> rfl

theorem rm2v : RM2v (5675 / 10000) (9602 / 10000) (1 / 2 ^ 32) (3 / 2 ^ 45) (17 / 2 ^ 39) (33 / 2 ^ 38) (1 / 2 ^ 50) 256 (3 / 20) (7 / 25) 80 16
    (23 / 5) (43 / 5) (6115 / 100000) (120 / 121) ((6115 / 100000) ^ 2) ((6115 / 100000) ^ 2 * (121 / 120)) 71 ≤ 83 / 2 ^ 61 := by
  have := rm2_of (5675 / 10000) (9602 / 10000) (1 / 2 ^ 32) (3 / 2 ^ 45) (17 / 2 ^ 39) (33 / 2 ^ 38) (1 / 2 ^ 50) (3 / 20) (7 / 25) (6115 / 100000) 80
    (83 / 2 ^ 61) (by decide +kernel) (by decide +kernel)
  convert this using 2 <;> push_cast <;> rfl

set_option maxHeartbeats 4000000 in
theorem dominated {S : Source Ξ ι} {A : Tests Y V Λ Ξ} {zt : J → V → Λ → (ι → ℝ) → ℝ}
    {ρ bb Smax ρ0 η ρ1 zs zh res : ℝ}
    (hG : FairWithin S ρ bb Smax (84 / 5 * bb) (5675 / 10000) (9602 / 10000) ρ0 η ρ1 zs zh res A zt)
    (h0 : 0 < ρ) (hρ : ρ ^ 2 = 120 / 121) (hbb : 0 < bb) (hbbm : bb ≤ 6115 / 100000) (hS : 43 / 5 * bb ≤ Smax)
    (hρ0 : ρ0 ≤ 3 / 2 ^ 45) (hη : η ≤ 17 / 2 ^ 39) (hρ1 : ρ1 ≤ 33 / 2 ^ 38) (hzs : zs ≤ 1 / 2 ^ 32)
    (hzh : zh ≤ 1 / 2 ^ 50) (hres0 : 0 ≤ res) (hres : res ≤ 1 / 2 ^ 41) :
    Dom S ρ (84 / 5 * bb) (5675 / 10000) (25 / 2 ^ 33) (139 / 2 ^ 72) (37 / 2 ^ 86) A (WT ρ Smax (5675 / 10000) A zt)
      (eLT S ρ Smax (84 / 5 * bb) (33 / 2 ^ 38) A) (eRT S ρ Smax (84 / 5 * bb) (33 / 2 ^ 38) A zt) cV := by
  have hG' := FairWithin.mono hG le_rfl le_rfl hρ0 hη hρ1 hzs hzh hres hres0
  have h1 : ρ < 1 := by nlinarith
  have hΓ : ∀ j a l, A.g j a l * bb / (1 - A.g j a l) ≤ 803 / 10000 := by
    intro j a l
    have hg0 := hG'.g_pos j a l
    have hgl : A.g j a l ≤ 5675 / 10000 := hG'.g_le j a l
    exact (gam_iv hg0 hgl (by norm_num) hbb.le hbbm).trans (by norm_num)
  refine dom_inst2 cV (η1' := 33 / 2 ^ 38) (η1 := 25 / 2 ^ 33) (m0 := 139 / 2 ^ 72) (v0 := 37 / 2 ^ 86) (bbm := 6115 / 100000) (κ := 43 / 5) (ccap := 84 / 5) (z0 := 16699 / 1000)
    (τ0 := 2141 / 250) (s1 := 6141 / 100000) (pm := 61 / 2 ^ 70) (ps := 157 / 2 ^ 42) (Γ := 803 / 10000) (w1 := 1003259 / 1000000)
    (lw := 1 / 2 ^ 20) (lp := 32) (lv := 1 / 2 ^ 20) (e := 1 / 2 ^ 20) (θ := 256) (ε := 3 / 20) (t1 := 7 / 25) (Kx := 80)
    (t := 16) (c3 := 23 / 5) (c1 := 23 / 5) (sb := (6115 / 100000) ^ 2) (qb := (6115 / 100000) ^ 2 * (121 / 120)) (N := 71)
    hG' h0 h1 hbb hbbm (by norm_num) hS (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hΓ (by norm_num) (by rw [hρ]; norm_num) (by rw [hρ]; norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by rw [hρ]; norm_num) (by rw [hρ]; norm_num)
    n_epsi n_epsiSq (by norm_num)
    (by norm_num) (by rw [hρ]; norm_num) (by norm_num)
    (by rw [hρ]; simp [cV]; norm_num) (by simp [cV]; norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp [cV]; norm_num) (by simp [cV]; norm_num) (by simp [cV]; norm_num) (by norm_num) (by norm_num)
    (by norm_num)
    (n_clip1.trans (le_of_eq (by simp [cV])))
    (by rw [hρ]; exact n_clip2.trans (le_of_eq (by simp [cV])))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n_r (by norm_num)
    le_rfl (by rw [hρ]; norm_num)
    (by rw [hρ]; simpa [cV] using rm1v)
    (by rw [hρ]; simpa [cV] using rm2v)
    (by simpa [cV] using n_m1t) (by simpa [cV] using n_m2t)

end Mldsa.LawG.At120.Step
