import Graupel.Lopsided.Proof.Close
import Graupel.Proof.GLawGLS2X
import Graupel.Proof.GLawGLStepCom
import Graupel.Lopsided.Proof.StepNum
import Graupel.Proof.Rejection.AdStepNumH
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace Graupel.Lopsided.Step
open Mldsa.LawG
open Mldsa.LawG.Ad
open Mldsa.LawG.Lb Mldsa.LawG.Lb.LStepP Mldsa.LawG.Ad.StepP Mldsa.LawG.Ad.StepP.NumC

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J] {Y : Layout ι J}
variable {V Λ Ξ : Type} [Fintype Λ] [Fintype Ξ]

noncomputable def cV : StepC := ⟨74137 / 2 ^ 25, 1669 / 1000, 501543 / 500000, 87 / 2 ^ 38, 43 / 2 ^ 37, 25 / 2 ^ 77, 91 / 2 ^ 46,
  59 / 2 ^ 88, 63 / 2 ^ 84, 39 / 2 ^ 210, 141 / 2 ^ 109⟩

theorem stepLe : VC.StepLe Close.bounds cV := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [cV, Close.bounds] <;> norm_num

lemma n_r : (6252 / 10000 : ℝ) * Real.exp (7 / 25) < 1 := by
  have := exp_le5 (x := 7 / 25) (by norm_num) (by norm_num)
  nlinarith [this]

lemma n_epsi : Epsi (1139 / 125) (4701 / 100000) ≤ 159 / 2 ^ 79 := by
  unfold Epsi
  have hE : Real.exp (1139 / 125 * (4701 / 100000) / 2 - (1139 / 125) ^ 2 / 2 - (4701 / 100000) ^ 2 / 8) ≤
      1 / (2 ^ 59 * (1 + 2023 / 5000 + (2023 / 5000) ^ 2 / 2 + (2023 / 5000) ^ 3 / 6)) := by
    have := exp_neg_le (x := -(1139 / 125 * (4701 / 100000) / 2 - (1139 / 125) ^ 2 / 2 - (4701 / 100000) ^ 2 / 8)) (y := 2023 / 5000) 59
      (by norm_num) (by norm_num)
    rwa [neg_neg] at this
  have hA : (0 : ℝ) ≤ (4701 / 100000) / ((1139 / 125) ^ 2 - (4701 / 100000) ^ 2 / 4) := by norm_num
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_right inv_sqrt_two_pi_le hA) hE (Real.exp_pos _).le
    (by norm_num)) ?_
  norm_num

lemma n_epsiSq : EpsiSq (1139 / 125) (4701 / 100000) ≤ (145 / 2 ^ 46) ^ 2 := by
  unfold EpsiSq
  have hE : Real.exp (3 * (1139 / 125) * (4701 / 100000) / 2 - (1139 / 125) ^ 2 / 2 - (4701 / 100000) ^ 2 / 8) ≤
      1 / (2 ^ 58 * (1 + 3347 / 5000 + (3347 / 5000) ^ 2 / 2 + (3347 / 5000) ^ 3 / 6)) := by
    have := exp_neg_le (x := -(3 * (1139 / 125) * (4701 / 100000) / 2 - (1139 / 125) ^ 2 / 2 - (4701 / 100000) ^ 2 / 8)) (y := 3347 / 5000) 58
      (by norm_num) (by norm_num)
    rwa [neg_neg] at this
  have hA : (0 : ℝ) ≤ (4701 / 100000) ^ 2 / (1139 / 125 * (1139 / 125 - (4701 / 100000) / 2) * (1139 / 125 - 3 * (4701 / 100000) / 2)) := by norm_num
  have hI := inv_sqrt_two_pi_le
  have hI0 : (0 : ℝ) ≤ (√(2 * Real.pi))⁻¹ := by positivity
  calc 2 * (√(2 * Real.pi))⁻¹ * ((4701 / 100000) ^ 2 / (1139 / 125 * (1139 / 125 - (4701 / 100000) / 2) * (1139 / 125 - 3 * (4701 / 100000) / 2))) *
        Real.exp (3 * (1139 / 125) * (4701 / 100000) / 2 - (1139 / 125) ^ 2 / 2 - (4701 / 100000) ^ 2 / 8) ≤
      2 * (39895 / 100000) * ((4701 / 100000) ^ 2 / (1139 / 125 * (1139 / 125 - (4701 / 100000) / 2) * (1139 / 125 - 3 * (4701 / 100000) / 2))) *
        (1 / (2 ^ 58 * (1 + 3347 / 5000 + (3347 / 5000) ^ 2 / 2 + (3347 / 5000) ^ 3 / 6))) := by gcongr
    _ ≤ _ := by norm_num

lemma n_pt : Pt (16707 / 1000) ≤ 39895 / 100000 * (1 / (16707 / 1000)) *
    (1 / (2 ^ 201 * (1 + 2393 / 10000 + (2393 / 10000) ^ 2 / 2 + (2393 / 10000) ^ 3 / 6))) := by
  unfold Pt
  have hE : Real.exp (-(16707 / 1000) ^ 2 / 2) ≤ 1 / (2 ^ 201 * (1 + 2393 / 10000 + (2393 / 10000) ^ 2 / 2 + (2393 / 10000) ^ 3 / 6)) := by
    have := exp_neg_le (x := (16707 / 1000) ^ 2 / 2) (y := 2393 / 10000) 201 (by norm_num) (by norm_num)
    rw [neg_div]; exact this
  exact mul_le_mul (mul_le_mul_of_nonneg_right inv_sqrt_two_pi_le (by norm_num)) hE (Real.exp_pos _).le (by norm_num)

lemma n_m1t : 4 * Pt (16707 / 1000) ≤ 39 / 2 ^ 210 := by
  refine le_trans (mul_le_mul_of_nonneg_left n_pt (by norm_num)) ?_
  norm_num

lemma n_m2t : √(8 * Pt (16707 / 1000)) ≤ 141 / 2 ^ 109 := by
  rw [show (141 / 2 ^ 109 : ℝ) = √((141 / 2 ^ 109) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
  refine Real.sqrt_le_sqrt ?_
  refine le_trans (mul_le_mul_of_nonneg_left n_pt (by norm_num)) ?_
  norm_num

lemma n_clip1 : (6252 / 10000 : ℝ) * (159 / 2 ^ 79) + 2 * (23 / 2 ^ 41) * (6252 / 10000) *
    Real.exp (-(23 / 5 * (183 / 20)) + ((23 / 5) ^ 2 + 23 / 5 * (4681 / 100000)) / 2) ≤ 25 / 2 ^ 77 := by
  have hE : Real.exp (-(23 / 5 * (183 / 20)) + ((23 / 5) ^ 2 + 23 / 5 * (4681 / 100000)) / 2) ≤
      1 / (2 ^ 45 * (1 + 0 + 0 ^ 2 / 2 + 0 ^ 3 / 6)) := by
    have := exp_neg_le (x := 23 / 5 * (183 / 20) - ((23 / 5) ^ 2 + 23 / 5 * (4681 / 100000)) / 2) (y := 0) 45
      (by norm_num) (by norm_num)
    rw [neg_sub] at this
    convert this using 2; ring
  have h2 := mul_le_mul_of_nonneg_left hE (by norm_num : (0:ℝ) ≤ 2 * (23 / 2 ^ 41) * (6252 / 10000))
  refine le_trans (add_le_add (le_refl _) h2) ?_
  norm_num

lemma n_clip2 : (6252 / 10000 : ℝ) * (145 / 2 ^ 46) + 2 * (23 / 2 ^ 41) * (6252 / 10000) *
    Real.exp (-(23 / 5 * (183 / 20)) + ((23 / 5) ^ 2 + 23 / 5 * (4681 / 100000)) / 2 +
      (23 / 5 + 4681 / 100000) ^ 2 / (2 * (120 / 121))) ≤ 91 / 2 ^ 46 := by
  have hE : Real.exp (-(23 / 5 * (183 / 20)) + ((23 / 5) ^ 2 + 23 / 5 * (4681 / 100000)) / 2 +
      (23 / 5 + 4681 / 100000) ^ 2 / (2 * (120 / 121))) ≤ 1 / (2 ^ 29 * (1 + 0 + 0 ^ 2 / 2 + 0 ^ 3 / 6)) := by
    have := exp_neg_le (x := 23 / 5 * (183 / 20) - ((23 / 5) ^ 2 + 23 / 5 * (4681 / 100000)) / 2 -
      (23 / 5 + 4681 / 100000) ^ 2 / (2 * (120 / 121))) (y := 0) 29 (by norm_num) (by norm_num)
    convert this using 2; ring
  have h2 := mul_le_mul_of_nonneg_left hE (by norm_num : (0:ℝ) ≤ 2 * (23 / 2 ^ 41) * (6252 / 10000))
  refine le_trans (add_le_add (le_refl _) h2) ?_
  norm_num

set_option maxRecDepth 100000
theorem rm1v : RM1v (6252 / 10000) (9602 / 10000) (1 / 2 ^ 33) (3 / 2 ^ 47) (7 / 2 ^ 40) (23 / 2 ^ 41) (1 / 2 ^ 50) 256 (3 / 20) (7 / 25) 80
    (23 / 5) (183 / 20) (4681 / 100000) (120 / 121) ((4681 / 100000) ^ 2) ((4681 / 100000) ^ 2 * (121 / 120)) 71 ≤ 59 / 2 ^ 88 := by
  have := rm1_of (6252 / 10000) (9602 / 10000) (1 / 2 ^ 33) (3 / 2 ^ 47) (7 / 2 ^ 40) (23 / 2 ^ 41) (1 / 2 ^ 50) (3 / 20) (7 / 25) (4681 / 100000) 80
    (59 / 2 ^ 88) (by decide +kernel) (by decide +kernel)
  convert this using 2 <;> push_cast <;> rfl

theorem rm2v : RM2v (6252 / 10000) (9602 / 10000) (1 / 2 ^ 33) (3 / 2 ^ 47) (7 / 2 ^ 40) (23 / 2 ^ 41) (1 / 2 ^ 50) 256 (3 / 20) (7 / 25) 80 16
    (23 / 5) (183 / 20) (4681 / 100000) (120 / 121) ((4681 / 100000) ^ 2) ((4681 / 100000) ^ 2 * (121 / 120)) 71 ≤ 63 / 2 ^ 84 := by
  have := rm2_of (6252 / 10000) (9602 / 10000) (1 / 2 ^ 33) (3 / 2 ^ 47) (7 / 2 ^ 40) (23 / 2 ^ 41) (1 / 2 ^ 50) (3 / 20) (7 / 25) (4681 / 100000) 80
    (63 / 2 ^ 84) (by decide +kernel) (by decide +kernel)
  convert this using 2 <;> push_cast <;> rfl

set_option maxHeartbeats 4000000 in
theorem dominated {S : Source Ξ ι} {A : Tests Y V Λ Ξ} {zt : J → V → Λ → (ι → ℝ) → ℝ}
    {ρ bb Smax ρ0 η ρ1 zs zh res : ℝ}
    (hG : FairWithin S ρ bb Smax (84 / 5 * bb) (6252 / 10000) (9602 / 10000) ρ0 η ρ1 zs zh res A zt)
    (h0 : 0 < ρ) (hρ : ρ ^ 2 = 120 / 121) (hbb : 0 < bb) (hbbm : bb ≤ 4681 / 100000) (hS : 183 / 20 * bb ≤ Smax)
    (hρ0 : ρ0 ≤ 3 / 2 ^ 47) (hη : η ≤ 7 / 2 ^ 40) (hρ1 : ρ1 ≤ 23 / 2 ^ 41) (hzs : zs ≤ 1 / 2 ^ 33)
    (hzh : zh ≤ 1 / 2 ^ 50) (hres0 : 0 ≤ res) (hres : res ≤ 55 / 2 ^ 47) :
    Dom S ρ (84 / 5 * bb) (6252 / 10000) (139 / 2 ^ 39) (199 / 2 ^ 80) (253 / 2 ^ 89) A (WT ρ Smax (6252 / 10000) A zt)
      (eLT S ρ Smax (84 / 5 * bb) (23 / 2 ^ 41) A) (eRT S ρ Smax (84 / 5 * bb) (23 / 2 ^ 41) A zt) cV := by
  have hG' := FairWithin.mono hG le_rfl le_rfl hρ0 hη hρ1 hzs hzh hres hres0
  have h1 : ρ < 1 := by nlinarith
  have hΓ : ∀ j a l, A.g j a l * bb / (1 - A.g j a l) ≤ 781 / 10000 := by
    intro j a l
    have hg0 := hG'.g_pos j a l
    have hgl : A.g j a l ≤ 6252 / 10000 := hG'.g_le j a l
    exact (gam_iv hg0 hgl (by norm_num) hbb.le hbbm).trans (by norm_num)
  refine dom_inst2 cV (η1' := 23 / 2 ^ 41) (η1 := 139 / 2 ^ 39) (m0 := 199 / 2 ^ 80) (v0 := 253 / 2 ^ 89) (bbm := 4681 / 100000) (κ := 183 / 20) (ccap := 84 / 5) (z0 := 16707 / 1000)
    (τ0 := 1139 / 125) (s1 := 4701 / 100000) (pm := 159 / 2 ^ 79) (ps := 145 / 2 ^ 46) (Γ := 781 / 10000) (w1 := 200617 / 200000)
    (lw := 1 / 2 ^ 20) (lp := 32) (lv := 1 / 2 ^ 20) (e := 1 / 2 ^ 20) (θ := 256) (ε := 3 / 20) (t1 := 7 / 25) (Kx := 80)
    (t := 16) (c3 := 23 / 5) (c1 := 23 / 5) (sb := (4681 / 100000) ^ 2) (qb := (4681 / 100000) ^ 2 * (121 / 120)) (N := 71)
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

end Graupel.Lopsided.Step
