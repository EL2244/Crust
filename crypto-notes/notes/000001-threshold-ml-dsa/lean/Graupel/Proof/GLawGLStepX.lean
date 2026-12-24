import Graupel.Proof.GLawGLStepH
import Graupel.Proof.Rejection.AdStepT
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace Mldsa.LawG.Lb
open Mldsa.LawG.Ad Mldsa.LawG.Lb.LStepP Mldsa.LawG.Ad.StepP

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J] {Y : Layout ι J}
variable {V Λ Ξ : Type} [Fintype Λ] [Fintype Ξ]

lemma vtL_sq {j a} {A : Tests Y V Λ Ξ} {ρ bb : ℝ} (h0 : 0 < ρ) (hv : normSq (A.v j a) ≤ bb ^ 2 * ρ ^ 2) :
    ρ ^ 2 * normSq (vtL A ρ j a) ≤ bb ^ 2 := by
  have e : normSq (vtL A ρ j a) = normSq (A.v j a) / ρ ^ 4 := by
    unfold vtL; rw [Clip.sq_smul]; field_simp
  rw [e]
  have : ρ ^ 2 * (normSq (A.v j a) / ρ ^ 4) = normSq (A.v j a) / ρ ^ 2 := by field_simp
  rw [this, div_le_iff₀ (by positivity)]
  exact hv

lemma W1_bound {U : Type} {A : Acts Y U} {ρ Smax gb cb bb κ Aρ : ℝ} {j : J} {b : U}
    (h : Att A ρ Smax gb cb bb κ Aρ j b) {e β Γ ps w1 : ℝ} (he : 0 < e) (hβ : Aρ * bb ^ 2 ≤ β) (hβ1 : β < 1)
    (hΓ : A.g j b * bb / (1 - A.g j b) ≤ Γ) (hps : ∫ y, psi1 Smax (A.vt ρ j b) y ^ 2 ∂(gaussian ι) ≤ ps ^ 2)
    (hw : (1 + e) * (1 + Aρ * Γ ^ 2 / (1 - β)) + (1 + 1 / e) * ((gb / (1 - gb)) ^ 2 * ps ^ 2) ≤ w1 ^ 2) :
    ∫ y, W1 ρ Smax gb A j b y ^ 2 ∂(gaussian ι) ≤ w1 ^ 2 := by
  have k1 := h.W_l2 he
  have k2 := h.W0_le hβ hβ1 hΓ
  have k3 := h.P_l2
  have k5 := mul_le_mul_of_nonneg_left hps (sq_nonneg (gb / (1 - gb)))
  have k6 := mul_le_mul_of_nonneg_left (add_le_add_left k2 1) (by linarith : (0:ℝ) ≤ 1 + e)
  have k7 := mul_le_mul_of_nonneg_left (k3.trans k5) (by positivity : (0:ℝ) ≤ 1 + 1 / e)
  linarith

end Mldsa.LawG.Lb
