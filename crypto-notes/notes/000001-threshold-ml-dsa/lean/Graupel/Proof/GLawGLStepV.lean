import Graupel.Proof.GLawGLStepI
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace Mldsa.LawG.Lb.LStepP
open Mldsa.LawG.Ad

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J] {Y : Layout ι J}
variable {V Λ Ξ : Type} [Fintype Λ] [Fintype Ξ] (A : Tests Y V Λ Ξ) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1)
  (j : J) (a : V)
include h0 h1

lemma psi_test {Smax gb pm ps : ℝ} (hgb : 0 ≤ gb) (hps : 0 ≤ ps)
    (hpm : ∫ y, psi1 Smax (vtL A ρ j a) y ∂(gaussian ι) ≤ pm)
    (hps2 : ∫ y, psi1 Smax (vtL A ρ j a) y ^ 2 ∂(gaussian ι) ≤ ps ^ 2) :
    Test Y j (fun y => gb * psi1 Smax (vtL A ρ j a) y) (gb * pm) (gb * ps) where
  tame := (tame_psi1 Smax _).const_mul gb
  nonneg y := mul_nonneg hgb (le_max_right _ _)
  dep := dep_mul (dep_const _) (StepP.dep_psi1 (fun i hi => Upd.vt_supp A.base ρ j a hi) Smax)
  mean := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hpm hgb
  m2_nonneg := mul_nonneg hgb hps
  l2 := by
    have e : (fun y => (gb * psi1 Smax (vtL A ρ j a) y) ^ 2) = fun y => gb ^ 2 * psi1 Smax (vtL A ρ j a) y ^ 2 := by
      funext y; ring
    rw [e, integral_const_mul, mul_pow]
    exact mul_le_mul_of_nonneg_left hps2 (sq_nonneg _)

lemma clip_test {Smax gb ρ1 pm ps c1 kap bb bbm : ℝ} (hgb : 0 < gb) (hps : 0 < ps) (hρ1 : 0 < ρ1) (hc1 : 0 ≤ c1)
    (hbb : 0 < bb) (hbbm : bb ≤ bbm) (hkap : kap * bb ≤ Smax) (hv : ρ ^ 2 * normSq (vtL A ρ j a) ≤ bb ^ 2)
    (hpm : ∫ y, psi1 Smax (vtL A ρ j a) y ∂(gaussian ι) ≤ pm)
    (hps2 : ∫ y, psi1 Smax (vtL A ρ j a) y ^ 2 ∂(gaussian ι) ≤ ps ^ 2) :
    ∃ Φ, Test Y j Φ (gb * pm + 2 * ρ1 * gb * Real.exp (-(c1 * kap) + (c1 ^ 2 + c1 * bbm) / 2))
      (gb * ps + 2 * ρ1 * gb * Real.exp (-(c1 * kap) + (c1 ^ 2 + c1 * bbm) / 2 +
        (c1 + bbm) ^ 2 / (2 * ρ ^ 2))) ∧
      ∀ x, gb * smooth ρ (psi1 Smax (vtL A ρ j a)) x +
        (if Smax < A.theta ρ j a x then 2 * ρ1 * gb * Real.exp (A.theta ρ j a x) else 0) ≤ smooth ρ Φ x := by
  have tp := psi_test A h0 h1 j a hgb.le hps.le hpm hps2
  obtain ⟨te, xe⟩ := exp_test A.base h0 h1 j a (univ : Finset Unit)
    (fun _ => 2 * ρ1 * gb * Real.exp (-(c1 / bb * Smax))) (fun _ => c1 / bb + 1) (fun _ _ => by positivity)
  simp only [univ_unique, sum_singleton, base_vt] at te
  have hl : 0 ≤ c1 / bb := by positivity
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have hq0 : 0 ≤ normSq (vtL A ρ j a) := by unfold normSq; positivity
  have e1 : Real.exp (-(c1 / bb * Smax)) * Real.exp ((c1 / bb + 1) * (c1 / bb + 1 - 1) * (ρ ^ 2 * normSq (vtL A ρ j a)) / 2) ≤
      Real.exp (-(c1 * kap) + (c1 ^ 2 + c1 * bbm) / 2) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have k1 : c1 * kap ≤ c1 / bb * Smax := by rw [div_mul_eq_mul_div, le_div_iff₀ hbb]; nlinarith
    have k2 : (c1 / bb + 1) * (c1 / bb + 1 - 1) * (ρ ^ 2 * normSq (vtL A ρ j a)) / 2 ≤ (c1 ^ 2 + c1 * bbm) / 2 := by
      have : (c1 / bb + 1) * (c1 / bb + 1 - 1) * bb ^ 2 = c1 ^ 2 + c1 * bb := by field_simp; try ring
      have k3 : 0 ≤ (c1 / bb + 1) * (c1 / bb + 1 - 1) := by ring_nf; positivity
      nlinarith [mul_le_mul_of_nonneg_left hv k3]
    linarith
  have e2 : Real.exp ((c1 / bb + 1) ^ 2 * normSq (vtL A ρ j a) / 2) ≤ Real.exp ((c1 + bbm) ^ 2 / (2 * ρ ^ 2)) := by
    refine Real.exp_le_exp.2 ?_
    have hq : normSq (vtL A ρ j a) ≤ bb ^ 2 / ρ ^ 2 := by rw [le_div_iff₀ hρ2]; linarith
    have e : (c1 / bb + 1) ^ 2 * (bb ^ 2 / ρ ^ 2) / 2 = (c1 + bb) ^ 2 / (2 * ρ ^ 2) := by field_simp; try ring
    have k : (c1 + bb) ^ 2 / (2 * ρ ^ 2) ≤ (c1 + bbm) ^ 2 / (2 * ρ ^ 2) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) 2) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hq (sq_nonneg (c1 / bb + 1))]
  have pe : 0 < 2 * ρ1 * gb * Real.exp (-(c1 / bb * Smax)) *
      Real.exp ((c1 / bb + 1) * (c1 / bb + 1 - 1) * (ρ ^ 2 * normSq (vtL A ρ j a)) / 2) *
      Real.exp ((c1 / bb + 1) ^ 2 * normSq (vtL A ρ j a) / 2) := by positivity
  refine ⟨_, test_mono (test_add tp te (by positivity) pe) ?_ ?_, fun x => ?_⟩
  · have := mul_le_mul_of_nonneg_left e1 (by positivity : (0:ℝ) ≤ 2 * ρ1 * gb)
    nlinarith
  · have k : Real.exp (-(c1 / bb * Smax)) *
        Real.exp ((c1 / bb + 1) * (c1 / bb + 1 - 1) * (ρ ^ 2 * normSq (vtL A ρ j a)) / 2) *
        Real.exp ((c1 / bb + 1) ^ 2 * normSq (vtL A ρ j a) / 2) ≤
        Real.exp (-(c1 * kap) + (c1 ^ 2 + c1 * bbm) / 2 + (c1 + bbm) ^ 2 / (2 * ρ ^ 2)) := by
      rw [Real.exp_add (-(c1 * kap) + (c1 ^ 2 + c1 * bbm) / 2)]
      exact mul_le_mul e1 e2 (Real.exp_pos _).le (Real.exp_pos _).le
    have := mul_le_mul_of_nonneg_left k (by positivity : (0:ℝ) ≤ 2 * ρ1 * gb)
    nlinarith
  · have tpT := tp.tame
    rw [sm_add tpT te.tame, sm_const_mul]
    have ex := xe x
    simp only [univ_unique, sum_singleton, base_S, base_vt] at ex
    rw [← ex]
    refine add_le_add le_rfl ?_
    split
    · rename_i h
      have k : Real.exp (A.theta ρ j a x) ≤ Real.exp (-(c1 / bb * Smax)) * Real.exp ((c1 / bb + 1) * A.theta ρ j a x) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        nlinarith [mul_le_mul_of_nonneg_left h.le hl]
      have := mul_le_mul_of_nonneg_left k (by positivity : (0:ℝ) ≤ 2 * ρ1 * gb)
      linarith
    · positivity

end Mldsa.LawG.Lb.LStepP
