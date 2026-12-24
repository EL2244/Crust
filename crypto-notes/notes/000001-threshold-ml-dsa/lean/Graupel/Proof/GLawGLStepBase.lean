import Graupel.Proof.Rejection.AdTame
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace Mldsa.LawG.Lb.LStepP
open Mldsa.LawG.Ad

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma int_aff {G : (ι → ℝ) → ℝ} (hG : Tame G) (x : ι → ℝ) (c : ℝ) :
    Integrable (fun z => G (x + c • z)) (gaussian ι) := by
  obtain ⟨C, K, hC, hK, b⟩ := hG.bound
  have hm : Measurable fun z : ι → ℝ => G (x + c • z) :=
    hG.meas.comp (measurable_const.add (measurable_id.const_smul c))
  refine Integrable.mono' (((TameP.integrable_expl1 (ι := ι) (K * |c|)).const_mul
    (C * Real.exp (K * TameP.l1 x)))) hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs]
  refine (b _).trans ?_
  have h1 : TameP.l1 (x + c • z) ≤ TameP.l1 x + |c| * TameP.l1 z :=
    (TameP.l1_add_le _ _).trans (by rw [TameP.l1_smul])
  have h2 : Real.exp (K * TameP.l1 (x + c • z)) ≤
      Real.exp (K * TameP.l1 x) * Real.exp (K * |c| * TameP.l1 z) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
  calc C * Real.exp (K * TameP.l1 (x + c • z)) ≤
      C * (Real.exp (K * TameP.l1 x) * Real.exp (K * |c| * TameP.l1 z)) :=
        mul_le_mul_of_nonneg_left h2 hC
    _ = _ := by ring

lemma sm_add {F G : (ι → ℝ) → ℝ} (hF : Tame F) (hG : Tame G) (ρ : ℝ) (x : ι → ℝ) :
    smooth ρ (fun y => F y + G y) x = smooth ρ F x + smooth ρ G x := by
  unfold smooth; exact integral_add (int_aff hF x _) (int_aff hG x _)

lemma sm_sub {F G : (ι → ℝ) → ℝ} (hF : Tame F) (hG : Tame G) (ρ : ℝ) (x : ι → ℝ) :
    smooth ρ (fun y => F y - G y) x = smooth ρ F x - smooth ρ G x := by
  unfold smooth; exact integral_sub (int_aff hF x _) (int_aff hG x _)

lemma sm_const_mul (c : ℝ) (F : (ι → ℝ) → ℝ) (ρ : ℝ) (x : ι → ℝ) :
    smooth ρ (fun y => c * F y) x = c * smooth ρ F x := by
  unfold smooth; exact integral_const_mul c _

lemma sm_const (ρ c : ℝ) (x : ι → ℝ) : smooth ρ (fun _ => c) x = c := by simp [smooth]

lemma sm_sum {κ : Type} (T : Finset κ) {F : κ → (ι → ℝ) → ℝ} (hF : ∀ k ∈ T, Tame (F k)) (ρ : ℝ)
    (x : ι → ℝ) : smooth ρ (fun y => ∑ k ∈ T, F k y) x = ∑ k ∈ T, smooth ρ (F k) x := by
  unfold smooth; exact integral_finset_sum T fun k hk => int_aff (hF k hk) x _

lemma sm_nonneg {F : (ι → ℝ) → ℝ} (hF : ∀ y, 0 ≤ F y) (ρ : ℝ) (x : ι → ℝ) : 0 ≤ smooth ρ F x :=
  integral_nonneg fun _ => hF _

lemma sm_abs_le {F : (ι → ℝ) → ℝ} {c : ℝ} (h : ∀ y, |F y| ≤ c) (ρ : ℝ) (x : ι → ℝ) :
    |smooth ρ F x| ≤ c := by
  unfold smooth
  calc |∫ z, F (x + √(1 - ρ ^ 2) • z) ∂(gaussian ι)| ≤ ∫ z, |F (x + √(1 - ρ ^ 2) • z)| ∂(gaussian ι) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _, c ∂(gaussian ι) := integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
        (integrable_const c) (Filter.Eventually.of_forall fun z => h _)
    _ = c := by simp

lemma tame_bdd {F : (ι → ℝ) → ℝ} {c : ℝ} (hm : Measurable F) (h : ∀ y, |F y| ≤ c) : Tame F :=
  Tame.mk hm c 0 fun y => by simpa using h y

lemma abs_integral_le {F : (ι → ℝ) → ℝ} {c : ℝ} (h : ∀ y, |F y| ≤ c) : |∫ y, F y ∂(gaussian ι)| ≤ c := by
  calc |∫ y, F y ∂(gaussian ι)| ≤ ∫ y, |F y| ∂(gaussian ι) := abs_integral_le_integral_abs
    _ ≤ ∫ _, c ∂(gaussian ι) := integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
        (integrable_const c) (Filter.Eventually.of_forall fun z => h _)
    _ = c := by simp

lemma frac_mono {t t' z : ℝ} (h0 : 0 ≤ t) (h : t ≤ t') (hz : t' + z < 1) :
    t ^ 2 / (1 - t - z) ≤ t' ^ 2 / (1 - t' - z) := by
  have h1 : 0 < 1 - t' - z := by linarith
  have h2 : 0 < 1 - t - z := by linarith
  rw [div_le_div_iff₀ h2 h1]
  have : t ^ 2 ≤ t' ^ 2 := pow_le_pow_left₀ h0 h 2
  nlinarith

end Mldsa.LawG.Lb.LStepP
