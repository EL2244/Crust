import Graupel.Proof.Rejection.HermSpec
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal Nat

namespace Mldsa.LawG

lemma gauss_abs_tail {L : ℝ} (hL : 0 ≤ L) :
    gaussian₁.real {x : ℝ | L < |x|} ≤ 2 * Real.exp (-L ^ 2 / 2) := by
  have h1 := measure_ge_le_exp_mul_mgf (μ := gaussian₁) (X := id) L hL
    (by simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) L)
  have h2 := measure_le_le_exp_mul_mgf (μ := gaussian₁) (X := id) (t := -L) (-L) (by linarith)
    (by simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-L))
  rw [mgf_id_gaussianReal] at h1 h2
  simp only [← Real.exp_add] at h1 h2
  have e1 : -L * L + (0 * L + ((1 : ℝ≥0) : ℝ) * L ^ 2 / 2) = -L ^ 2 / 2 := by push_cast; ring
  have e2 : - -L * -L + (0 * -L + ((1 : ℝ≥0) : ℝ) * (-L) ^ 2 / 2) = -L ^ 2 / 2 := by push_cast; ring
  rw [e1] at h1
  rw [e2] at h2
  have hsub : {x : ℝ | L < |x|} ⊆ {x : ℝ | L ≤ id x} ∪ {x : ℝ | id x ≤ -L} := by
    intro x hx
    simp only [Set.mem_setOf_eq, Set.mem_union, id] at *
    rcases lt_abs.mp hx with h | h
    · left; linarith
    · right; linarith
  calc gaussian₁.real {x : ℝ | L < |x|} ≤ gaussian₁.real ({x : ℝ | L ≤ id x} ∪ {x : ℝ | id x ≤ -L}) :=
        measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := by linarith

theorem herm_maxtail : HermSpec.MaxTail := by
  intro ι _ L hL
  have hset : {y : ι → ℝ | ∃ a, L < |y a|} = ⋃ a, (fun y : ι → ℝ => y a) ⁻¹' {x : ℝ | L < |x|} := by
    ext y; simp
  rw [hset]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  have hm : MeasurableSet {x : ℝ | L < |x|} := measurableSet_lt measurable_const (by fun_prop)
  have : ∀ a : ι, (gaussian ι).real ((fun y : ι → ℝ => y a) ⁻¹' {x : ℝ | L < |x|})
      ≤ 2 * Real.exp (-L ^ 2 / 2) := by
    intro a
    have hp : MeasurePreserving (fun y : ι → ℝ => y a) (gaussian ι) gaussian₁ :=
      measurePreserving_eval (fun _ : ι => gaussian₁) a
    rw [hp.measureReal_preimage hm.nullMeasurableSet]
    exact gauss_abs_tail hL
  refine (Finset.sum_le_sum fun a _ => this a).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  linarith

theorem herm_m4tail : HermSpec.M4Tail := by
  intro ι _ _ θ L t hθ
  set f : ℝ → ℝ := (Set.Icc (-L) L).indicator fun y => Real.exp (θ * y ^ 4) with hf
  have hf0 : ∀ x, 0 ≤ f x := fun x => Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) x
  have hfi : Integrable f gaussian₁ := by
    rw [hf, integrable_indicator_iff measurableSet_Icc]
    exact (by fun_prop : Continuous fun y : ℝ => Real.exp (θ * y ^ 4)).continuousOn.integrableOn_compact
      isCompact_Icc
  have hI : ∫ x, f x ∂gaussian₁ = HermSpec.E4 θ L := by
    rw [hf, integral_indicator measurableSet_Icc]; rfl
  have hPi : Integrable (fun y : ι → ℝ => ∏ a, f (y a)) (gaussian ι) :=
    Integrable.fintype_prod (f := fun _ : ι => f) (μ := fun _ => gaussian₁) fun _ => hfi
  have hint : ∫ y : ι → ℝ, ∏ a, f (y a) ∂(gaussian ι) = HermSpec.E4 θ L ^ Fintype.card ι := by
    rw [← hI]; exact integral_fintype_prod_eq_pow f
  have hH : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  set ε := Real.exp (θ * Fintype.card ι * t) with hε
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := gaussian ι) (f := fun y : ι → ℝ => ∏ a, f (y a))
    (Filter.Eventually.of_forall fun y => Finset.prod_nonneg fun a _ => hf0 _) hPi ε
  have hsub : {y : ι → ℝ | (∀ a, |y a| ≤ L) ∧ t < HermSpec.mq 4 y} ⊆
      {y : ι → ℝ | ε ≤ ∏ a, f (y a)} := by
    rintro y ⟨h1, h2⟩
    simp only [Set.mem_setOf_eq]
    have : ∀ a, f (y a) = Real.exp (θ * y a ^ 4) := fun a => by
      rw [hf, Set.indicator_of_mem (Set.mem_Icc.mpr (abs_le.mp (h1 a)))]
    simp only [this, ← Real.exp_sum, ← Finset.mul_sum]
    rw [hε, Real.exp_le_exp, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hθ
    unfold HermSpec.mq at h2
    rw [lt_div_iff₀ hH] at h2
    linarith
  have hle := measureReal_mono (μ := gaussian ι) hsub
  rw [hint] at hmk
  have hpos : 0 < ε := Real.exp_pos _
  rw [Real.exp_neg, ← hε, inv_mul_eq_div, le_div_iff₀ hpos]
  nlinarith

end Mldsa.LawG
