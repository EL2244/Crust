import Graupel.Proof.Rejection.BlockSpec
import Graupel.Proof.Rejection.Defs
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset

namespace Mldsa.LawG

set_option linter.unusedSectionVars false

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J]

lemma indep_two {S T : Finset ι} (hST : Disjoint S T) {f h : (ι → ℝ) → ℝ} (mf : Measurable f)
    (mh : Measurable h) (df : Reads S f) (dh : Reads T h) : IndepFun f h (gaussian ι) := by
  have h0 : iIndepFun (fun (i : ι) (ω : ι → ℝ) => ω i) (gaussian ι) :=
    iIndepFun_pi (X := fun _ => id) (μ := fun _ : ι => gaussian₁) fun _ => aemeasurable_id
  have h1 := h0.indepFun_finset S T hST fun i => measurable_pi_apply i
  have ext : ∀ R : Finset ι, Measurable fun (w : R → ℝ) (a : ι) => if ha : a ∈ R then w ⟨a, ha⟩ else 0 :=
    fun R => Measurable.of_eval fun a => by
      split_ifs
      · exact measurable_pi_apply _
      · exact measurable_const
  have h2 := h1.comp (mf.comp (ext S)) (mh.comp (ext T))
  convert h2 using 1
  · funext y; exact df _ _ fun a ha => by simp [ha]
  · funext y; exact dh _ _ fun a ha => by simp [ha]

lemma indep_prod {I : J → Finset ι} (hI : ∀ j j', j ≠ j' → Disjoint (I j) (I j'))
    {Ψ : J → (ι → ℝ) → ℝ} (m : ∀ j, Measurable (Ψ j)) (d : ∀ j, Reads (I j) (Ψ j))
    (hi : ∀ j, Integrable (Ψ j) (gaussian ι)) (s : Finset J) :
    Integrable (fun y => ∏ j ∈ s, Ψ j y) (gaussian ι) ∧
      ∫ y, ∏ j ∈ s, Ψ j y ∂(gaussian ι) = ∏ j ∈ s, ∫ y, Ψ j y ∂(gaussian ι) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    simp only [prod_insert hj]
    have hd : Disjoint (I j) (s.biUnion I) := by
      rw [disjoint_biUnion_right]; exact fun j' hj' => hI _ _ fun e => hj (e ▸ hj')
    have hind : IndepFun (Ψ j) (fun y => ∏ j ∈ s, Ψ j y) (gaussian ι) :=
      indep_two hd (m j) (Finset.measurable_prod _ fun j _ => m j) (d j) fun y y' h =>
        prod_congr rfl fun j' hj' => d j' _ _ fun a ha => h a (mem_biUnion.2 ⟨j', hj', ha⟩)
    refine ⟨hind.integrable_mul (hi j) ih.1, ?_⟩
    rw [hind.integral_fun_mul_eq_mul_integral (hi j).aestronglyMeasurable ih.1.aestronglyMeasurable,
      ih.2]

lemma wl_shift_eq (u x z : ι → ℝ) (s : ℝ) :
    wl u (x + s • z) = Real.exp (-(x ⬝ᵥ u) - normSq u / 2) * ∏ a, Real.exp (-(s * u a) * z a) := by
  rw [wl, ← Real.exp_sum, ← Real.exp_add]; congr 1
  have : ∑ a, -(s * u a) * z a = -(s * (z ⬝ᵥ u)) := by
    rw [dotProduct, mul_sum, ← sum_neg_distrib]; exact sum_congr rfl fun a _ => by ring
  rw [this, add_dotProduct, smul_dotProduct, smul_eq_mul]; ring

lemma integrable_wl_shift (u x : ι → ℝ) (s : ℝ) : Integrable (fun z => wl u (x + s • z)) (gaussian ι) := by
  simp only [wl_shift_eq]
  exact (Integrable.fintype_prod (f := fun a t => Real.exp (-(s * u a) * t))
    fun a => integrable_exp_mul_gaussianReal _).const_mul _

lemma integral_wl_shift (u x : ι → ℝ) (s : ℝ) :
    ∫ z, wl u (x + s • z) ∂(gaussian ι) = Real.exp (-(x ⬝ᵥ u) - normSq u / 2 + s ^ 2 * normSq u / 2) := by
  simp only [wl_shift_eq]
  rw [integral_const_mul, gaussian, integral_fintype_prod_eq_prod (fun a t => Real.exp (-(s * u a) * t))]
  have : ∀ a, ∫ t, Real.exp (-(s * u a) * t) ∂gaussian₁ = Real.exp (s ^ 2 * u a ^ 2 / 2) := fun a => by
    have := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) (-(s * u a))
    rw [mgf] at this
    rw [this]; congr 1; simp; ring
  simp only [this]
  rw [← Real.exp_sum, ← Real.exp_add, ← sum_div, ← mul_sum]; rfl

lemma measurable_wl_fn (u : ι → ℝ) : Measurable (wl u) := by
  have : Continuous (wl u) := by unfold wl dotProduct; fun_prop
  exact this.measurable

lemma wl_pos_fn (u y : ι → ℝ) : 0 < wl u y := Real.exp_pos _

end Mldsa.LawG
