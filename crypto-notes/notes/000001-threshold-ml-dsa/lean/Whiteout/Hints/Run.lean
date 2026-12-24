import Whiteout.Hints.Within
/-! # From steps to runs -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace AdaptiveHints.Proof
variable {X Y W J : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace W] [Fintype J] [DecidableEq J]

noncomputable def run (S : ℕ → Kernel X X) (ν : Measure X) : ℕ → Measure X
  | 0 => ν
  | n + 1 => S n ∘ₘ run S ν n

instance run_prob (S : ℕ → Kernel X X) [∀ n, IsMarkovKernel (S n)] (ν : Measure X)
    [IsProbabilityMeasure ν] (n : ℕ) : IsProbabilityMeasure (run S ν n) := by
  induction n with
  | zero => unfold run; infer_instance
  | succ n ih => unfold run; infer_instance

lemma comp_compProd_eq_bind (S : Kernel (X × Y) (X × Y)) (ν : Measure X) [IsProbabilityMeasure ν]
    (F : Kernel X Y) [IsMarkovKernel F] :
    S ∘ₘ (ν ⊗ₘ F) = (S ∘ₖ (Kernel.id ×ₖ F)) ∘ₘ ν := by
  rw [Measure.compProd_eq_comp_prod, Measure.comp_assoc]

lemma comp_compProd_eq_bind' (R : Kernel X X) [IsMarkovKernel R] (ν : Measure X)
    [IsProbabilityMeasure ν] (F : Kernel X Y) [IsMarkovKernel F] :
    (R ∘ₘ ν) ⊗ₘ F = ((Kernel.id ×ₖ F) ∘ₖ R) ∘ₘ ν := by
  rw [Measure.compProd_eq_comp_prod, Measure.comp_assoc]

theorem run_within (R : ℕ → Kernel X X) [∀ n, IsMarkovKernel (R n)]
    (S : ℕ → Kernel (X × Y) (X × Y)) (F : Kernel X Y) [IsMarkovKernel F] (c : ℝ≥0∞)
    (ν : Measure X) [IsProbabilityMeasure ν]
    (loc : ∀ n, ∀ᵐ x ∂(run R ν n), Within c (S n ∘ₘ (F x).map (Prod.mk x)) (R n x ⊗ₘ F))
    (n : ℕ) : Within (c ^ n) (run S (ν ⊗ₘ F) n) (run R ν n ⊗ₘ F) := by
  induction n with
  | zero => exact pow_zero c ▸ Within.refl _
  | succ n ih =>
    have h1 : Within (c ^ n) (S n ∘ₘ run S (ν ⊗ₘ F) n) (S n ∘ₘ (run R ν n ⊗ₘ F)) :=
      ih.comp_same _
    have h2 : Within (1 * c) (S n ∘ₘ (run R ν n ⊗ₘ F)) ((R n ∘ₘ run R ν n) ⊗ₘ F) := by
      rw [comp_compProd_eq_bind, comp_compProd_eq_bind']
      refine Within.comp _ _ (Within.refl _) ?_
      filter_upwards [loc n] with x hx
      rw [Kernel.comp_apply, Kernel.comp_apply, Kernel.prod_apply, Kernel.id_apply,
        Measure.dirac_prod, ← Measure.compProd_eq_comp_prod]
      exact hx
    rw [one_mul] at h2
    rw [pow_succ]
    exact h1.trans h2

noncomputable def piK (κ : J → Kernel X W) [∀ j, IsMarkovKernel (κ j)] : Kernel X (J → W) where
  toFun x := Measure.pi fun j => κ j x
  measurable' := by
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_pi.symm
      isPiSystem_pi ?_
    rintro _ ⟨s, hs, rfl⟩
    simp only [Measure.pi_pi]
    exact Finset.measurable_prod _ fun j _ => (κ j).measurable_coe (hs j (Set.mem_univ j))

lemma piK_apply (κ : J → Kernel X W) [∀ j, IsMarkovKernel (κ j)] (x : X) :
    piK κ x = Measure.pi fun j => κ j x := rfl

instance (κ : J → Kernel X W) [∀ j, IsMarkovKernel (κ j)] : IsMarkovKernel (piK κ) :=
  ⟨fun x => by rw [piK_apply]; infer_instance⟩

lemma measurable_upd (j : J) : Measurable fun p : (J → W) × W => Function.update p.1 j p.2 :=
  measurable_update'

theorem pi_eq_update (m m' : J → Measure W) [∀ i, IsProbabilityMeasure (m i)]
    [∀ i, IsProbabilityMeasure (m' i)] (j : J) (h : ∀ i, i ≠ j → m' i = m i) :
    Measure.pi m = ((Measure.pi m').prod (m j)).map fun p => Function.update p.1 j p.2 := by
  refine Measure.pi_eq fun s hs => ?_
  have e : (fun p : (J → W) × W => Function.update p.1 j p.2) ⁻¹' Set.univ.pi s =
      (Set.univ.pi (Function.update s j Set.univ)) ×ˢ s j := by
    ext ⟨r, a⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_imp_iff, Set.mem_prod]
    constructor
    · intro H
      refine ⟨fun i => ?_, by simpa using H j⟩
      by_cases e : i = j
      · subst e; simp
      · simpa [Function.update_of_ne e] using H i
    · rintro ⟨H1, H2⟩ i
      by_cases e : i = j
      · subst e; simpa using H2
      · simpa [Function.update_of_ne e] using H1 i
  rw [Measure.map_apply (measurable_upd j) (MeasurableSet.univ_pi hs), e, Measure.prod_prod,
    Measure.pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ (fun i => m i (s i)) (Finset.mem_univ j)]
  simp only [Function.update_self, measure_univ, one_mul]
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  have e := Finset.ne_of_mem_erase hi
  rw [Function.update_of_ne e, h i e]

end AdaptiveHints.Proof
