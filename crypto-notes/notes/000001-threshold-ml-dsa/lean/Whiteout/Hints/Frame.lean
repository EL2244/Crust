import Whiteout.Statement.Simulator.Draws
/-! # A step leaves other stored hints independent -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal
set_option linter.unusedSectionVars false
namespace AdaptiveHints.Proof
variable {X U W J : Type} [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace W] [Fintype J] [DecidableEq J]
  [MeasurableSpace J] [MeasurableSingletonClass J]

lemma lintegral_liftSlot (slot : X → J) (hslot : Measurable slot)
    (T : Kernel (X × (W × U)) (X × (W × U))) [IsMarkovKernel T] (x : X) (w : J → W) (v : U)
    {f : X × ((J → W) × U) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q, f q ∂(liftSlot slot hslot T (x, (w, v))) =
      ∫⁻ q, f (q.1, (Function.update w (slot x) q.2.1, q.2.2)) ∂(T (x, (w (slot x), v))) := by
  have hg : Measurable fun q : (X × ((J → W) × U)) × (X × (W × U)) =>
      f (q.2.1, (Function.update q.1.2.1 (slot q.1.1) q.2.2.1, q.2.2.2)) :=
    hf.comp (measurable_writeBack hslot)
  rw [liftSlot, Kernel.lintegral_map _ (measurable_writeBack hslot) _ hf,
    Kernel.lintegral_id_prod hg]
  rfl

noncomputable def fibre (m : J → Kernel X W) [∀ j, IsMarkovKernel (m j)] (η : Kernel X U) :
    Kernel X ((J → W) × U) := piK m ×ₖ η

instance (m : J → Kernel X W) [∀ j, IsMarkovKernel (m j)] (η : Kernel X U) [IsMarkovKernel η] :
    IsMarkovKernel (fibre m η) := by unfold fibre; infer_instance

def glue (j : J) (q : (J → W) × (X × (W × U))) : X × ((J → W) × U) :=
  (q.2.1, (Function.update q.1 j q.2.2.1, q.2.2.2))

lemma measurable_glue (j : J) : Measurable (glue j : (J → W) × (X × (W × U)) → _) :=
  Measurable.prodMk (by fun_prop) (Measurable.prodMk
    (measurable_update_at (j := fun _ => j) (by fun_prop) measurable_const (by fun_prop))
    (by fun_prop))

lemma lift_eq_glue (slot : X → J) (hslot : Measurable slot)
    (T : Kernel (X × (W × U)) (X × (W × U))) [IsMarkovKernel T]
    (m : J → Kernel X W) [∀ j, IsMarkovKernel (m j)] (η : Kernel X U) [IsMarkovKernel η] (x : X) :
    liftSlot slot hslot T ∘ₘ (fibre m η x).map (Prod.mk x) =
      ((piK m x).prod (T ∘ₘ ((m (slot x) x).prod (η x)).map (Prod.mk x))).map (glue (slot x)) := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hg : Measurable fun q => f (glue (slot x) q) := hf.comp (measurable_glue _)
  have h1 : Measurable fun p => ∫⁻ q, f q ∂(liftSlot slot hslot T p) := hf.lintegral_kernel
  have h2 : Measurable fun p : (J → W) × U => ∫⁻ q, f q ∂(liftSlot slot hslot T (x, p)) :=
    h1.comp measurable_prodMk_left
  have h3 : Measurable fun w : J → W => ∫⁻ v, ∫⁻ q, f q ∂(liftSlot slot hslot T (x, (w, v))) ∂η x :=
    h2.lintegral_prod_right'
  rw [Measure.lintegral_bind (Kernel.aemeasurable _) hf.aemeasurable,
    lintegral_map h1 measurable_prodMk_left, fibre, Kernel.prod_apply,
    lintegral_prod _ h2.aemeasurable, lintegral_map hf (measurable_glue _),
    lintegral_prod _ hg.aemeasurable, piK_apply]
  nth_rewrite 1 [pi_eq_update (fun j => m j x) (fun j => m j x) (slot x) (fun _ _ => rfl)]
  have h3' : Measurable fun a : (J → W) × W => ∫⁻ v, ∫⁻ q, f q
      ∂(liftSlot slot hslot T (x, (Function.update a.1 (slot x) a.2, v))) ∂η x :=
    h3.comp (measurable_upd _)
  rw [lintegral_map h3 (measurable_upd _), lintegral_prod _ h3'.aemeasurable]
  congr 1 with r
  have h4 : Measurable fun q => f (glue (slot x) (r, q)) := hg.comp measurable_prodMk_left
  have h5 : Measurable fun p => ∫⁻ q, f (glue (slot x) (r, q)) ∂(T p) := h4.lintegral_kernel
  have h6 : Measurable fun p : W × U => ∫⁻ q, f (glue (slot x) (r, q)) ∂(T (x, p)) :=
    h5.comp measurable_prodMk_left
  rw [Measure.lintegral_bind (Kernel.aemeasurable _) h4.aemeasurable,
    lintegral_map h5 measurable_prodMk_left, lintegral_prod _ h6.aemeasurable]
  congr 1 with a
  congr 1 with v
  dsimp only
  rw [lintegral_liftSlot slot hslot T x _ v hf]
  simp only [Function.update_self, Function.update_idem]
  rfl

lemma compProd_eq_glue (ρ : Measure X) [IsProbabilityMeasure ρ]
    (m : J → Kernel X W) [∀ j, IsMarkovKernel (m j)] (η : Kernel X U) [IsMarkovKernel η] (x : X)
    (j : J) (frame : ∀ᵐ x' ∂ρ, ∀ i, i ≠ j → m i x' = m i x) :
    ρ ⊗ₘ fibre m η = ((piK m x).prod (ρ ⊗ₘ (m j ×ₖ η))).map (glue j) := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hg : Measurable fun q => f (glue j q) := hf.comp (measurable_glue _)
  have h1 : Measurable fun q : X × (W × U) => ∫⁻ r, f (glue j (r, q)) ∂(piK m x) :=
    hg.lintegral_prod_left'
  rw [Measure.lintegral_compProd hf, lintegral_map hf (measurable_glue _),
    lintegral_prod_symm _ hg.aemeasurable, Measure.lintegral_compProd h1]
  refine lintegral_congr_ae ?_
  filter_upwards [frame] with x' hx'
  have h2 : Measurable fun p : (J → W) × U => f (x', p) := hf.comp measurable_prodMk_left
  have h3 : Measurable fun w : J → W => ∫⁻ v, f (x', (w, v)) ∂η x' := h2.lintegral_prod_right'
  have h4 : Measurable fun p : W × U => ∫⁻ r, f (glue j (r, (x', p))) ∂(piK m x) :=
    h1.comp measurable_prodMk_left
  have h3' : Measurable fun a : (J → W) × W =>
      ∫⁻ v, f (x', (Function.update a.1 j a.2, v)) ∂η x' := h3.comp (measurable_upd _)
  rw [fibre, Kernel.prod_apply, Kernel.prod_apply, lintegral_prod _ h2.aemeasurable,
    lintegral_prod _ h4.aemeasurable, piK_apply m x',
    pi_eq_update (fun i => m i x') (fun i => m i x) j (fun i hi => (hx' i hi).symm),
    lintegral_map h3 (measurable_upd _),
    lintegral_prod_symm _ h3'.aemeasurable]
  congr 1 with a
  have h5 : Measurable (Function.uncurry fun (r : J → W) (v : U) => f (glue j (r, (x', (a, v))))) :=
    hg.comp (by fun_prop)
  exact lintegral_lintegral_swap h5.aemeasurable

lemma Within.prod_left {A B : Type} [MeasurableSpace A] [MeasurableSpace B] {c : ℝ≥0∞}
    (ξ : Measure A) [IsProbabilityMeasure ξ] {μ ν : Measure B} [SFinite μ] [SFinite ν]
    (h : Within c μ ν) : Within c (ξ.prod μ) (ξ.prod ν) := by
  have := Within.bind (a := 1) (c := c) (μ := ξ) (ν := ξ)
    (f := fun a => μ.map (Prod.mk a)) (g := fun a => ν.map (Prod.mk a))
    Measurable.map_prodMk_left Measurable.map_prodMk_left (Within.refl _)
    (Filter.Eventually.of_forall fun a => h.map measurable_prodMk_left)
  rw [one_mul] at this
  rw [Measure.prod_def, Measure.prod_def]
  exact this

theorem frame_rule (slot : X → J) (hslot : Measurable slot)
    (T : Kernel (X × (W × U)) (X × (W × U))) [IsMarkovKernel T]
    (m : J → Kernel X W) [∀ j, IsMarkovKernel (m j)] (η : Kernel X U) [IsMarkovKernel η] (x : X)
    (ρ : Measure X) [IsProbabilityMeasure ρ] {c : ℝ≥0∞}
    (frame : ∀ᵐ x' ∂ρ, ∀ i, i ≠ slot x → m i x' = m i x)
    (small : Within c (T ∘ₘ ((m (slot x) x).prod (η x)).map (Prod.mk x))
      (ρ ⊗ₘ (m (slot x) ×ₖ η))) :
    Within c (liftSlot slot hslot T ∘ₘ (fibre m η x).map (Prod.mk x)) (ρ ⊗ₘ fibre m η) := by
  rw [lift_eq_glue, compProd_eq_glue ρ m η x (slot x) frame]
  exact (small.prod_left _).map (measurable_glue _)

lemma Within.eq_of_one {A : Type} [MeasurableSpace A] {μ ν : Measure A} (h : Within 1 μ ν) :
    μ = ν := le_antisymm (by simpa using h.1) (by simpa using h.2)

end AdaptiveHints.Proof
