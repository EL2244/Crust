import LowerBounds.Reject.Talk.Calls.Proof.Tapes
/-! # Regrouping independent draws -/
noncomputable section
namespace LowerBounds.Reject.Talk.Held
open MeasureTheory ProbabilityTheory Function
open scoped ENNReal

variable {ι C X Ω Γ : Type} [Fintype ι] [Fintype C] [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace Γ]

/-- A finite measure that agrees with a product of two products on boxes is that product. -/
theorem eq_prod_pi {Y : Type} [MeasurableSpace Y] (θ : C → Measure X) (ν : ι → Measure Y)
    [∀ c, IsProbabilityMeasure (θ c)] [∀ i, IsProbabilityMeasure (ν i)] (ρ : Measure ((C → X) × (ι → Y)))
    [IsProbabilityMeasure ρ]
    (h : ∀ (B : C → Set X) (A : ι → Set Y), (∀ c, MeasurableSet (B c)) → (∀ i, MeasurableSet (A i)) →
      ρ (Set.univ.pi B ×ˢ Set.univ.pi A) = (∏ c, θ c (B c)) * ∏ i, ν i (A i)) :
    ρ = (Measure.pi θ).prod (Measure.pi ν) := by
  refine ext_of_generate_finite _ (generateFrom_eq_prod generateFrom_pi generateFrom_pi
    (IsCountablySpanning.pi fun _ => isCountablySpanning_measurableSet)
    (IsCountablySpanning.pi fun _ => isCountablySpanning_measurableSet)).symm
    (isPiSystem_pi.prod isPiSystem_pi) ?_ (by simp)
  rintro _ ⟨_, ⟨B, hB, rfl⟩, _, ⟨A, hA, rfl⟩, rfl⟩
  rw [h B A (fun c => hB c trivial) fun i => hA i trivial, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]

/-- Each party draws a term for itself and one for each call. A call takes its term from its owner's draw, or from a
separate draw if it has no owner. -/
theorem preserving_regroup (μ : ι → Measure X) (θ : C → Measure X) (ω : ι → Measure Ω) (φ : ι → Option C → Measure X)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ c, IsProbabilityMeasure (θ c)] [∀ i, IsProbabilityMeasure (ω i)]
    (h0 : ∀ i, φ i none = μ i) (h1 : ∀ i c, φ i (some c) = θ c) (own : C → Option ι) :
    MeasurePreserving (fun p : (C → X) × (ι → (Option C → X) × Ω) =>
        (fun c => (own c).elim (p.1 c) fun j => (p.2 j).1 (some c), fun i => ((p.2 i).1 none, (p.2 i).2)))
      ((Measure.pi θ).prod (Measure.pi fun i => (Measure.pi (φ i)).prod (ω i)))
      ((Measure.pi θ).prod (Measure.pi fun i => (μ i).prod (ω i))) := by
  classical
  have hφ : ∀ i e, IsProbabilityMeasure (φ i e) := fun i e => by
    cases e
    · rw [h0]; infer_instance
    · rw [h1]; infer_instance
  have hm : Measurable fun p : (C → X) × (ι → (Option C → X) × Ω) =>
      ((fun c => (own c).elim (p.1 c) fun j => (p.2 j).1 (some c), fun i => ((p.2 i).1 none, (p.2 i).2)) :
        (C → X) × (ι → X × Ω)) := by
    refine (Measurable.of_eval fun c => ?_).prodMk (Measurable.of_eval fun i => by fun_prop)
    cases own c <;> simp only [Option.elim] <;> fun_prop
  refine ⟨hm, ?_⟩
  have := (Measure.isProbabilityMeasure_map_iff (μ := (Measure.pi θ).prod
    (Measure.pi fun i => (Measure.pi (φ i)).prod (ω i))) hm.aemeasurable).2 inferInstance
  refine eq_prod_pi θ _ _ fun B A hB hA => ?_
  let E : ι → Set ((Option C → X) × Ω) := fun i =>
    {y | (y.1 none, y.2) ∈ A i ∧ ∀ c, own c = some i → y.1 (some c) ∈ B c}
  have hE : ∀ i, MeasurableSet (E i) := fun i =>
    ((by fun_prop : Measurable fun y : (Option C → X) × Ω => (y.1 none, y.2)) (hA i)).inter (by
      change MeasurableSet {y : (Option C → X) × Ω | ∀ c, own c = some i → y.1 (some c) ∈ B c}
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun c => MeasurableSet.iInter fun _ =>
        (by fun_prop : Measurable fun y : (Option C → X) × Ω => y.1 (some c)) (hB c))
  have e1 : ∀ i, (Measure.pi (φ i)).prod (ω i) (E i) =
      (μ i).prod (ω i) (A i) * ∏ c, if own c = some i then θ c (B c) else 1 := fun i => by
    rw [Measure.prod_apply_symm (hE i), Measure.prod_apply_symm (hA i),
      ← lintegral_mul_const _ (measurable_measure_prodMk_right (hA i))]
    refine lintegral_congr fun w => ?_
    have e : (fun f : Option C → X => (f, w)) ⁻¹' E i = Set.univ.pi fun e : Option C =>
        e.elim ((fun a => (a, w)) ⁻¹' A i) fun c => if own c = some i then B c else Set.univ := by
      ext f
      simp only [E, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_imp_iff, Option.forall,
        Option.elim]
      exact and_congr Iff.rfl (forall_congr' fun c => by split_ifs with hc <;> simp [hc])
    rw [e, Measure.pi_pi, Fintype.prod_option, h0]
    exact congrArg _ (Finset.prod_congr rfl fun c _ => by
      simp only [Option.elim, h1]; split_ifs <;> simp)
  have e2 : (fun p : (C → X) × (ι → (Option C → X) × Ω) =>
      ((fun c => (own c).elim (p.1 c) fun j => (p.2 j).1 (some c), fun i => ((p.2 i).1 none, (p.2 i).2)) :
        (C → X) × (ι → X × Ω))) ⁻¹' (Set.univ.pi B ×ˢ Set.univ.pi A) =
      (Set.univ.pi fun c => if own c = none then B c else Set.univ) ×ˢ Set.univ.pi E := by
    ext p
    simp only [E, Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, true_imp_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a, b⟩
      refine ⟨fun c => ?_, fun i => ⟨b i, fun c hc => by simpa only [hc, Option.elim] using a c⟩⟩
      split_ifs with hc
      exacts [by simpa only [hc, Option.elim] using a c, trivial]
    · rintro ⟨a, b⟩
      refine ⟨fun c => ?_, fun i => (b i).1⟩
      rcases hc : own c with _ | j
      · simpa only [hc, if_true, Option.elim] using a c
      · exact (b j).2 c hc
  rw [Measure.map_apply hm ((MeasurableSet.univ_pi hB).prod (MeasurableSet.univ_pi hA)), e2, Measure.prod_prod,
    Measure.pi_pi, Measure.pi_pi]
  simp only [e1]
  rw [Finset.prod_mul_distrib, Finset.prod_comm, mul_left_comm, ← Finset.prod_mul_distrib, mul_comm]
  refine congrArg (· * _) (Finset.prod_congr rfl fun c _ => ?_)
  rcases own c with _ | j <;> simp

/-- The term in the coins of each call can be drawn afresh. -/
theorem preserving_zip (θ : C → Measure X) (ν : C → Measure Γ) [∀ c, IsProbabilityMeasure (θ c)]
    [∀ c, IsProbabilityMeasure (ν c)] :
    MeasurePreserving (fun p : (C → X) × (C → X × Γ) => fun c => (p.1 c, (p.2 c).2))
      ((Measure.pi θ).prod (Measure.infinitePi fun c => (θ c).prod (ν c)))
      (Measure.infinitePi fun c => (θ c).prod (ν c)) := by
  rw [Measure.infinitePi_eq_pi]
  have h1 := (measurePreserving_arrowProdEquivProdArrow X (X × Γ) C θ fun c => (θ c).prod (ν c)).symm
  have h2 := measurePreserving_pi (fun c => (θ c).prod ((θ c).prod (ν c))) (fun c => (θ c).prod (ν c))
    (f := fun _ => Prod.map id Prod.snd) fun c => (MeasurePreserving.id (θ c)).prod measurePreserving_snd
  exact h2.comp h1

end LowerBounds.Reject.Talk.Held
