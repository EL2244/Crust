import LowerBounds.Certificates.Proof.Noise
/-! # Private noise: witnesses and a control -/
noncomputable section
namespace LowerBounds.Certificates.Witness
open Classical MeasureTheory ProbabilityTheory Finset
open scoped NNReal

/-- **Gaussian noise at `T = 17`.** Sixteen cheaters raise the variance of the sum from `17 σ²` to `257 σ²`. -/
theorem gaussian17 (v : ℝ≥0) (C : Finset (Fin 17)) (hC : C.card = 16) :
    variance (fun ω => ∑ j, noise ∅ ω j) (samples (Fin 17) (gaussianReal 0 v)) = 17 * v ∧
    variance (fun ω => ∑ j, noise C ω j) (samples (Fin 17) (gaussianReal 0 v)) = 257 * v := by
  have h := summedVariance (Fin 17) ℝ (gaussianReal 0 v) id (memLp_id_gaussianReal 2)
  have h0 := h ∅
  have h1 := h C
  rw [variance_id_gaussianReal] at h0 h1
  rw [hC] at h1
  exact ⟨h0.trans (by simp), h1.trans (by norm_num)⟩

/-- The chance that a judge with no public data names one of the cheaters is the mass of the union of their tests. -/
theorem named_self {ι E : Type} [Fintype ι] [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]
    (bad : ι → Set E) (hb : ∀ j, MeasurableSet (bad j)) (C : Finset ι) :
    named (Measure.dirac ()) ν (fun j => Prod.snd ⁻¹' bad j) C C = ν.real (⋃ j ∈ C, bad j) := by
  have hU : MeasurableSet (⋃ j ∈ C, bad j) := C.measurableSet_biUnion fun j _ => hb j
  have : {u : Unit × (Option ι → E) | ∃ j ∈ C, (u.1, noise C u.2 j) ∈ Prod.snd ⁻¹' bad j} =
      {u | (u.1, u.2 none) ∈ Prod.snd ⁻¹' ⋃ j ∈ C, bad j} := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_iUnion, exists_prop]
    exact exists_congr fun j => and_congr_right fun hj => by rw [noise, if_pos hj]
  rw [named, this, pair_law _ ν none (measurable_snd hU)]
  exact measurePreserving_snd.measureReal_preimage hU.nullMeasurableSet

/-- **The factor `f` is tight.** With disjoint tests of mass `ε`, each honest party is named with chance `ε`, and one of `f`
cheaters with chance `f ε`. -/
theorem disjoint_tight {ι E : Type} [Fintype ι] [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]
    (bad : ι → Set E) (hb : ∀ j, MeasurableSet (bad j)) (hd : Pairwise (Function.onFun Disjoint bad)) (ε : ℝ)
    (hε : ∀ j, ν.real (bad j) = ε) (C : Finset ι) :
    (∀ j, named (Measure.dirac ()) ν (fun j => Prod.snd ⁻¹' bad j) ∅ {j} = ε) ∧
      named (Measure.dirac ()) ν (fun j => Prod.snd ⁻¹' bad j) C C = C.card * ε := by
  refine ⟨fun j => ?_, ?_⟩
  · have := pair_law (Measure.dirac ()) ν (some j) (measurable_snd (hb j))
    rw [measurePreserving_snd.measureReal_preimage (hb j).nullMeasurableSet, hε] at this
    simpa [named, noise] using this
  · rw [named_self ν bad hb, measureReal_biUnion_finset (hd.set_pairwise _) fun j _ => hb j]
    simp [hε]

/-- **Control: a judge that reads two parties' noise together.** It names them if their samples are equal. That has chance 0
for honest Gaussian noise, and chance 1 for a shared sample. -/
theorem joint_test_names :
    samples Bool (gaussianReal 0 1) {ω | noise ∅ ω true = noise ∅ ω false} = 0 ∧
    samples Bool (gaussianReal 0 1) {ω | noise univ ω true = noise univ ω false} = 1 := by
  refine ⟨?_, by simp [noise]⟩
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have ind : IndepFun (fun ω : Option Bool → ℝ => ω (some true)) (fun ω => ω (some false))
      (samples Bool (gaussianReal 0 1)) :=
    (iIndepFun_pi (X := fun _ : Option Bool => id) fun _ => aemeasurable_id).indepFun (by simp)
  have ev := fun o : Option Bool => (measurePreserving_eval (fun _ : Option Bool => gaussianReal 0 1) o).map_eq
  have m := (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply _).aemeasurable
    (measurable_pi_apply _).aemeasurable).1 ind
  have hD : MeasurableSet {u : ℝ × ℝ | u.1 = u.2} := measurableSet_eq_fun measurable_fst measurable_snd
  have := Measure.map_apply (μ := samples Bool (gaussianReal 0 1))
    ((measurable_pi_apply (some true)).prodMk (measurable_pi_apply (some false))) hD
  rw [m, Measure.prod_apply hD] at this
  simp only [noise, notMem_empty, if_false]
  refine this.symm.trans ?_
  rw [samples, show Measure.map (fun ω : Option Bool → ℝ => ω (some false)) _ = _ from ev (some false)]
  simp [Set.preimage]

/-- **Control: a judge that reads the sum.** From the public sum and one party's noise it names a shared sample, and it spares
honest Gaussian noise. -/
theorem sum_names :
    samples Bool (gaussianReal 0 1) {ω | ∑ j, noise ∅ ω j = 2 * noise ∅ ω true} = 0 ∧
    samples Bool (gaussianReal 0 1) {ω | ∑ j, noise univ ω j = 2 * noise univ ω true} = 1 := by
  have e : ∀ C : Finset Bool, {ω : Option Bool → ℝ | ∑ j, noise C ω j = 2 * noise C ω true} =
      {ω | noise C ω true = noise C ω false} := fun C => by
    ext ω; simp only [Set.mem_ofPred_eq, Fintype.sum_bool]; constructor <;> intro h <;> linarith
  rw [e, e]; exact joint_test_names

/-- **Control: noise at the edge of a range test.** Honest noise `φ` has size at most 1, and the test allows `B > 1`. A shared
sample scaled by `B` passes, and its sum has a larger variance than `f²` times the honest one. -/
theorem edge_beats {ι Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (φ : Ω → ℝ)
    (h1 : ∀ ω, |φ ω| ≤ 1) (hv : 0 < variance φ μ) (B : ℝ) (hB : 1 < B) (C : Finset ι) (hC : C.Nonempty) :
    (∀ ω, |B * φ ω| ≤ B) ∧ (C.card : ℝ) ^ 2 * variance φ μ < variance (fun ω => ∑ _j ∈ C, B * φ ω) μ := by
  have e : (fun ω => ∑ _j ∈ C, B * φ ω) = fun ω => ((C.card : ℝ) * B) * φ ω := by
    funext ω; simp [mul_assoc]
  have c : (0 : ℝ) < (C.card : ℝ) ^ 2 := by have := hC.card_pos; positivity
  refine ⟨fun ω => ?_, ?_⟩
  · rw [abs_mul, abs_of_pos (by linarith)]
    nlinarith [h1 ω]
  · rw [e, variance_const_mul, mul_pow]
    have : 1 < B ^ 2 := by nlinarith
    nlinarith [mul_pos c hv]

end LowerBounds.Certificates.Witness
