import LowerBounds.Reject.AnyLaw.Proof.PlainPi
import LowerBounds.Reject.Gauss.Proof.Vector
/-! # Sums of independent pieces -/
noncomputable section
namespace LowerBounds.Reject.Masked.Witness
open MeasureTheory Function Finset
open scoped ENNReal

variable {ι G : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace G]

omit [Fintype ι] in
theorem measurable_piecewise (A : Finset ι) : Measurable fun p : (ι → G) × (ι → G) => A.piecewise p.2 p.1 :=
  measurable_pi_iff.2 fun i => by
    by_cases h : i ∈ A
    · simp only [piecewise_eq_of_mem _ _ _ h]; fun_prop
    · simp only [piecewise_eq_of_notMem _ _ _ h]; fun_prop

/-- Entries taken from two independent draws form one draw. -/
theorem map_piecewise (μ : ι → Measure G) [∀ i, IsProbabilityMeasure (μ i)] (A : Finset ι) :
    ((Measure.pi μ).prod (Measure.pi μ)).map (fun p => A.piecewise p.2 p.1) = Measure.pi μ := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  have e : (fun p : (ι → G) × (ι → G) => A.piecewise p.2 p.1) ⁻¹' Set.univ.pi s =
      Set.univ.pi (A.piecewise (fun _ => Set.univ) s) ×ˢ Set.univ.pi (A.piecewise s fun _ => Set.univ) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_imp_iff, Set.mem_prod, ← forall_and]
    refine forall_congr' fun i => ?_
    by_cases h : i ∈ A <;> simp [h]
  rw [Measure.map_apply (measurable_piecewise A) (MeasurableSet.univ_pi hs), e, Measure.prod_prod, Measure.pi_pi,
    Measure.pi_pi, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases h : i ∈ A <;> simp [h]

variable [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G] (vol : Measure G) [SigmaFinite vol]
  [vol.IsAddRightInvariant] (μ : ι → Measure G) [∀ i, IsProbabilityMeasure (μ i)]

omit [Fintype ι] [DecidableEq ι] [MeasurableNeg G] in
theorem measurable_sum_add (A : Finset ι) (c : G) : Measurable fun y : ι → G => ∑ h ∈ A, y h + c :=
  (Finset.measurable_sum _ fun i _ => measurable_pi_apply i).add_const c

omit [MeasurableNeg G] [SigmaFinite vol] in
/-- A sum of pieces with densities has a density. -/
theorem sum_ac (hμ : ∀ i, μ i ≪ vol) {A : Finset ι} (hA : A.Nonempty) (c : G) :
    (Measure.pi μ).map (fun y => ∑ h ∈ A, y h + c) ≪ vol := by
  obtain ⟨j, hj⟩ := hA
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
  have hm := measurable_sum_add (G := G) A c hs
  rw [Measure.map_apply (measurable_sum_add A c) hs, ← update_eq_self j μ, ← Gauss.map_update μ j (μ j),
    Measure.map_apply measurable_update' hm, Measure.prod_apply (measurable_update' hm)]
  refine (lintegral_congr fun x => ?_).trans lintegral_zero
  refine hμ j (Eq.trans (congrArg vol ?_) ((measure_preimage_add_right vol (∑ h ∈ A \ {j}, x h + c) s).trans h0))
  ext a
  simp [sum_update_of_mem hj, add_assoc]

/-- If the weight `r h` moves piece `h` by `-w h`, the weighted sum over `A` with these shifts added back is a plain sum. -/
theorem map_tilted (hμ : ∀ i, μ i ≪ vol) {A : Finset ι} (hA : A.Nonempty) {r : ι → G → ℝ≥0∞} (hr : ∀ i, Measurable (r i))
    {w : ι → G} (hw : ∀ i, (μ i).withDensity (r i) = (μ i).map (· - w i)) (k : ℝ≥0∞) (c : G) :
    ((Measure.pi μ).withDensity fun y => k * ∏ h ∈ A, r h (y h)).map (fun y => ∑ h ∈ A, y h + (∑ h ∈ A, w h + c)) =
      vol.withDensity fun z => k * ((Measure.pi μ).map fun y => ∑ h ∈ A, y h + 0).rnDeriv vol (z - c) := by
  let r' : ι → G → ℝ≥0∞ := A.piecewise r fun _ _ => 1
  let w' : ι → G := A.piecewise w 0
  have hr' : ∀ i, Measurable (r' i) := fun i => by by_cases h : i ∈ A <;> simp [r', h, hr i]
  have hw' : ∀ i, (μ i).withDensity (r' i) = (μ i).map (· - w' i) := fun i => by
    by_cases h : i ∈ A
    · simp [r', w', h, hw i]
    · simp [r', w', h]
  have hs : ∀ i, Measurable fun a : G => a - w' i := fun i => measurable_id.sub_const _
  have := fun i => (Measure.isProbabilityMeasure_map_iff (μ := μ i) (hs i).aemeasurable).2 inferInstance
  have fin : ∀ i, ∫⁻ a, r' i a ∂μ i ≠ ∞ := fun i => by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, hw']; simp
  have e1 : ((Measure.pi μ).withDensity fun y => ∏ h ∈ A, r h (y h)) = (Measure.pi μ).map fun y i => y i - w' i := by
    rw [Measure.pi_map_pi fun i => (hs i).aemeasurable, ← funext hw', AnyLaw.Pi.pi_withDensity μ hr' fin]
    congr 1; funext y
    rw [← prod_subset (subset_univ A) fun i _ hi => by simp [r', hi]]
    exact prod_congr rfl fun i hi => by simp [r', hi]
  have hp : Measurable fun y : ι → G => ∏ h ∈ A, r h (y h) :=
    Finset.measurable_prod _ fun i _ => (hr i).comp (measurable_pi_apply i)
  set q := ((Measure.pi μ).map fun y => ∑ h ∈ A, y h + 0).rnDeriv vol
  have hq : Measurable q := Measure.measurable_rnDeriv _ _
  have hq' : Measurable fun z => q (z - c) := hq.comp (measurable_id.sub_const c)
  have e2 : vol.withDensity q = (Measure.pi μ).map fun y => ∑ h ∈ A, y h + 0 :=
    Measure.withDensity_rnDeriv_eq _ _ (sum_ac vol μ hμ hA 0)
  refine Eq.trans (congrArg _ (withDensity_smul k hp)) (Eq.trans ?_ (withDensity_smul k hq').symm)
  have hd : Measurable fun (y : ι → G) i => y i - w' i := measurable_pi_iff.2 fun i => (hs i).comp (measurable_pi_apply i)
  rw [Measure.map_smul _ (measurable_sum_add _ _).aemeasurable, e1, Measure.map_map (measurable_sum_add _ _) hd]
  congr 1
  have e3 : ((fun y : ι → G => ∑ h ∈ A, y h + (∑ h ∈ A, w h + c)) ∘ fun (y : ι → G) i => y i - w' i) =
      (· + c) ∘ fun y : ι → G => ∑ h ∈ A, y h + 0 := by
    funext y
    simp only [comp, sum_sub_distrib, sum_congr rfl fun i hi => piecewise_eq_of_mem A w 0 hi, w']
    abel
  rw [e3, ← Measure.map_map (measurable_add_const c) (measurable_sum_add _ _), ← e2]
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf (measurable_add_const c), lintegral_withDensity_eq_lintegral_mul _ hq (g := fun a => f (a + c))
    (hf.comp (measurable_add_const c)), lintegral_withDensity_eq_lintegral_mul _ hq' hf,
    ← lintegral_add_right_eq_self (fun z => ((fun z => q (z - c)) * f) z) c]
  simp

end LowerBounds.Reject.Masked.Witness
