import LowerBounds.Reject.AnyLaw.Covariance.Statement
import LowerBounds.Reject.Checked.Proof.Joint
/-! # The vectors of all parties as one long vector -/
noncomputable section
namespace LowerBounds.Reject.AnyLaw.Covariance
open MeasureTheory ProbabilityTheory Real Set
open LowerBounds.Reject.Gauss (Vec)
open scoped ENNReal NNReal

variable {T R n : ℕ}

/-- The vectors of `T` parties, laid end to end. -/
def gather (T R n : ℕ) : (Fin T → Vec R n) ≃ᵐ Vec (T * R) n where
  toFun x rk := x (finProdFinEquiv.symm rk.1).1 ((finProdFinEquiv.symm rk.1).2, rk.2)
  invFun y j rk := y (finProdFinEquiv (j, rk.1), rk.2)
  left_inv x := by funext j rk; simp only [Equiv.symm_apply_apply]
  right_inv y := by funext rk; simp only [Prod.mk.eta, Equiv.apply_symm_apply]
  measurable_toFun := measurable_pi_iff.2 fun rk => (measurable_pi_apply ((finProdFinEquiv.symm rk.1).2, rk.2)).comp
    (measurable_pi_apply (finProdFinEquiv.symm rk.1).1)
  measurable_invFun := measurable_pi_iff.2 fun _ => measurable_pi_iff.2 fun _ => measurable_pi_apply _

theorem join_symm_apply (y : Vec (T * R) n) (j : Fin T) (rk : Fin R × Fin n) :
    (gather T R n).symm y j rk = y (finProdFinEquiv (j, rk.1), rk.2) := rfl

/-- Products over parties and places go to the product over the places of the long vector. -/
theorem join_preserving (ν : Fin (T * R) × Fin n → Measure ℝ) [∀ i, SigmaFinite (ν i)] :
    MeasurePreserving (gather T R n)
      (Measure.pi fun j => Measure.pi fun rk : Fin R × Fin n => ν (finProdFinEquiv (j, rk.1), rk.2)) (Measure.pi ν) := by
  refine ⟨(gather T R n).measurable, (Measure.pi_eq fun s hs => ?_).symm⟩
  have e : gather T R n ⁻¹' univ.pi s =
      univ.pi fun j => univ.pi fun rk : Fin R × Fin n => s (finProdFinEquiv (j, rk.1), rk.2) := by
    ext x
    simp only [mem_preimage, mem_univ_pi]
    refine ⟨fun h j rk => ?_, fun h rk => ?_⟩
    · have := h (finProdFinEquiv (j, rk.1), rk.2)
      simpa only [gather, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, Equiv.symm_apply_apply] using this
    · have := h (finProdFinEquiv.symm rk.1).1 ((finProdFinEquiv.symm rk.1).2, rk.2)
      simpa only [gather, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, Prod.mk.eta, Equiv.apply_symm_apply] using this
  rw [MeasurableEquiv.map_apply, e, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  rw [Fintype.prod_prod_type (f := fun i => ν i (s i)), ← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
  exact Finset.prod_congr rfl fun j _ => Fintype.prod_prod_type _

theorem join_volume : MeasurePreserving (gather T R n) (Measure.pi fun _ => volume) volume :=
  join_preserving fun _ => volume

theorem join_key (ρ : Fin T → Fin R → ℝ) : MeasurePreserving (gather T R n) (Measure.pi fun j => keyDist n (ρ j))
    (keyDist n fun r => ρ (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2) := by
  have := join_preserving (T := T) (R := R) (n := n) fun rk =>
    gaussianReal 0 (ρ (finProdFinEquiv.symm rk.1).1 (finProdFinEquiv.symm rk.1).2 ^ 2).toNNReal
  simpa only [Equiv.symm_apply_apply, keyDist] using this

theorem join_shift (C : Matrix (Fin n) (Fin n) ℝ) (z u : Fin T → Vec R n) (j : Fin T) :
    (gather T R n).symm (gather T R n z - mul C (gather T R n u)) j = z j - mul C (u j) := by
  funext rk
  rw [join_symm_apply]
  simp only [Pi.sub_apply, mul, gather, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, Equiv.symm_apply_apply]

/-- An envelope does not fall under a map that keeps the measure. -/
theorem envelope_le_of_preserving {U V : Type} [MeasurableSpace U] [MeasurableSpace V] {μ : Measure U} {μ' : Measure V}
    (e : U ≃ᵐ V) (he : MeasurePreserving e μ μ') (δ : ℝ) (F : V → ℝ≥0) :
    envelope μ δ (fun u => F (e u)) ≤ envelope μ' δ F := by
  refine le_iInf₂ fun w hw => iInf₂_le_of_le (fun u => w (e u)) ⟨hw.1.comp e.measurable, fun u => hw.2.1 _, ?_⟩ ?_
  · rw [← hw.2.2, he.lintegral_map_equiv]
  · rw [he.lintegral_map_equiv]

/-- The joint density of independent pieces, on the long vector. -/
def jointDensity (f : Fin T → Vec R n → ℝ≥0) (y : Vec (T * R) n) : ℝ≥0 := ∏ j, f j ((gather T R n).symm y j)

theorem measurable_jointDensity {f : Fin T → Vec R n → ℝ≥0} (hf : ∀ j, Measurable (f j)) :
    Measurable (jointDensity f) :=
  Finset.measurable_prod _ fun j _ => (hf j).comp ((measurable_pi_apply j).comp (gather T R n).symm.measurable)

theorem join_pieces {f : Fin T → Vec R n → ℝ≥0} (hf : ∀ j, Measurable (f j)) (h1 : ∀ j, ∫⁻ y, f j y = 1) :
    MeasurePreserving (gather T R n) (Measure.pi fun j => volume.withDensity fun y => f j y)
      (volume.withDensity fun y => jointDensity f y) := by
  have hp : ∀ j, IsProbabilityMeasure (volume.withDensity fun y => (f j y : ℝ≥0∞)) := fun j =>
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, h1]⟩
  have hi : ∀ j, Integrable fun y => (f j y : ℝ) := fun j =>
    (integrable_toReal_of_lintegral_ne_top (hf j).coe_nnreal_ennreal.aemeasurable (by rw [h1]; simp)).congr
      (ae_of_all _ fun y => by simp)
  refine ⟨(gather T R n).measurable, ?_⟩
  rw [Checked.pi_withDensity _ hi (fun _ _ => NNReal.coe_nonneg _) fun j => by simp]
  ext s hs
  rw [MeasurableEquiv.map_apply, withDensity_apply _ hs, withDensity_apply _ ((gather T R n).measurable hs),
    ← lintegral_indicator hs, ← lintegral_indicator ((gather T R n).measurable hs), join_volume.lintegral_map_equiv]
  refine lintegral_congr fun y => ?_
  by_cases hy : gather T R n y ∈ s
  · rw [indicator_of_mem hy, indicator_of_mem (mem_preimage.2 hy), jointDensity, ← NNReal.coe_prod, ENNReal.ofReal_coe_nnreal]
    simp
  · rw [indicator_of_notMem hy, indicator_of_notMem (mt mem_preimage.1 hy)]

theorem jointDensity_mass {f : Fin T → Vec R n → ℝ≥0} (hf : ∀ j, Measurable (f j)) (h1 : ∀ j, ∫⁻ y, f j y = 1) :
    ∫⁻ y, jointDensity f y = 1 := by
  have hp : ∀ j, IsProbabilityMeasure (volume.withDensity fun y => (f j y : ℝ≥0∞)) := fun j =>
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, h1]⟩
  have := (join_pieces hf h1).measure_preimage (s := univ) MeasurableSet.univ.nullMeasurableSet
  rw [preimage_univ, measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
  exact this.symm

/-- The traces of the long vector are those of the parties. -/
theorem trace_joint {f : Fin T → Vec R n → ℝ≥0} (hf : ∀ j, Measurable (f j)) (h1 : ∀ j, ∫⁻ y, f j y = 1)
    (C : Matrix (Fin n) (Fin n) ℝ) (j : Fin T) (r : Fin R) :
    trace C (volume.withDensity fun y => jointDensity f y) (finProdFinEquiv (j, r)) =
      trace C (volume.withDensity fun y => f j y) r := by
  have hp : ∀ j, IsProbabilityMeasure (volume.withDensity fun y => (f j y : ℝ≥0∞)) := fun j =>
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, h1]⟩
  have hj := (measurePreserving_eval (fun j => volume.withDensity fun y => (f j y : ℝ≥0∞)) j).comp
    ((join_pieces hf h1).symm (gather T R n))
  refine Finset.sum_congr rfl fun b _ => IdentDistrib.evariance_eq ?_
  have hm : Measurable fun y : Vec R n => ∑ a, C a b * y (r, a) := by fun_prop
  exact ⟨(hm.comp hj.measurable).aemeasurable, hm.aemeasurable, by
    rw [← hj.map_eq, Measure.map_map hm hj.measurable]; rfl⟩

/-- The mass of the joint envelope is at most that of the envelope of the long piece. -/
theorem mass_joint (f : Fin T → Vec R n → ℝ≥0) (C : Matrix (Fin n) (Fin n) ℝ) (ρ : Fin T → Fin R → ℝ) (δ : ℝ) :
    ∫⁻ z : Fin T → Vec R n, envelope (Measure.pi fun j => keyDist n (ρ j)) δ (fun u => ∏ j, f j (z j - mul C (u j)))
        ∂Measure.pi (fun _ => volume) ≤
      ∫⁻ z, envelope (keyDist n fun r => ρ (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2) δ
        fun u => jointDensity f (z - mul C u) := by
  rw [join_volume.lintegral_map_equiv]
  refine lintegral_mono fun z => le_of_eq_of_le ?_ (envelope_le_of_preserving _ (join_key ρ) δ _)
  simp only [jointDensity, join_shift]

end LowerBounds.Reject.AnyLaw.Covariance
