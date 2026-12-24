import Ml87.Glaze.Steps.Proof.All
-- A copy of `Glaze.Witness.Haar`, cut to what is used here, with no constant changed.
/-! # Glaze: the Haar premise can be met -/
noncomputable section
namespace Glaze.Witness
open MeasureTheory Glaze

/-- The group of rotations and reflections of `ℝ^n`, as unitary operators. -/
abbrev Rot (n : ℕ) := ↥(unitary (Vec n →L[ℝ] Vec n))

/-- The star of an operator is its adjoint, which is continuous. -/
instance (n : ℕ) : ContinuousStar (Vec n →L[ℝ] Vec n) := ⟨by
  have : (star : (Vec n →L[ℝ] Vec n) → (Vec n →L[ℝ] Vec n)) = fun A => ContinuousLinearMap.adjoint A :=
    funext ContinuousLinearMap.star_eq_adjoint
  rw [this]; exact ContinuousLinearMap.adjoint.continuous⟩

lemma isCompact_unitary (n : ℕ) : IsCompact (unitary (Vec n →L[ℝ] Vec n) : Set (Vec n →L[ℝ] Vec n)) := by
  refine (isCompact_closedBall (0 : Vec n →L[ℝ] Vec n) 1).of_isClosed_subset isClosed_unitary fun U hU => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]; exact le_of_eq (Unitary.norm_map ⟨U, hU⟩ x)

instance (n : ℕ) : CompactSpace (Rot n) := isCompact_iff_compactSpace.mp (isCompact_unitary n)

/-- The Haar law on rotations, invariant under multiplication on the right. -/
def haarRot (n : ℕ) : Measure (Rot n) := (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts (Rot n))).inv

instance (n : ℕ) : (haarRot n).IsMulRightInvariant := by unfold haarRot; infer_instance

instance (n : ℕ) : IsProbabilityMeasure (haarRot n) := by
  constructor
  rw [haarRot, Measure.inv_apply, Set.inv_univ]
  have := Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (Rot n)))
  simpa using this

/-- **The Haar premise is met**, in every dimension. -/
theorem haar_exists (n : ℕ) :
    IsProbabilityMeasure (haarRot n) ∧ Haar (haarRot n) (fun t => Unitary.linearIsometryEquiv t) ∧
      Measurable fun p : Rot n × Vec n => Unitary.linearIsometryEquiv p.1 p.2 := by
  refine ⟨inferInstance, fun Q => ⟨(· * Unitary.linearIsometryEquiv.symm Q), ?_, fun t => ?_⟩, ?_⟩
  · exact measurePreserving_mul_right (haarRot n) _
  · simp only
    rw [map_mul, MulEquiv.apply_symm_apply]
    rfl
  · have : Continuous fun p : Rot n × Vec n => ((p.1 : Rot n) : Vec n →L[ℝ] Vec n) p.2 :=
      (continuous_subtype_val.comp continuous_fst).clm_apply continuous_snd
    exact this.measurable

end Glaze.Witness
