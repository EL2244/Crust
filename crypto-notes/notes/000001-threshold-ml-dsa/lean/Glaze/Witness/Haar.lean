import Glaze.Main

/-! # Glaze: the Haar premise can be met

The coin's rotation in `ForcedDirection`, `ForcedScore` and `Cheaters` is taken to be Haar: its law is unchanged by
multiplication on the right with a fixed rotation. This file shows that such a law exists in every dimension, the `257` of `proofs/glaze.md` among them: the
unitary operators on `ℝ^n` form a compact group, its Haar measure is invariant on both sides,
and each unitary operator is a linear isometry. So the premises of those claims can be met at real parameters. -/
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

/-- At the dimension of `proofs/glaze.md`: a Haar rotation of `ℝ^{257}`. -/
example : Haar (haarRot 257) (fun t => Unitary.linearIsometryEquiv t) := (haar_exists 257).2.1

/-- At sample values near those of `proofs/glaze.md` (Table 3, Lemma 3) `Cheaters` applies: a Haar rotation of `ℝ^{257}`, two shifted indices of length 32, a length
`B = 0.1`, the tolerance `0.004` and weights up to `1 + 5/2^{12}`. The premises on the rotation are met; those on ends, directions, keys, weights and `f` are assumed. -/
example (m : ℕ) (lo hi : ZMod 32 × ZMod 32 → ℝ) (hlh : ∀ j, 0 ≤ lo j ∧ lo j ≤ hi j) (dir key : Fin m → Vec 257)
    (hdk : ∀ i, ‖dir i‖ = 1 ∧ ‖key i‖ = 1 / 10) (idx : Fin m → ZMod 32 × ZMod 32) (β : Fin m → ℝ)
    (hβ : ∀ i, 0 ≤ β i ∧ β i ≤ 1 + 5 / 4096) (f : ℝ → ℝ) (hf : ConvexOn ℝ Set.univ f) : True := by
  have := cheaters' 256 m (Rot 257) (haarRot 257) (fun t => Unitary.linearIsometryEquiv t) (ZMod 32 × ZMod 32) lo hi
    (1 / 10) (4 / 1000) (1 + 5 / 4096) dir key idx β f (haar_exists 257).2.1 (haar_exists 257).2.2 (by norm_num) hlh
    hdk hβ hf
  trivial

end Glaze.Witness
