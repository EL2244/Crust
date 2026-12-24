import LowerBounds.Reject.Talk.Witness.Mldsa
import LowerBounds.Reject.Talk.Main
/-! # The key-free proof cannot be dropped -/
noncomputable section
namespace LowerBounds.Reject.Talk
open MeasureTheory

variable {D : Type} [MeasurableSpace D]

/-- At 17 parties with hard key parts, the protocol with no message that always passes meets every premise of the counts but
the key-free proof. So it has none at the error `2^-64`. -/
theorem control_shown (data : Measure D) [IsProbabilityMeasure data] (c : D → Fin 256 → ℤ) (hm : Measurable c)
    (hc : ∀ d, IsChallenge (c d)) :
    let P := silent (setting65 17 data c 6.3 1.41)
    P.Ok ∧ Mldsa65 P.toSetting ∧ P.pass = 1 ∧ ¬ P.KeyFree (1 / 2 ^ 64) := by
  set S := setting65 17 data c 6.3 1.41
  have h1 : (silent S).Ok := ⟨ok_setting65 hm, fun _ a => MeasurableSet.const (none = a),
    fun _ a => MeasurableSet.const (some 0 = a), fun _ _ m => MeasurableSet.const (true = m)⟩
  have h2 : Mldsa65 (silent S).toSetting := mldsa65_setting65 (by norm_num) hc
  have h3 : (silent S).pass = 1 := by
    have hc : ∀ j, IsProbabilityMeasure (S.coins j) := fun _ => inferInstanceAs (IsProbabilityMeasure uniform)
    have : IsProbabilityMeasure S.play := by unfold Setting.play; infer_instance
    have hd : IsProbabilityMeasure S.data := ‹IsProbabilityMeasure data›
    change ∫⁻ d, S.play _ ∂S.data = 1
    simp [passes_silent]
  refine ⟨h1, h2, h3, fun h => ?_⟩
  have := (attemptsMldsa65 D ℝ Bool).2.2 _ h1 h2 h
  rw [h3] at this
  norm_num at this

end LowerBounds.Reject.Talk
