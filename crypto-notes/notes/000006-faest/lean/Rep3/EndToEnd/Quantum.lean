import Rep3.EndToEnd.QuantumBound
import Rep3.EndToEnd.Main
/-! The theorems of `Spec/QuantumComposition.lean`. (`quantumExtends` is in `QuantumBound.lean`.) -/
namespace Faest.Rep3.E2E

theorem quantumComposes : QuantumComposes := fun D M h hr _ _ _ _ hA strong _ hη =>
  QLift.composes D M h (ctrStep D M) (hybridStep D M) (toStatic D M h) hr hA strong hη

theorem quantumResources : QuantumResources := by
  intro D M _ A qh qr qs hA
  refine ⟨fun strong => QLift.shadow_atMost.1 ?_, fun pk =>
    (Static.QLift.bounded D.setup (QLift.bounded D M hA) (Q := qh + 2 * qr + D.qp) (fun t => ?_) pk).2⟩
  · rw [QLift.shadow_distinguisher]; exact distinguisher_atMost D M strong _
  · simp only [Static.qReduction, Scenario.budget]; split <;> split <;> omega

end Faest.Rep3.E2E
