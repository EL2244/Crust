import MoulinCores.Proof.Joined.Second
import MoulinCores.Proof.Joined.FirstKind
import MoulinCores.Proof.Sampled.Game

/-! # The calls of the joined forgers -/
namespace MoulinCores
open Common Joined

theorem joinedCounts (h₁ : ForgerCalls) (h₂ : Wire.TranslatorCalls) (h₃ : Wire.First.TranslatorCalls) : JoinedCounts := by
  intro p C C' N h h' m k
  refine ⟨fun A c => h₁ p C N _ _ _ ⟨Sampled.calls_moving _ _ (fun _ _ => rfl) (calls_feigning fun w => (c w).1),
    Sampled.calls_moving _ _ (fun _ _ => rfl) (calls_feigning fun w => (c w).2)⟩ k, fun R => ⟨fun A c => ?_, fun panel A c => ?_⟩⟩
  · rw [show h + 12 * m = h + 4 * m + 4 * (2 * m) by omega]
    exact h₁ p C N _ _ _ (h₂ p R C C' N _ _ h h' m
      ⟨Second.calls_moving _ (fun _ _ _ _ => rfl) (calls_feigning fun w => (c w).1),
        Second.calls_moving _ (fun _ _ _ _ => rfl) (calls_feigning fun w => (c w).2.1),
        Second.calls_moving _ (fun _ _ _ _ => rfl) (calls_feigning fun w => (c w).2.2)⟩) k
  · rw [show h + 8 * m = h + 4 * m + 4 * m by omega]
    exact h₁ p C N _ _ _ (h₃ p R panel C C' N _ _ h h' m
      ⟨FirstKind.calls_moving _ (fun _ _ _ _ _ => rfl) (calls_feigning fun w => (c w).1),
        FirstKind.calls_moving _ (fun _ _ _ _ _ => rfl) (calls_feigning fun w => (c w).2.1),
        FirstKind.calls_moving _ (fun _ _ _ _ _ => rfl) (calls_feigning fun w => (c w).2.2)⟩) k

end MoulinCores
