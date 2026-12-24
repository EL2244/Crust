import LargeTables.Proof.Wire.Counts
import LargeTables.Proof.Signer.Counts
import LargeTables.Proof.Signer.Sampled.Games

/-! # The calls of the forger around the translator -/
namespace LargeTables.Wire
open Common

theorem forgerCallsOnMessages : ForgerCallsOnMessages := by
  intro p R C C' Q μ A h h' m k hA
  have t := translatorCalls p R C C' Q _ A h h' m hA
  have s : (moving μ (translate C Q C' A)).Calls h (17 * m) m := by
    rw [Signer.Sampling.moving_eq]
    exact ⟨Signer.Sampling.calls_moving μ _ (fun _ _ _ => rfl) t.1, Signer.Sampling.calls_moving μ _ (fun _ _ _ => rfl) t.2.1,
      Signer.Sampling.calls_moving μ _ (fun _ _ _ => rfl) t.2.2⟩
  have := Signer.forgerCalls p C Q _ h (17 * m) m k s
  rwa [show h + 544 * (17 * m) = h + 9248 * m by omega] at this

end LargeTables.Wire
