import Common.Threshold.Proof.Rounds.Keys.Blames
import Common.Threshold.Proof.Rounds.Keys.Handover
import Common.Threshold.Proof.Rounds.Keys.Counts
import Common.Threshold.Proof.Rounds.Keys.After
import Common.Threshold.Proof.Rounds.Keys.ControlsBound
/-! # Key generation, resharing, adoption and signing meet the goals of blame, and five faults lose -/
namespace Common.Threshold.Rounds.Keys.Witness
theorem keys_blame : Blames := blames
theorem keys_blame_in_form : BlamesInForm := blamesInForm
theorem keys_rounds : Counts := counts
theorem keys_serve : Serves := serves
theorem story_in_order : StoryInOrder := storyInOrder
theorem story_served : StoryServed := by
  refine ⟨⟨1, ⟨fun j => (j.val + 1 : ℕ), by decide⟩, .pure 0⟩, by decide, by decide, fun mobile => ?_⟩
  exact serves _ _ 4 _ mobile {1} 0 _ 5 (storyInOrder _ _ 4 0 {1} _ _ 0 (by simp) (by simp) 5 (.inr le_rfl))
theorem story_served_after : StoryServedAfter := storyServedAfter
theorem keys_pass_on : ServesAfterHandover := servesAfterHandover
theorem no_key_fails : NoKeyFails := noKeyFails
theorem forgetful_loses : ForgetfulLoses := forgetfulLoses
theorem eager_loses : EagerLoses := eagerLoses
theorem trusting_loses : TrustingLoses := trustingLoses
theorem bound_loses : BoundLoses := boundLoses
end Common.Threshold.Rounds.Keys.Witness
