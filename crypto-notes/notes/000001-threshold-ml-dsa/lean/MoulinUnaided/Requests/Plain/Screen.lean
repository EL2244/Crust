import MoulinUnaided.Requests.Plain.Statement
/-! # The screen passes replies to a party that holds its keys toward honest peers -/
noncomputable section
namespace MoulinUnaided.Requests.Tries.Plain.Pins
open Common Common.Threshold Common.Channels Moulin Classical MoulinUnaided.Joined

/-- A run is ready if it has no honest peer, whatever keys are missing toward corrupt ones, and a reply to a ready run reaches the engine. -/
def Replies : Prop := ∀ Q (Z : Members) C R (T : Tools (Z.setup C R)) L n (K₀ X : Type) (κ : Capsule K₀) (σ : Slots) party (w : Known T σ) k,
  ((∀ y ∈ w.runs[k]?, ∀ j ∈ (y.2.old ∪ y.2.new).erase y.1, Z.card j ∈ C) → w.Ready k) ∧
  ∀ c r held sum tags, w.Ready k →
    let y : Asked Q T L n κ σ X := .inl (.ideal c (.inl (.engine (.inl (.reply k r held sum tags))))); Prod.fst <$> screen party y w = call y

theorem replies : Replies := fun Q Z C R T L n K₀ X κ σ party w k => by
  refine ⟨fun h y hy ns _ j hj hc => ?_, fun c r held sum tags h => ?_⟩
  · have := h y hy j hj
    simp [this] at hc
  · simp only [screen]
    rw [if_pos h]
    rfl
end MoulinUnaided.Requests.Tries.Plain.Pins
