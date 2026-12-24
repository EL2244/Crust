import LowerBounds.Cheaters.Proof.Links
/-! # A witness and a control for silence on a link

Two parties: the coordinator (`false`) asks in round 0, and party `true` answers once asked. `asked_met`: the premises
of `SilenceOnALink` hold, the honest run has the request and the answer, and in the world where party `true` is corrupt
the coordinator still sends its request. `cover_needed`: if no corrupt party holds an end of the link, nothing is cut
and the answer comes. -/
noncomputable section
namespace LowerBounds.Cheaters
open Classical Common

/-- The toy protocol. A state is the round and whether the party has been asked. -/
def askCode : Bool → Code Bool (ℕ × Prop) Unit Prop
  | false => ⟨fun s j => if s.1 = 0 ∧ j = true then some () else none, fun s _ => (s.1 + 1, s.2), fun _ => False⟩
  | true => ⟨fun s j => if s.2 ∧ j = false then some () else none,
      fun s m => (s.1 + 1, s.2 ∨ m false = some ()), fun s => s.2⟩

/-- Both start unasked at round 0. -/
def askStart : Bool → ℕ × Prop := fun _ => (0, False)

/-- The link from the coordinator to party `true`. -/
def askLink : Bool → Bool → Prop := fun a b => a = false ∧ b = true

theorem asked_met :
    (¬ (askStart true).2) ∧
    (∀ s m, ¬ s.2 → m false = none → ¬ ((askCode true).recv s m).2) ∧
    (∀ s j a, ¬ s.2 → (askCode true).send s j = some a → ¬ True) ∧
    sent askCode askStart 0 false true = some () ∧
    sent askCode askStart 1 true false = some () ∧
    sent (cut askCode askLink (· = true)) askStart 0 false true = some () := by
  refine ⟨by simp [askStart], fun s m hs hm => by simp [askCode, hs, hm], fun s j a hs h => by simp [askCode, hs] at h, ?_, ?_, ?_⟩
  · simp [sent, askCode, askStart, states]
  · simp [sent, askCode, askStart, states]
  · simp [sent, cut, askCode, askStart, states]

theorem cover_needed :
    sent (cut askCode askLink fun _ => False) askStart 1 true false = some () ∧
    sent (cut askCode askLink (· = true)) askStart 1 true false = none := by
  constructor
  · simp [sent, cut, askCode, askStart, states]
  · simp [sent, cut, askCode, askStart, states, Code.omit, askLink]

end LowerBounds.Cheaters
