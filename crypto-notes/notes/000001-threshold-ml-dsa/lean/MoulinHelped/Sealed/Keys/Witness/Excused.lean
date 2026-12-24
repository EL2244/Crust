import MoulinHelped.Sealed.Keys.Layer
/-! # What the goal with key runs excuses -/
namespace MoulinHelped.Sealed.Keys
open Classical Finset MoulinMajority Common Common.Threshold
open MoulinHelped.Sessions (holding types)

/-- What the goal excuses is trivial at level 4 of the common game, counted at approval, for some stored sharing with this public key. The games on a real KEM have this goal too. -/
def ExcusedIsTrivial : Prop := ∀ (G : Setup) (W : Wire G) (w : Log (layered W)) key msg, (∀ j, w.Corrupt j ↔ j ∈ G.corrupt) → Excused w key msg →
  ∃ k, Stored w k ∧ (k.rho, k.t) = (key.rho, key.t) ∧ (model W).Trivial w w.Approved false (holding G Unit (formOf W).level [k] k) msg 4
theorem excused_is_trivial : ExcusedIsTrivial := fun G W w key msg bad ⟨k, S, ts, s, _, p, p', a, b, c⟩ => by
  have hon (h) (j : Party G) : (model W).Honest w h j ↔ j ∉ G.corrupt := by
    simp [Model.Honest, Log.Party, model, Model.static, bad]
  refine ⟨k, s, Prod.ext p p', ⟨holding G Unit (formOf W).level [k] k, S, msg, .attempts ts⟩, ⟨rfl, rfl⟩, ?_, fun j m u => c j (mem_sdiff.2 ⟨m, (hon _ j).1 u⟩), by simp⟩
  refine b.ge.trans (card_le_card fun j m => mem_filter.2 ⟨?_, ?_⟩)
  · have := a m; simp [Setup.members] at this; simp [holding, this]
  · by_cases x : j ∈ G.corrupt
    · exact .inr fun u => (hon _ j).1 u x
    · exact .inl (c j (mem_sdiff.2 ⟨m, x⟩))
end MoulinHelped.Sealed.Keys
