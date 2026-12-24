import MoulinMajority.Sealed.Keys.OwnKey.Statement
/-! # What the goals with key runs excuse, over ideal channels

The games on bytes have their own goals, and claims of this form in their folders of witnesses. -/
namespace MoulinMajority.Sealed.Keys
open Classical Finset Common Common.Threshold
open MoulinMajority.Sessions (holding types)

/-- What the goals excuse is trivial at level 4 of the common game, in the form that is not exact, counted at approval, for some stored sharing of this key generation, with this public key in the
goal of `OwnKey`. -/
def ExcusedIsTrivial : Prop := ∀ (G : Setup) (W : Wire G) (w : Log (layered W)) key msg, (∀ j, w.Corrupt j ↔ j ∈ G.corrupt) →
  let T (k : KeyInfo) := Stored w k ∧ k.keyNo = key.keyNo ∧ (model W).Trivial w w.Approved false (holding G Unit (formOf W).level [k] k) msg 4
  (Excused w key msg → ∃ k, T k) ∧ (ExcusedHere w key msg → ∃ k, T k ∧ (k.rho, k.t) = (key.rho, key.t))
theorem excused_is_trivial : ExcusedIsTrivial := fun G W w key msg bad => by
  have hon (h) (j : Party G) : (model W).Honest w h j ↔ j ∉ G.corrupt := by
    simp [Model.Honest, Log.Party, model, Model.static, bad]
  have one {k : KeyInfo} {S ts} (a : S ⊆ G.members k.committee) (b : G.threshold k.committee ≤ #S)
      (c : ∀ j ∈ S \ G.corrupt, w.Approved j ⟨holding G Unit (formOf W).level [k] k, S, msg, .attempts ts⟩) :
      (model W).Trivial w w.Approved false (holding G Unit (formOf W).level [k] k) msg 4 := by
    refine ⟨⟨holding G Unit (formOf W).level [k] k, S, msg, .attempts ts⟩, ⟨rfl, rfl⟩, ?_, fun j m u => c j (mem_sdiff.2 ⟨m, (hon _ j).1 u⟩), by simp⟩
    refine b.trans (card_le_card fun j m => mem_filter.2 ⟨?_, ?_⟩)
    · have := a m; simp [Setup.members] at this; simp [holding, this]
    · by_cases x : j ∈ G.corrupt
      · exact .inr fun u => (hon _ j).1 u x
      · exact .inl (c j (mem_sdiff.2 ⟨m, x⟩))
  exact ⟨fun ⟨k, _, _, s, n, a, b, c⟩ => ⟨k, s, n, one a b c⟩, fun ⟨k, _, _, s, n, p, a, b, c⟩ => ⟨k, ⟨s, n, one a b c⟩, p⟩⟩
end MoulinMajority.Sealed.Keys
