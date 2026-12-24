import MoulinHelped.Adaptive.Proof.LinkOldPad
/-! # Lemmas of the static proof, for the relation with real tags -/
noncomputable section
variable [MoulinHelped.Adaptive.Bad] [MoulinHelped.Adaptive.Link.Side]
namespace MoulinHelped.Adaptive.Link
open MoulinHelped.Adaptive.UpBrief
open MoulinMajority
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinHelped.Adaptive.Brief (Flat)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {w : World G} {s s₂ : State G} {ds : List (Due G)} {γ : Gap G} {l l' : List Box.KeyState} {C : Crowd G}
  {key : KeyInfo} {a : OnlineRun G} {S : Finset (Party G)} {K : Size} {p q : Passed' G} {c : ℕ}
omit [Side] in
theorem sided_waits {cs} (Y : Sided g s cs γ l) {s' : State G} (e : s'.fast = { s.fast with waits := s'.fast.waits }) : Sided g s' cs γ l := by
  have Y' : Sided g { s with fast.waits := s'.fast.waits } cs γ l :=
    ⟨Y.extra, fun C hC S key K ht d u => let N := Y.noted C hC S key K ht d u; ⟨N.same, N.true, N.done⟩, Y.known⟩
  exact Y'.rise e .refl ⟨rfl, rfl⟩
theorem less_rise (r : Rises (G := G) l l') : s.down γ l = s.down γ l' := by simp only [State.down, fullKey, r.2.1]
theorem flew_less {f k v} {γ' : Gap G} (e : γ'.pts = γ.pts) : (s.down γ' l).flew c (a.less γ) f k v =
    ((s.flew c a f k v).1, (s.flew c a f k v).2.down γ' l) := by
  simp only [State.flew, State.down, List.map_set, OnlineRun.less, e]
theorem joined_same {s' : State G} (J : Joined g w s ds p γ l) (m : s.Later s') (e : s'.tags = s.tags) : Joined g w s' ds p γ l :=
  J.grow m fun _ _ _ _ hj _ => .inl (State.Tagged.more hj (e ▸ fun _ m => m))
end MoulinHelped.Adaptive.Link
