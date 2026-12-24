import MoulinHelped.Adaptive.Proof.LinkOldFirst
/-! # Lemmas of the static proof, for the relation with real tags -/
noncomputable section
variable [MoulinHelped.Adaptive.Bad] [MoulinHelped.Adaptive.Link.Side]
namespace MoulinHelped.Adaptive.Link
open Moulin.Proof.Box MoulinMajority
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal
variable {G : Setup} {g : Oracles} {w₀ w : World G} {s : State G} {ds : List (Due G)} {a : PrepRun G} {κ : PrepResult G} {I : SessionId G}
theorem drew_of_plain (hk : a.transcript.task.slots = 0) {l l' : List KeyState} {v v' : Party G → OutputShares}
    (h : let D := w.due a κ s; let no := w.committed.length; let C := D.plain no (w.of no) v
      (∃ aim π, ∃ u : Party G → Vals, v = w.added a κ aim π + fun j => Pi.single .wideMask (u j)) ∧ Widens a.transcript.task no l l' ∧
        ∃ γ, Hides g w s C γ 0 l' ∧ ∀ j ∈ (C.t.parties ∪ C.t.receivers) \ G.corrupt,
          fill C.t j (D.key j - vanishing C.t.committee j • C.t.fullKey l') (D.raw j + v' j) = C.E j - γ j) : Drew g w s a κ l l' v v' := by
  unfold Drew
  dsimp only
  rw [crowd_plain hk]
  exact h
theorem boxKey_after (t : Task G) : t.afterCommit.fullKey = t.fullKey := by
  rcases t with _ | ⟨S, key, K, _ | k, w⟩ | _ <;> rfl
end MoulinHelped.Adaptive.Link
