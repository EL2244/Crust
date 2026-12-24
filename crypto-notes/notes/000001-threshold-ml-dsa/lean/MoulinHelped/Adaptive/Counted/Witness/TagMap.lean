import MoulinHelped.Adaptive.Counted.Unread
/-! # The first reply after the commit point fixes the map and the sums of the tag test -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Counted.Witness
open Classical Shared.Games Moulin.Proof Common Front
variable {G : Setup} {α β : Type} {x : (OutputShares → Vals) × Vals}
theorem carries_bind {f : α → PostCommit G β} : ∀ {p : PostCommit G α}, Carries x p → (∀ a, Carries x (f a)) → Carries x (p >>= f)
  | .done a, _, hf => hf a
  | .fail, _, _ => trivial
  | .send _ _, h, hf => ⟨h.1, fun r l => carries_bind (h.2 r l) hf⟩
  | .ask _ _, h, hf => fun y => carries_bind (h y) hf
theorem carries_require (p : Prop) : Carries x (require p : PostCommit G Unit) := by unfold require; split_ifs <;> trivial
theorem carries_fitted (s f l) : Carries x (fitted s f l : PostCommit G _) := by unfold fitted; cases fit G.point s f l <;> trivial
theorem tag_map : TagMap := fun G t i => by
  refine ⟨fun sid no of => ⟨_, _, rfl, rfl, fun r l => ?_⟩, fun key ρ no => ⟨_, _, rfl, rfl, fun r l => ?_⟩,
    fun x => ⟨fun _ _ _ => ?_, fun _ _ _ => ⟨?_, ?_⟩⟩⟩
  all_goals try rw [PartySteps.bind]
  all_goals repeat' first
    | exact carries_require _ | exact carries_fitted .. | exact fun _ => trivial | trivial
    | exact ⟨fun _ _ _ _ e => by cases e <;> rfl, fun _ _ => trivial⟩ | refine carries_bind ?_ fun _ => ?_
end MoulinHelped.Adaptive.Counted.Witness
