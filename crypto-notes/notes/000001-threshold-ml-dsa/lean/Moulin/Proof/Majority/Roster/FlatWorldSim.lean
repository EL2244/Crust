import Moulin.Proof.Majority.Roster.FlatBookBase
noncomputable section
namespace MoulinUnaided.Whole.Marking
open Classical Finset Function Shared.Games Common
open Moulin.Engine (Task)

theorem still {β : Type} {P : (Bool → β) → Prop} {t : Bool → β} (h : P t) (s : Bool) : P (update t s (t s)) := by rwa [update_eq_self]

end MoulinUnaided.Whole.Marking
