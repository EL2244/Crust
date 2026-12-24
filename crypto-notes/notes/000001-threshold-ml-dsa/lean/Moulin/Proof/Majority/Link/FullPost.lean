import Moulin.Proof.Majority.End.AimFlow
import Moulin.Proof.Majority.Link.Full
import Moulin.Proof.Majority.Link.FullHost
open MoulinUnaided.Whole.CheckLayer MoulinUnaided.Whole.PadLayer
noncomputable section
namespace Moulin.Proof.Real.Full
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join Shared.Gauss.Tool
open Moulin.Engine (Task)
open Moulin.Engine.Maj.Full (Later Side Redraws Weighs Sighted)
open Moulin.Engine.Maj.Dig (merge Pairs)
open MoulinUnaided.Whole.PadLayer (Long)
open Moulin.Proof.Box (X)
variable {G : Setup} {α β γ : Type}

theorem up_zero : MoulinUnaided.Whole.CheckLayer.up (-(0 : Reading G)) = id := funext fun x => by cases x <;> simp [MoulinUnaided.Whole.CheckLayer.up, valued]
def Waved : Later (eng G) (Item G) → Option (Call G)
  | .net r j (.request ts m) => if j ∈ G.C then none else some (.net r j (.request ts m)) | .turn c x => some (.turn c x) | _ => none
theorem moved_eq {y : Later (eng G) (Item G)} {x} (h : Waved y = some x) (l : List (Request G)) (f : Request G → β) :
    Engine.Maj.Dig.moved wave y.deed (l.map f) = (MoulinUnaided.Whole.PadLayer.moved x l).map f := by
  rcases y with ⟨r, j, _ | _ | _ | _ | _ | _ | _ | _ | _⟩ | _ | _ <;> simp only [Waved] at h <;> try cases h
  · split at h <;> cases h; exact List.getLast?_map
  · exact List.getElem?_map
def weight : Low G → ℕ
  | .pass (.up ⟨.net _ _ y, _⟩) => if (wave y).isSome then 1 else 0 | .pass (.up ⟨.look, _⟩) | .pass (.up ⟨.relay .., _⟩) => 0
  | .pass _ => 1 | _ => 0
theorem trip_some {x m} {s : MoulinUnaided.Box.State G} {y} (h : trip x m s = some y) : m.isSome ∧ ∃ a ∈ MoulinUnaided.Whole.PadLayer.moved x s.requests, ∃ u ∈ s.runs[a.run]?,
    y.1 = (u.parties, a.run, a.seen) ∧ y.2.1 = a.party := by
  simp only [trip, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨a, ha, u, hu, _, rfl, _, -, rfl⟩ := h
  exact ⟨rfl, a, ha, u, hu, rfl, rfl⟩
end Moulin.Proof.Real.Full
