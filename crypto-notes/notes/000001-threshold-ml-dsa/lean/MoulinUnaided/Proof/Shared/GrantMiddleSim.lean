import Moulin.Proof.Engine.Inner
import Moulin.Proof.Majority.Grant.MiddleWalk
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Committees.Grant.Engine
open Classical Finset _root_.Common
open Moulin.Engine (Setup)
open Moulin.Engine
open Moulin.Proof.Taken.Grant (Path)
variable {G : Setup} {F : Face G} {W α β : Type}

def begun (f : Moulin.Engine.Task G → Moulin.Engine.Task G) (wave : F.Q → List W) : Move F → List (W ⊕ Party G × Moulin.Engine.Task G)
  | .base y => (wave y).map .inl
  | .start j t => if t.to.isSome then [.inr (j, f t)] else []
  | _ => []

variable {S : Moulin.Engine.Top F → Prop}

theorem advanced (hd : ∀ x l, S (.draw x l)) (x) (p : PartyProg G β) : Moulin.Proof.Taken.Grant.Path S (advance (F := F) x p) fun _ => True := by
  induction p with
  | ret b => trivial
  | coin n f ih => exact ih
  | ask y f ih =>
    cases y
    exacts [⟨hd _ _, ih⟩, trivial]

end MoulinUnaided.Whole.Committees.Grant.Engine
