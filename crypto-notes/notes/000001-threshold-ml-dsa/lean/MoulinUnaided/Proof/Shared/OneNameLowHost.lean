import Moulin.Proof.Engine.Inner
import Moulin.Proof.Majority.End.AimFlow
import Moulin.Proof.Majority.Grant.MiddleWalk
import MoulinUnaided.Proof.Box.BaseRows
import MoulinUnaided.Whole.Crs
import MoulinUnaided.Whole.Pairwise.Prf
open MoulinUnaided.Whole.CrsLayer
noncomputable section
namespace MoulinUnaided.Whole.Parts.Sizes.Name
open Classical Shared.Games Common
open Moulin.Proof.Taken.Grant (Only)
open Moulin.Engine (Task Face Piece Act Move World Digest Rules)
open MoulinUnaided.Whole.SeedLayer (lower)
open MoulinUnaided.Whole.CrsLayer (Tell Telling Supply Written look opens layer)

section
variable {G : Moulin.Engine.Setup} {F : Face G} {ι X : Type} (D : Finset (Fin 256)) (name : Digest G → Piece) (gate : ℕ → ℕ)
  (nb : ℕ)
theorem only_reply {C : Tell F ι X → Prop} (free : ∀ y, (∀ m, y ≠ .move m) → (∀ j t s, y ≠ .start j t s) → C y)
    (seen : C (.move .look)) (audit : ∀ c, C (.move (.audit c))) (reply : ∀ c r h q, C (.move (.reply c r h q))) (draw c r h q)
    (u : Book G ι) :
    Only C (layer (X := X) D name gate nb draw (.move (.reply c r h q)) u) := by
  have seen : Only C (look : Telling F ι X _) := .call seen
  have opened (u : Book G ι) : Only C (opens c u : Telling F ι X _) := by
    unfold opens
    refine seen.bind fun _ => ?_
    dsimp only
    repeat' first | exact .pure _ | exact .call (free _ nofun nofun) | refine Only.map _ ?_ | refine Only.bind ?_ fun _ => ?_ | split
  simp only [layer]
  repeat' first
    | exact .pure _ | exact seen | exact opened _ | exact .call (audit _) | exact .call (reply ..)
    | exact .call (free _ nofun nofun) | refine Only.map _ ?_ | refine Only.bind ?_ fun _ => ?_ | split
end

end MoulinUnaided.Whole.Parts.Sizes.Name
