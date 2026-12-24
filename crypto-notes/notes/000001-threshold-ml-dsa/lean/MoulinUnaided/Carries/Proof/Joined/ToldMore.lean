import MoulinUnaided.Carries.Proof.Honest.EnterReply
import MoulinUnaided.Carries.Proof.Joined.Told
open _root_.Common Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness.Enter
open Classical Finset
variable {G : Setup} {α β : Type} {bs : List (Body G)}

variable {P : List (Body G) → α → Prop} {Q : List (Body G) → β → Prop}

attribute [local irreducible] Heeds family elt Quiet
theorem tells_crewC {D : Scene G} (hL : D.L.Fits D.t) (ht : D.t.to = none) {j} (hj : j ∈ D.t.old) : Tells D.L [] (crewC D j) := by
  rw [crewC, if_pos hj, liftM_eq]
  exact heeds_lift (Quiet.drawn j) (tells_partyC D hL ht j)
end MoulinUnaided.Engine.Witness.Enter
