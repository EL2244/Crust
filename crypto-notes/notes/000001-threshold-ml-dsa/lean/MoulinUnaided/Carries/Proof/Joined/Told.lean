import MoulinUnaided.Carries.Statement.Party
import MoulinUnaided.Proof.Joined.Told
/-! # A party of a batch ends with the public values that the replies tell -/
open _root_.Common Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness.Enter
open Classical Finset
variable {G : Setup} {α β : Type} {bs : List (Body G)}

variable {P : List (Body G) → α → Prop} {Q : List (Body G) → β → Prop}

attribute [local irreducible] Heeds family elt Quiet
theorem heeds_frontC (D : Scene G) (hL : D.L.Fits D.t) (ht : D.t.to = none) (j x m) :
    Heeds (fun bs F => Says D.L bs F.kept) [] (D.frontC j x m).run := by
  unfold Scene.frontC
  refine heeds_fly nofun fun r1 V _ => ?_
  dsimp only [liftM_eq]
  refine heeds_lift (quiet_six (Quiet.draw _)) fun ga => heeds_toss fun c => heeds_fly nofun fun r2 V _ => ?_
  dsimp only [liftM_eq]
  refine heeds_guard (heeds_lift (Quiet.unif _) fun u => heeds_lift (Quiet.family fun _ => Quiet.elt _ (Quiet.draw _)) fun pm => ?_)
  unfold Scene.productsC
  simp only [bind_assoc, pure_bind]
  refine heeds_guard (heeds_fly (by simp [ht]) fun r3 V h3 => heeds_guard ?_)
  exact (heeds_middle _ (by exact hL) j _ _ _ r3 h3 r1.body r2.body).bind fun l a h => heeds_pure h
theorem tells_partyC (D : Scene G) (hL : D.L.Fits D.t) (ht : D.t.to = none) (j x) : Tells D.L [] (D.partyC j x).run := by
  unfold Scene.partyC
  exact (heeds_frontC D hL ht j x _).bind fun l F h => heeds_lift (.secrets _ _) fun ⟨mw, me⟩ => heeds_back F h ..
end MoulinUnaided.Engine.Witness.Enter
