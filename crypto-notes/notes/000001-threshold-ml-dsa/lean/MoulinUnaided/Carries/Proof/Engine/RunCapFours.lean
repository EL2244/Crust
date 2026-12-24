import Moulin.Proof.Engine.RunCapFours
import MoulinUnaided.Carries.Statement.Party
open Common.Coin
noncomputable section
namespace Moulin.Engine
open Classical Finset
variable {G : Setup} {α β : Type}
variable {a b n : ℕ}
variable (D : Scene G) (j : Party G) (x : FirstDraws G)
attribute [local irreducible] family elt in
theorem fours_memberC (h : D.L.Fits D.t) : Fours (D.partyC j x).run (if D.t.to.isSome then 1 else 0) := by
  unfold Scene.partyC Scene.frontC Front.back Scene.productsC
  simp only [bind_assoc, pure_bind]
  refine fours_fly0 _ _ _ (by nofun) fun _ => ?_
  refine fours_then (fours_quiet (Quiet.family fun _ => Quiet.family fun _ => Quiet.elt _ (Quiet.draw _))) fun _ => ?_
  refine fours_then (fours_quiet (Quiet.unif _)) fun _ => fours_fly0 _ _ _ (by nofun) fun _ => ?_
  refine fours_then (fours_guard _) fun _ => fours_then (fours_quiet (Quiet.unif _)) fun _ => ?_
  refine fours_then (fours_quiet (Quiet.family fun _ => Quiet.elt _ (Quiet.draw _))) fun _ => ?_
  refine fours_then (fours_guard _) fun _ => (fours_fly (n := 0) _ _ _ _ fun _ => ?_).weaken ?_
  · refine fours_then (fours_guard _) fun _ => fours_bind (b := 0) (fours_middle _ j (by exact h) _ _ _ _) fun _ => ?_
    refine fours_then (fours_quiet (Quiet.secrets _ _)) fun _ => fours_then (fours_guard _) fun _ => ?_
    refine fours_then (fours_quiet (Quiet.family fun _ => Quiet.family fun _ => Quiet.elt _ (Quiet.cube _))) fun _ => ?_
    refine fours_then (fours_quiet (Quiet.family fun _ => Quiet.family fun _ => Quiet.elt _ (Quiet.draw _))) fun _ => ?_
    refine fours_fly0 _ _ _ (by nofun) fun _ => fours_then (fours_quiet (Quiet.unif _)) fun _ => ?_
    refine fours_then (fours_opening (by nofun) _) fun _ => fours_then (fours_guard _) fun _ => ?_
    exact fours_then (fours_finish _ _ _ _ _ _) fun _ => .ret _ _
  · simp only [Scene.took]
    by_cases h1 : D.t.to.isSome <;> simp [h1]
end Moulin.Engine
