import MoulinUnaided.Carries.Statement.Party
import MoulinUnaided.Proof.EngineWitness.EnterObey
open _root_.Common Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness.Enter
open Classical Finset
variable {G : Setup} {α β γ : Type} {old : Prop} {es es' : List (Option Echo)}

attribute [local irreducible] Obeys family elt Quiet
variable {n : ℕ}
theorem obeys_frontC (ho : old) (D : Scene G) (hL : D.L.Fits D.t) (hP : Plain D.t D.L n) (j x m) :
    Obeys old (D.frontC j x m).run (early D.t n) fun rs F => Keeps rs F.kept := by
  unfold Scene.frontC
  refine obeys_fly (fun _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩) fun r1 V => ?_
  dsimp only [liftM_eq]
  refine obeys_lift (quiet_six (Quiet.draw _)) fun ga => obeys_toss fun c => ?_
  refine obeys_fly (fun _ => ⟨fun h => (h rfl).elim, fun h => by simp [ho] at h⟩) fun r2 V => ?_
  dsimp only [liftM_eq]
  refine obeys_guard (obeys_lift (Quiet.unif _) fun u => ?_)
  refine obeys_lift (Quiet.family fun _ => Quiet.elt _ (Quiet.draw _)) fun pm => ?_
  unfold Scene.productsC
  simp only [bind_assoc, pure_bind]
  refine obeys_guard (obeys_fly (fun _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩) fun r3 V => obeys_guard ?_)
  rw [← List.append_nil (List.replicate _ _ ++ _)]
  exact (obeys_middle ho _ (by exact hL) (by exact hP) j _ _ _ r3).bind fun rs a h => obeys_pure ⟨_, _, _, rfl, h⟩
theorem obeys_memberC (ho : old) (D : Scene G) (hL : D.L.Fits D.t) (hP : Plain D.t D.L n) (j x) :
    Obeys old (D.partyC j x).run (early D.t n ++ [none, some .three, none]) Keeps := by
  unfold Scene.partyC
  refine (obeys_frontC ho D hL hP j x _).bind fun rs F h => obeys_lift (.secrets _ _) fun ⟨mw, me⟩ => ?_
  dsimp only
  rw [← bind_pure (Front.back ..), ← List.append_nil [none, _, none]]
  refine (obeys_back ho F j x _ _ _).bind fun rs' a ha => obeys_pure ?_
  obtain ⟨r1, r2, rest, rfl, h1⟩ := h
  subst ha
  exact ⟨r1, r2, rest ++ (rs' ++ []), rfl, h1⟩
end MoulinUnaided.Engine.Witness.Enter
