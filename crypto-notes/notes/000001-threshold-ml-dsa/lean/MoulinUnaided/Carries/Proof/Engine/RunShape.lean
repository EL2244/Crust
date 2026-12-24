import Moulin.Proof.Engine.RunShape
import MoulinUnaided.Carries.Statement.Party
open Common Common.Coin
noncomputable section
namespace Moulin.Engine
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {α β σ : Type}

variable (D : Scene G) (j : Party G) (x : FirstDraws G)
theorem first_memberC {y} (h : Next (D.partyC j x).run y) : ∃ k, y = .inr ({ body.ring := D.first x }, k) := by
  have : ∃ K, (D.partyC j x).run = .ask (.send { body.ring := D.first x }) K := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ := this
  rw [hK] at h; cases h; exact ⟨_, rfl⟩
theorem opens_memberC : Opens j True (D.partyC j x) := by
  unfold Scene.partyC Scene.frontC
  simp only [bind_assoc]
  refine opens_fly D j rfl fun r D' => ?_
  refine FliesOne.lift_bind (Quiet.family fun _ => Quiet.family fun _ => Quiet.elt _ (Quiet.draw _)) fun ga => ?_
  refine FliesOne.lift_bind (Quiet.unif _) fun c => ?_
  exact FliesOne.fly _ _ _ rfl _

theorem deaf_products_bindC (D : Scene G) (j : Party G) (y : (Fin 192 → O) × (Fin 192 → Cell → Fq)) (pr : Fin 3 → Fin 256 → ℤ)
    {f : Got G × Scene G → Steps G β} (hf : ∀ r r' D', f ({ r with rest := r' }, D') = f (r, D')) (hd : ∀ y, Deaf (f y).run) :
    Deaf (D.productsC j y pr >>= f).run := by
  unfold Scene.productsC
  simp only [bind_assoc]
  refine deaf_run_bind (deaf_guard _) fun _ => deaf_fly_bind _ _ _ _ (fun r r' D' => ?_) fun y => ?_
  · simp only [pure_bind]
    show (guard _ >>= fun _ => f _) = (guard _ >>= fun _ => f _)
    rw [hf]
  · exact deaf_run_bind (deaf_guard _) fun _ => by simp only [pure_bind]; exact hd _

attribute [local irreducible] family elt in
theorem deaf_memberC : Deaf (D.partyC j x).run := by
  unfold Scene.partyC Scene.frontC Front.back
  simp only [bind_assoc, pure_bind]
  refine deaf_fly_bind _ _ _ _ (fun _ _ _ => rfl) fun _ => ?_
  refine deaf_run_bind (deaf_quiet (Quiet.family fun _ => Quiet.family fun _ => Quiet.elt _ (Quiet.draw _))) fun _ => ?_
  refine deaf_run_bind (deaf_quiet (Quiet.unif _)) fun _ => ?_
  refine deaf_fly_bind _ _ _ _ (fun _ _ _ => rfl) fun _ => ?_
  refine deaf_run_bind (deaf_guard _) fun _ => ?_
  refine deaf_run_bind (deaf_quiet (Quiet.unif _)) fun _ => ?_
  refine deaf_run_bind (deaf_quiet (Quiet.family fun _ => Quiet.elt _ (Quiet.draw _))) fun _ => ?_
  refine deaf_products_bindC _ _ _ _ (fun _ _ _ => rfl) fun _ => ?_
  refine deaf_run_bind (deaf_middle _ _ _ _ _ _) fun _ => ?_
  refine deaf_run_bind (deaf_quiet (Quiet.secrets _ _)) fun _ => ?_
  refine deaf_run_bind (deaf_guard _) fun _ => ?_
  refine deaf_run_bind (deaf_quiet (Quiet.family fun _ => Quiet.family fun _ => Quiet.elt _ (Quiet.cube _))) fun _ => ?_
  refine deaf_run_bind (deaf_quiet (Quiet.family fun _ => Quiet.family fun _ => Quiet.elt _ (Quiet.draw _))) fun _ => ?_
  refine deaf_fly_bind _ _ _ _ (fun _ _ _ => rfl) fun _ => ?_
  refine deaf_run_bind (deaf_quiet (Quiet.unif _)) fun _ => ?_
  refine deaf_run_bind (deaf_opening _ _) fun _ => ?_
  refine deaf_run_bind (deaf_guard _) fun _ => ?_
  refine deaf_run_bind (deaf_finish _ _ _ _ _ _) fun _ => ?_
  exact .ret _
end Moulin.Engine
