import Moulin.Proof.Engine.FormEnds
import MoulinUnaided.Carries.Proof.Engine.FormProg
open Common Shared.Circuit Moulin.Base
noncomputable section
namespace Moulin.Engine.Hiding
open Classical Finset
open scoped ENNReal
variable {G : Setup} {α β : Type} {c e : ℝ≥0∞} (D : Scene G) (j : Party G)

theorem ends_productsC (y : (Fin 192 → O) × (Fin 192 → Cell → Fq)) (pr : Fin 3 → Fin 256 → ℤ) :
    Ends (fun r => r.2 = after D 3 r.1) (D.productsC j y pr).run :=
  ends_bind (ends_true _) fun _ _ => ends_bind (ends_fly D j 3 _) fun _ hr => ends_bind (ends_true _) fun _ _ => ends_pure hr
attribute [local irreducible] Scene.shows opening toss Ends
theorem ends_midBC (hL : D.L.Fits D.t) {pad : O} (x : FirstDraws G) (getYm : Steps G (Fin 3 → Fin 256 → ℤ)) :
    Ends (fun t => Later D t.D ∧ Lanes t.D) (midBC D j pad x getYm).run := by
  unfold midBC
  refine ends_bind (ends_true _) fun g _ => ends_bind (ends_true _) fun c _ => ends_bind (ends_fly D j 2 _) ?_
  rintro ⟨r2, D2⟩ (rfl : D2 = after D 2 r2)
  refine ends_bind (ends_true _) fun _ _ => ends_bind (ends_true _) fun ym _ => ends_bind (ends_true _) fun u _ =>
    ends_bind (ends_true _) fun pm _ => ends_bind (ends_productsC _ j _ _) ?_
  rintro ⟨r3, D3⟩ (rfl : D3 = after _ 3 r3)
  refine ends_bind ((ends_middle _ j _ _ _ _).and (ends_lanes _ j (by exact hL) _ _ _ _)) fun x hx => ends_pure ⟨?_, hx.2⟩
  rw [show x.2 = _ from hx.1]
  exact ⟨rfl, rfl, rfl, fun f hf => by simp only [after, hf]; rfl⟩

end Moulin.Engine.Hiding
