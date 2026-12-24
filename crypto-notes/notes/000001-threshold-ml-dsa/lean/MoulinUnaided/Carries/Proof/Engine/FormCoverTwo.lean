import Moulin.Proof.Engine.FormCoverTwo
import MoulinUnaided.Carries.Proof.Engine.FormEnds
noncomputable section
namespace Moulin.Engine.Hiding.Cover
open Classical Finset
open scoped ENNReal
variable {G : Setup} (D : Scene G) (j : Party G)

attribute [local irreducible] family elt hidden Scene.exchange Scene.finish opening toss drawn secrets
  pos cen poly onCo co upload six nth cut near cell uncell lift fold challenge
section
unseal nth
end
theorem front_overrideC (A : Fin 86 → O) (x : FirstDraws G) (m : Field G → O) :
    D.frontC j (override A x) m = (fun F => { F with w := coverW A F.w }) <$> D.frontC j x m := by
  unfold Scene.frontC
  simp only [map_bind, map_pure]
  refine bind_congr fun r1 => bind_congr fun ga => bind_congr fun c => bind_congr fun r2 => bind_congr fun _ => ?_
  refine bind_congr fun u => bind_congr fun pm => bind_congr fun r3 => bind_congr fun r4 => ?_
  refine congrArg pure ?_
  refine congrArg (fun w => (⟨_, _, w, _, _, _, _, _⟩ : Front G)) ?_
  funext p; cases p <;> rfl
theorem ends_frontC (x : FirstDraws G) (m : Field G → O) : Ends (fun F => F.D.s = D.s) (D.frontC j x m).run := by
  unfold Scene.frontC
  refine ends_bind (ends_fly D j 1 _) ?_
  rintro ⟨r1, D1⟩ h1
  refine ends_bind (ends_true _) fun ga _ => ends_bind (ends_true _) fun c _ => ends_bind (ends_fly D1 j 2 _) ?_
  rintro ⟨r2, D2⟩ h2
  refine ends_bind (ends_true _) fun _ _ => ends_bind (ends_true _) fun u _ => ends_bind (ends_true _) fun pm _ => ?_
  refine ends_bind (ends_productsC _ j _ _) ?_
  rintro ⟨r3, D3⟩ h3
  refine ends_bind (ends_middle _ j _ _ _ _) ?_
  rintro ⟨kept, D4⟩ h4
  have e1 : D1.s = D.s := (congrArg Scene.s h1 :)
  have e2 : D2.s = D1.s := (congrArg Scene.s h2 :)
  have e3 : D3.s = D2.s := (congrArg Scene.s h3 :)
  have e4 : D4.s = D3.s := (congrArg Scene.s h4 :)
  exact ends_pure (e4.trans (e3.trans (e2.trans e1)))
end Moulin.Engine.Hiding.Cover
