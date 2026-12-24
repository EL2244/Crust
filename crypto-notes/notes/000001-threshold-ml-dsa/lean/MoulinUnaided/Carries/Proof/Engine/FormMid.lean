import Moulin.Proof.Engine.FormMid
import MoulinUnaided.Carries.Proof.Engine.FormAlgMid
import MoulinUnaided.Carries.Proof.Engine.FormEnds
noncomputable section
namespace Moulin.Engine.Hiding
open Classical Finset
open scoped ENNReal
variable {G : Setup} (D : Scene G) (j : Party G)

attribute [local irreducible] poly co onCo family elt hidden Scene.exchange Scene.productsC Scene.middle Scene.J Scene.dot
  Scene.proj Scene.values uncell cell near cut toss Scene.dealing Scene.carried Scene.term Scene.keeps Common.Coin.unif nth koOwn ko big wp cr cross res shares view
  keyed ow hm mixed slot drawYm
theorem mid_alikeC {pad : O} {a : Draws G} {m : Field G → O} {R : Slot G → O} (h : Read D j a m R) :
    Alike ((·.hinted j a R) <$> midBC D j pad (a.sec j) (.lift drawYm)) (midCC D j pad a R) := by
  unfold midBC midCC
  dsimp only
  rw [map_bind, hintOn_bind]
  refine (Alike.refl _).bind fun g => ?_
  rw [map_bind]
  refine (Alike.refl _).bind fun c1 => ?_
  rw [map_bind]
  simp only [fun r => cut_congr 41 ((ko_eq h g r).add (Cong.refl QK pad))]
  refine Alike.bind_of (ends_fly D j 2 _) ?_
  rintro ⟨r2, D2⟩ h2
  obtain rfl : D2 = after D 2 r2 := h2
  dsimp only
  rw [map_bind]
  refine (Alike.refl _).bind fun _ => ?_
  generalize hD : Scene.mk (after D 2 r2).s (after D 2 r2).t (after D 2 r2).L (after D 2 r2).V r2.coin.1 (after D 2 r2).c2
    (after D 2 r2).lane = D'
  have h' : Read D' j a m R := hD ▸ h.later ⟨rfl, rfl, rfl, fun f hf => if_neg (by omega)⟩
  rw [show shares D (a.sec j) = shares D' (a.sec j) by subst hD; unfold shares; rfl]
  rw [map_bind]
  refine (Alike.same_law quiet_drawYm (.bind (.family fun _ => .draw _) fun _ => .bind (.family fun _ => .draw _) fun _ =>
    .bind (.family fun _ => .draw _) fun _ => .pure _) ym_law _).trans ?_
  simp only [lift_bind, lift_pure, bind_assoc, pure_bind]
  refine .trans ((Alike.refl _).bind fun y0 => ?_) (ints_bind _ _ _ _ _ _).symm
  refine .trans ((Alike.refl _).bind fun y1 => ?_) (ints_bind _ _ _ _ _ _).symm
  refine .trans ((Alike.refl _).bind fun y2 => ?_) (ints_bind _ _ _ _ _ _).symm
  rw [hintOn_bind]
  simp only [map_bind]
  refine (Alike.swap (quiet_lift (Quiet.unif _)) _ _).trans ((Alike.refl _).bind fun pm => ?_)
  refine .trans ((Alike.refl _).bind fun u => .of_eq ?_)
    (Alike.unif (Equiv.subLeft fun p c => D'.values (shares D' (a.sec j)) R (.inr (p, c))) _)
  refine (bind_congr_of (ends_productsC D' j _ _) ?_).trans
    (bind_both ((products_congrC D' j (fun _ => term_form h' g pm) (fun p c _ => congrFun₂ (slots_form h' g u pm) p c) _).trans
      (by rw [proj_eq]; rfl)) fun _ => rfl)
  rintro ⟨r3, D3⟩ h3
  obtain rfl : D3 = after D' 3 r3 := h3
  refine (bind_congr_of (ends_middle _ j _ _ _ _) ?_).trans (bind_both (congrArg (fun v => Scene.middle _ j
    (Sum.elim _ (Scene.keeps _ j v r3)) _ _ _) (slots_form h' g u pm)) fun _ => rfl)
  · rintro ⟨kept, D4⟩ h4
    dsimp only at h4
    rw [map_pure, Mid.hinted]
    dsimp only
    rw [show D4.proj (view D4 (a.sec j)) = D'.proj (view D' (a.sec j)) by rw [h4]; unfold Scene.proj view; rfl, proj_eq]
    rfl
end Moulin.Engine.Hiding
