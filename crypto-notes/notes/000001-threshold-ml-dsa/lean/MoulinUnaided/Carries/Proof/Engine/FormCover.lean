import Moulin.Proof.Engine.FormCover
import MoulinUnaided.Carries.Proof.Engine.FormCoverTwo
import MoulinUnaided.Carries.Proof.Engine.FormDef
import MoulinUnaided.Carries.Proof.Model.Rules
noncomputable section
namespace Moulin.Engine.Hiding
open Classical Finset Moulin.Engine.Hiding.Cover
open scoped ENNReal
variable {G : Setup} (D : Scene G) (j : Party G)

attribute [local irreducible] family elt hidden Scene.exchange Scene.finish opening toss Front.back Scene.frontC drawn secrets
theorem cover_oneC : Alike (whole D j fun D => D.partyC) (coverGameC D j false) := by
  unfold whole coverGameC
  simp only [source, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
  refine (drawn_override j _).trans ?_
  refine Alike.bind (.refl _) fun X => ?_
  unfold coverRunC
  refine Alike.bind (.refl _) fun x => ?_
  unfold Scene.partyC
  refine Alike.bind (.refl _) fun F => ?_
  refine Alike.trans (p' := toss >>= fun c => OptionT.lift (secrets j (.wide 3 0)) >>= fun r =>
    F.back j (override X x) (D.first (override X x)) r.1 r.2 (pure c)) ?_ ?_
  · exact Alike.pull quiet_toss _ fun ⟨mw, me⟩ => back_toss j F _ _ mw me
  refine Alike.bind (.refl _) fun c => ?_
  simp only [id, hintOn]
  rw [lift_map_bind]
  refine (masks_override j (.wide 3 0) fun r => F.back j (override X x) (D.first (override X x)) r.1 r.2 (pure c)).trans ?_
  refine Alike.bind (.refl _) fun g => ?_
  simp only [add_sub_cancel_left]
  exact Alike.refl _
theorem cover_twoC : Alike (whole D j (coveredRealC)) (coverGameC D j true) := by
  have hv : Quiet (OptionT.lift (drawCover (.around 3.2 0)) : Steps G _).run := quiet_lift (quiet_drawCover _)
  have hx : Quiet (OptionT.lift (drawn j) : Steps G _).run := quiet_lift (quiet_drawn j)
  let body (x : FirstDraws G) (v : Fin 86 → O) (k : Hidden strides) : Steps G (Kept G) := do
    let F ← D.frontC j (override k.known x) (D.first (override k.known x) (added D v))
    let c ← toss
    let g ← k.times 0 (challenge c.2.2)
    let r ← OptionT.lift (secrets j (.wide 3 0))
    F.back j (override k.known x) (D.first (override k.known x) (added D v)) (coverW (g - challenge c.2.2 • k.known) r.1)
      (coverE (g - challenge c.2.2 • k.known) r.2 - challenge c.2.2 • F.D.b (added D v)) (pure c)
  have h0 : whole D j (coveredRealC) = OptionT.lift (drawn j) >>= fun x =>
      OptionT.lift (drawCover (.around 3.2 0)) >>= fun v => covers >>= fun k => body x v k := by
    unfold whole coveredRealC Scene.coveredC
    refine bind_congr fun x => bind_congr fun v => bind_congr fun k => bind_congr fun F => bind_congr fun c => ?_
    exact bind_congr fun g => bind_congr fun ⟨mw, me⟩ => rfl
  have h1 : Alike (whole D j (coveredRealC)) (covers >>= fun k => OptionT.lift (drawCover (.around 3.2 0)) >>= fun v =>
      OptionT.lift (drawn j) >>= fun x => body x v k) := by
    rw [h0]
    refine (Alike.bind (.refl _) fun x => Alike.swap hv covers fun v k => body x v k).trans ?_
    refine (Alike.swap hx covers fun x k => OptionT.lift (drawCover (.around 3.2 0)) >>= fun v => body x v k).trans ?_
    exact Alike.bind (.refl _) fun k => Alike.swap hx _ fun x v => body x v k
  refine h1.trans ?_
  unfold coverGameC
  simp only [source, ↓reduceIte, bind_assoc, pure_bind, Nat.cast_one]
  refine Alike.bind (.refl _) fun k => Alike.bind (.refl _) fun v => ?_
  unfold coverRunC
  refine Alike.bind (.refl _) fun x => ?_
  show Alike (body x v k) (D.frontC j (override (k.known + (1 : ℤ) • v) x) (D.first (override (k.known + (1 : ℤ) • v) x)) >>= _)
  simp only [body, first_cover, front_overrideC, bind_map_left]
  refine Alike.bind_of (ends_frontC D j x _) fun F hF => ?_
  refine Alike.bind (.refl _) fun c => Alike.bind (.refl _) fun g => Alike.bind (.refl _) fun r => ?_
  rw [← added_congr hF]
  exact back_cover j F x _ k.known v g r.1 r.2 c
end Moulin.Engine.Hiding
