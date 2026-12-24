import Ml87.Glaze.Moulin.Proof.Engine.FormLaw
import Ml87.Glaze.Moulin.Proof.Engine.FormStageC
-- A copy of `Moulin.Proof.Engine.FormStageLate`, cut to what is used here, with no constant changed.
open Common
noncomputable section
namespace Moulin.Engine.Hiding
open Classical Finset
open scoped ENNReal
variable {G : Setup} (D : Scene G) (j : Party G)
attribute [local irreducible] poly co onCo family elt hidden Hidden.hint Scene.exchange Scene.products Scene.middle Scene.finish
  Scene.rest Scene.weigh Scene.J Scene.dot Scene.proj Scene.values uncell cell near cut pos cen challenge moved tau Scene.map
  Scene.b Scene.first covers toss opening Scene.dealing Scene.back Scene.η Scene.ct Coin.unif nth Form.on Scene.pairs
attribute [local irreducible] midC coreC cubes Ops.run
theorem ifGood_swap {α : Type} {q : Steps G α} (hq : Quiet q.run) (m : Field G → O) (r : Got G × Scene G)
    (f : α → (Slot G → O) → Steps G (Kept G)) :
    Alike (q >>= fun w => ifGood m r (f w)) (ifGood m r fun R => q >>= fun w => f w R) := by
  unfold ifGood
  cases r.1.rest with
  | none =>
    intro σ h _ s g
    show worth true h (q >>= fun _ => failure) s g = worth true h failure s g
    simp only [worth_bind, worth_failure]
    simp only [worth, mean]
    refine ENNReal.tsum_eq_zero.2 fun ⟨o, _⟩ => ?_
    cases o <;> simp
  | some keys => exact Alike.swap hq _ _
theorem ifGood_congr (m : Field G → O) (r : Got G × Scene G) {f f' : (Slot G → O) → Steps G (Kept G)}
    (h : ∀ R, Alike (f R) (f' R)) : Alike (ifGood m r f) (ifGood m r f') := by
  unfold ifGood
  cases r.1.rest with
  | none => exact .refl _
  | some keys => exact (Alike.refl _).bind fun _ => h _
theorem cubes_late (a : Draws G) (m : Field G → O) :
    Alike (cubes >>= fun w => D.exchange j 1 { body.ring := m } >>= fun r => afterC j a m r w)
      (D.exchange j 1 { body.ring := m } >>= fun r => ifGood m r (tailC r.2 j (padOf r.1.held) a m)) := by
  refine (Alike.swap quiet_cubes _ _).trans ((Alike.refl _).bind fun r => ?_)
  refine (ifGood_swap quiet_cubes m r _).trans (ifGood_congr m r fun R => ?_)
  refine (Alike.swap quiet_cubes _ _).trans ?_
  refine ((Alike.refl _).bind fun c => Alike.swap quiet_cubes _ _).trans ?_
  refine (Alike.swap quiet_toss _ _).trans (Alike.of_eq ?_)
  simp only [tailC, lastC_eq]
theorem padded_padded (u u' y : Field G → O) : padded (padded u u') y = padded u y := by
  funext f; rcases f with (_ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;> rfl
theorem coreC_padded (a : Draws G) (m : Field G → O) (R : Slot G → O) (t : Mid G) (c : Coins G) cuL cu (u u' : Field G → O) :
    coreC j a m R t c (cuL, cu, padded u u') = coreC j a m R t c (cuL, cu, u') := by
  unfold coreC; rfl
theorem lift_pure' {α : Type} (a : α) : (OptionT.lift (pure a) : Steps G α) = pure a := rfl
theorem lift_bind' {α β : Type} (p : PartyProg G α) (f : α → PartyProg G β) :
    (OptionT.lift (p >>= f) : Steps G β) = OptionT.lift p >>= fun a => OptionT.lift (f a) := by
  apply OptionT.ext; simp
theorem flat_two {α : Type} (f : (Field G → O) → Steps G α) :
    Alike (OptionT.lift flat >>= f) (OptionT.lift flat >>= fun u => OptionT.lift flat >>= fun u' => f (padded u u')) := by
  have h := Alike.law (G := G) (quiet_flat.bind fun u => quiet_flat.bind fun u' => Quiet.pure (padded u u')) quiet_flat id
    (by rw [PMF.map_id]; exact flat_split.symm) f
  refine h.symm.trans (Alike.of_eq ?_)
  simp only [lift_bind', lift_pure', bind_assoc, pure_bind, id]
attribute [local irreducible] Alike flat Accepts
theorem whole_on (n : Fin 176 → O) (b : Fin 4 → O) (c : Fin 44 → O) :
    Alike (Ops.whole D ⟨id, hintOn n, hintOn b, hintOn c⟩ j n b c) (do
      let loose ← .lift drawLoose; let k ← covers; let u ← .lift flat
      let a : Draws G := ⟨n, b, c, loose, k, u⟩
      let r ← D.exchange j 1 { body.ring := a.msg D j }
      ifGood (a.msg D j) r (tailC r.2 j (padOf r.1.held) a (a.msg D j))) := by
  unfold Ops.whole
  dsimp only [id]
  refine (Alike.refl _).bind fun loose => (Alike.refl _).bind fun k => ?_
  refine Alike.trans ?_ ((Alike.refl _).bind fun u => cubes_late D j _ _)
  refine Alike.trans ?_ (Alike.swap quiet_cubes _ _)
  rw [cubes_bind]
  refine (Alike.refl _).bind fun cuL => (Alike.refl _).bind fun cu => (Alike.refl _).bind fun _ => ?_
  refine (flat_two _).trans ((Alike.swap (quiet_lift quiet_flat) _ _).trans (Alike.of_eq ?_))
  refine bind_congr fun u' => bind_congr fun u => ?_
  rw [padded_padded]
  refine (run_eq_after D j ⟨n, b, c, loose, k, u⟩ _ (cuL, cu, padded u u')).trans ?_
  simp only [afterC, coreC_padded]
  rfl
theorem game_real : Alike (game D j false false false) (formC D j) := by
  unfold game formC draws sourceN sourceB sourceC source
  simp only [Bool.false_eq_true, if_false, bind_assoc, pure_bind]
  exact (Alike.refl _).bind fun n => (Alike.refl _).bind fun b => (Alike.refl _).bind fun c => whole_on D j n b c
end Moulin.Engine.Hiding
