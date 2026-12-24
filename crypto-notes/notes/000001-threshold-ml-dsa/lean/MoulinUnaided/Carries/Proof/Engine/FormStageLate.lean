import Moulin.Proof.Engine.FormStageLate
import MoulinUnaided.Carries.Proof.Engine.FormStageC
open Common
noncomputable section
namespace Moulin.Engine.Hiding
open Classical Finset
open scoped ENNReal
variable {G : Setup} (D : Scene G) (j : Party G)
attribute [local irreducible] poly co onCo family elt hidden Hidden.hint Scene.exchange Scene.productsC Scene.middle Scene.finish
  Scene.rest Scene.weigh Scene.J Scene.dot Scene.proj Scene.values uncell cell near cut pos cen challenge moved tau Scene.map
  Scene.b Scene.first covers toss opening Scene.dealing Scene.carried Scene.term Scene.keeps Scene.η Scene.ct Coin.unif nth Form.on Scene.pairs
attribute [local irreducible] midCC coreC cubes Ops.runC
theorem cubes_lateC (a : Draws G) (m : Field G → O) :
    Alike (cubes >>= fun w => D.exchange j 1 { body.ring := m } >>= fun r => afterCC j a m r w)
      (D.exchange j 1 { body.ring := m } >>= fun r => ifGood m r (tailCC r.2 j (padOf r.1.held) a m)) := by
  refine (Alike.swap quiet_cubes _ _).trans ((Alike.refl _).bind fun r => ?_)
  refine (ifGood_swap quiet_cubes m r _).trans (ifGood_congr m r fun R => ?_)
  refine (Alike.swap quiet_cubes _ _).trans ?_
  refine ((Alike.refl _).bind fun c => Alike.swap quiet_cubes _ _).trans ?_
  refine (Alike.swap quiet_toss _ _).trans (Alike.of_eq ?_)
  simp only [tailCC, lastC_eq]
attribute [local irreducible] Alike flat Accepts
theorem whole_onC (n : Fin 176 → O) (b : Fin 4 → O) (c : Fin 44 → O) :
    Alike (Ops.wholeC D ⟨id, hintOn n, hintOn b, hintOn c⟩ j n b c) (do
      let loose ← .lift drawLoose; let k ← covers; let u ← .lift flat
      let a : Draws G := ⟨n, b, c, loose, k, u⟩
      let r ← D.exchange j 1 { body.ring := a.msg D j }
      ifGood (a.msg D j) r (tailCC r.2 j (padOf r.1.held) a (a.msg D j))) := by
  unfold Ops.wholeC
  dsimp only [id]
  refine (Alike.refl _).bind fun loose => (Alike.refl _).bind fun k => ?_
  refine Alike.trans ?_ ((Alike.refl _).bind fun u => cubes_lateC D j _ _)
  refine Alike.trans ?_ (Alike.swap quiet_cubes _ _)
  rw [cubes_bind]
  refine (Alike.refl _).bind fun cuL => (Alike.refl _).bind fun cu => (Alike.refl _).bind fun _ => ?_
  refine (flat_two _).trans ((Alike.swap (quiet_lift quiet_flat) _ _).trans (Alike.of_eq ?_))
  refine bind_congr fun u' => bind_congr fun u => ?_
  rw [padded_padded]
  refine (run_eq_afterC D j ⟨n, b, c, loose, k, u⟩ _ (cuL, cu, padded u u')).trans ?_
  simp only [afterCC, coreC_padded]
  rfl
theorem game_realC : Alike (gameC D j false false false) (formCC D j) := by
  unfold gameC formCC draws sourceN sourceB sourceC source
  simp only [Bool.false_eq_true, if_false, bind_assoc, pure_bind]
  exact (Alike.refl _).bind fun n => (Alike.refl _).bind fun b => (Alike.refl _).bind fun c => whole_onC D j n b c
end Moulin.Engine.Hiding
