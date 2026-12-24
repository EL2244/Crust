import Moulin.Proof.Engine.FormStageZero
import MoulinUnaided.Carries.Proof.Engine.FormStageHard
import MoulinUnaided.Carries.Proof.Model.Rules
noncomputable section
namespace Moulin.Engine.Hiding
open Classical Finset
open scoped ENNReal
variable {G : Setup} (D : Scene G) (j : Party G)
attribute [local irreducible] poly co onCo family elt hidden Hidden.hint Scene.exchange Scene.productsC Scene.middle Scene.finish
  Scene.rest Scene.weigh Scene.J Scene.dot Scene.proj Scene.values uncell cell near cut pos cen challenge moved tau Scene.map
  Scene.b Scene.first covers toss opening Scene.dealing Scene.carried Scene.term Scene.keeps Scene.η Scene.ct Common.Coin.unif nth Form.on Scene.pairs
attribute [local irreducible] Ops.runC Ops.wholeC Accepts flat Scene.formedC fromHiddenC secrets drawn Alike

theorem staged_eqC (x : FirstDraws G) : stagedC 0 D j x = (do
    let r ← .lift (secrets j (.around 3.2 0))
    let e0 ← .lift (drawList 1 1 (.around 3.2 0)); let e1 ← .lift (drawList 1 1 (.around 3.2 0))
    let nz ← .lift (drawList 176 1 (.around 3.2 0))
    let _ : Field G → O ← .lift flat
    D.formedC (stageSamples D r.1 r.2 e0 e1 nz) j x) := by
  unfold stagedC
  refine bind_congr ?_
  rintro ⟨w, e⟩
  refine bind_congr fun e0 => bind_congr fun e1 => bind_congr fun nz => bind_congr fun u =>
    congrArg (fun y => D.formedC y j x) (funext fun f => ?_)
  rcases f with (_ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _
  case line.ua | line.ub | ct | ka | kb => exact if_pos (by decide)
  all_goals exact Eq.trans (b := 0) rfl rfl
theorem stage_zeroC : Alike (whole D j (stagedC 0)) (gameC D j true true true) := by
  have ql k d := quiet_lift (quiet_drawList (G := G) k d (.around 3.2 0))
  unfold whole gameC sourceN sourceB sourceC source
  simp only [staged_eqC, formed_eqC, if_true, bind_assoc, pure_bind, Nat.cast_one, one_smul, whole_fromC]
  refine (Alike.law (quiet_drawn j) quiet_drawLoose (·.loose) (loose_law j) fun loose => do
    let r ← .lift (secrets j (.around 3.2 0))
    let e0 ← .lift (drawList 1 1 (.around 3.2 0)); let e1 ← .lift (drawList 1 1 (.around 3.2 0))
    let nz ← .lift (drawList 176 1 (.around 3.2 0))
    let _ : Field G → O ← .lift flat
    let n ← hidden (fun _ : Fin 176 => 1) q (.wide 16 9062201101803) [0.0324, 0.0035, 0.0004]
    let b ← hidden (fun _ : Fin 4 => 1) 1 .small [0.0006, 0.0006, 0.0026, 0.0035]
    let c ← hidden (fun _ : Fin 44 => 16) 1 .small [0.0004, 0.0035]
    fromHiddenC D j n b c (stageSamples D r.1 r.2 e0 e1 nz) loose).trans ?_
  refine ((Alike.refl _).bind fun loose => ((Alike.refl _).bind fun r => (Alike.refl _).bind fun e0 =>
    (Alike.refl _).bind fun e1 => (Alike.refl _).bind fun nz => Alike.drop quiet_flat _).trans (hard_lists D j fun y => do
    let n ← hidden (fun _ : Fin 176 => 1) q (.wide 16 9062201101803) [0.0324, 0.0035, 0.0004]
    let b ← hidden (fun _ : Fin 4 => 1) 1 .small [0.0006, 0.0006, 0.0026, 0.0035]
    let c ← hidden (fun _ : Fin 44 => 16) 1 .small [0.0004, 0.0035]
    fromHiddenC D j n b c y loose)).trans ?_
  refine (Alike.pull (quiet_hidden _ _ _ _) _ fun loose => Alike.pull (quiet_hidden _ _ _ _) _ fun c =>
    Alike.pull (quiet_hidden _ _ _ _) _ fun b => Alike.swap (ql 176 1) _ _).trans ((Alike.refl _).bind fun hn => ?_)
  refine (Alike.pull (ql 176 1) _ fun loose => Alike.pull (ql 176 1) _ fun c => Alike.swap (ql 4 1) _ _).trans
    ((Alike.refl _).bind fun n => ?_)
  refine (Alike.pull (quiet_hidden _ _ _ _) _ fun loose => Alike.pull (quiet_hidden _ _ _ _) _ fun c =>
    Alike.swap (ql 4 1) _ _).trans ((Alike.refl _).bind fun hb => ?_)
  refine (Alike.pull (ql 4 1) _ fun loose => Alike.swap (ql 44 16) _ _).trans ((Alike.refl _).bind fun b => ?_)
  refine (Alike.pull (quiet_hidden _ _ _ _) _ fun loose => Alike.swap (ql 44 16) _ _).trans ((Alike.refl _).bind fun hc => ?_)
  exact Alike.swap (quiet_lift quiet_drawLoose) _ _
end Moulin.Engine.Hiding
