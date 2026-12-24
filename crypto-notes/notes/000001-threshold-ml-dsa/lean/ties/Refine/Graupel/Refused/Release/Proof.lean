import Refine.Graupel.Refused.Release.Statement
import Refine.Graupel.Refused.Proof
import Refine.Graupel.Release
import Common.Threshold.Refused.Proof.Staged
/-! # The game with the record follows the swap -/
noncomputable section
namespace Refine.Graupel.Refused.Release.Proof
open Common Common.Threshold Common.Threshold.Refused Common.Threshold.Refused.Proof _root_.Graupel Function
open Refine.Graupel.Refused.Proof (deaf fin pass_swap)
variable (D : Deployment)
theorem follows (X) : Follows voidMove (fun x (g : Config (D.schemeWith (D.step X)) × List D.Last) =>
    (fun r => (r.1, r.2, D.lasts (D.step X) g.1 x r.1 ++ g.2)) <$> (D.modelWith (D.step X)).answer x g.1) fun s => (void s.1, s.2) := fun x s => by
  have u := follows_model (deaf D X) x s.1
  rcases x with z | ⟨i, run, (_ | _ | _ | _ | _) | x⟩ | i | ⟨c, x⟩
  all_goals
    refine (serve_call ..).trans ?_
    dsimp only
    rw [(serve_call ..).symm.trans u, ← comp_map, ← comp_map]
    rfl
theorem recorded_swap (X C A d) : D.recorded (D.step X) C (swapped D A) d =
    (fun r => (r.1, void r.2.1, r.2.2)) <$> D.recorded (D.step X) C A d := by
  unfold Deployment.recorded
  have e (v) : (swapped D A v).via (D.pass (D.step X)) = (swapBy voidMove).run (fun v => (A v).via (D.pass (D.step X))) v :=
    (pass_swap D _ (A v)).symm.trans (congrFun (swap_eq (S := D.schemeWith (D.step X)) fun u => (A u).via (D.pass (D.step X))) v)
  rw [e]
  have v := void_start (S := D.schemeWith (D.step X)) d.1 C.toList (fun i => D.machine (d.2 i).secrets) ()
  have := (follows D X).run (fun v => (A v).via (D.pass (D.step X))) (d.1, fun i => if i ∈ C then some (D.machine (d.2 i).secrets) else none)
    (⟨⟨d.1, C.toList.map .corrupt⟩, fun i => D.machine (d.2 i).secrets, ()⟩, [])
  dsimp only at this
  rw [v] at this
  exact this
theorem released (f p l) (w : Log (D.schemeWith f)) (y z) : D.Released f p l w.voided y z = D.Released f p l w y z := by
  funext c r
  simp only [Deployment.Released, fin, sign_voided]
theorem carries : Carries := fun D C A O => by
  constructor
  · refine congrArg (Env.fixed O).Pr (congrArg (_ >>= ·) (funext fun d => ?_))
    rw [recorded_swap, bind_map_left]
    rfl
  · refine Prog.Le.pr _ (Prog.Le.bind fun d => Prog.Le.bind fun r => ?_)
    simp only [Goal.voided, Model.forged, Model.valid, LawfulMonad.bind_assoc, pure_bind]
    exact Prog.Le.bind fun v => Prog.Le.ret fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, protects_voided b⟩, fun y z => by
      rw [released]; exact new_voided (c y z)⟩
theorem unforgeable : Unforgeable := fun D C ε A qH M a b c u => by
  simp only [fun O => (carries D C A O).1]
  exact Main.unforgeable_at_release D C ε _ qH M a b c fun v =>
    ⟨swap_prog (fun _ _ _ => rfl) (u v).1, swap_prog (fun _ _ _ => rfl) (u v).2⟩
end Refine.Graupel.Refused.Release.Proof
