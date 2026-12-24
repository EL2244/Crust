import RimeCapped.Levers.Proof.Front.Top
import RimeCapped.Levers.Proof.Front.Link
import RimeCapped.Levers.Proof.Front.Run
import RimeCapped.Levers.Proof.Front.StepCommit
import RimeCapped.Levers.Proof.Front.StepOpen
import RimeCapped.Levers.Proof.Front.StepRefine
import RimeCapped.Levers.Proof.Front.StepReveal
import RimeCapped.Levers.Proof.Front.StepSign
import RimeCapped.Levers.Proof.Front.StepSmall
import RimeCapped.Levers.Proof.Front.StepEnd
/-! # Games 1, 3 and 5 -/
namespace RimeCapped.Levers
open Levers.Mid

theorem Mid.hide : Hide := hide_of (fun _ _ _ _ _ m => match m with
  | .hash _ => step_hash _ | .ask _ => step_ask _ | .deal _ => step_deal _ | .name _ => step_name _ | .commit => step_commit
  | .open .. => step_open _ _ _ _ | .refine .. => step_refine _ _ _ | .reveal .. => step_reveal _ _ _ | .sign .. => step_sign _ _
  | .respond .. => step_respond _ _ | .expire _ => step_expire _) fun _ _ _ _ => end_at
theorem frontStep : FrontStep := frontStep_of hide link
end RimeCapped.Levers
