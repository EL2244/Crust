import RimeCapped.Levers.Proof.Any.Front.Run
import RimeCapped.Levers.Proof.Any.Front.KeepsSane
import RimeCapped.Levers.Proof.Any.Front.StepCommit
import RimeCapped.Levers.Proof.Any.Front.StepOpen
import RimeCapped.Levers.Proof.Any.Front.StepRefine
import RimeCapped.Levers.Proof.Any.Front.StepReveal
import RimeCapped.Levers.Proof.Any.Front.StepSign
import RimeCapped.Levers.Proof.Any.Front.StepRespond
import RimeCapped.Levers.Proof.Any.Front.StepSmall
import RimeCapped.Levers.Proof.Any.Front.StepEnd
/-! # Any T of N: the direct game lies below the middle game -/
namespace RimeCapped.Levers.Any.Middle

theorem hide : Hide := hide_of keeps (fun _ _ _ _ _ _ m => match m with
  | .hash _ => step_hash _ | .ask _ => step_ask _ | .deal _ => step_deal _ | .name _ => step_name _ | .commit _ => step_commit _
  | .open .. => step_open _ _ _ _ _ | .refine .. => step_refine _ _ _ | .reveal .. => step_reveal _ _ _ | .sign .. => step_sign _ _ _
  | .respond .. => step_respond _ _ | .expire _ => step_expire _) fun _ _ _ _ _ => end_at
end RimeCapped.Levers.Any.Middle
