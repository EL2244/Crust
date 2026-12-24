import Gyre.Async.Proof.Model.DealingWit
import Gyre.Async.Witness.Control.EndsBase

namespace Gyre.Async

namespace Wit

def planDead : Plan := ⟨fun _ => false, fun _ => false, fun _ => true⟩

def livePhases : List (St → List Ac) := [fun σ => [ar 0 (.showPts (ssE σ) (.w 0))]]

theorem live_run : playK (ctxE false planDead) (Faults.only .runNotLive) (toSignE ++ livePhases) State.init
    (fun σ => noLuckIn (ctxE false planDead) σ && keyB σ (ssE σ) (.w 0)) = true := by
  rw [BoxD.playK_steps]; decide +kernel

theorem dead_none {σ : St} {s : Sd} (pub : Pub ℕ Z) :
    ¬ (ctxE false planDead).Prescribed Faults.none σ s (.w 0) pub :=
  not_prescribed_attempt rfl (fun _ _ => by
    simp [Ctx.runsAttempt, Ctx.looseAttempt, Ctx.liveAttempts, ctxE, circE, planDead, Faults.none]) pub

theorem keyHidden_needs_live : (ctxE false planDead).Fails (Faults.only .runNotLive) (fun σ =>
    (ctxE false planDead).KeyHidden Faults.none σ) :=
  fails_of_run goodE preFreeE live_run fun _ h => not_keyHidden_of_sent h dead_none

end Wit

end Gyre.Async
