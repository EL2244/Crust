import Gyre.Async.Witness.Control.EndsBase

namespace Gyre.Async

namespace Wit

def planRejected : Plan := ⟨fun _ => true, fun _ => false, fun _ => false⟩

def rejectedPhases : List (St → List Ac) :=
  attemptSetTests ssE [0, 1] ++ [fun σ => [ar 0 (.showPts (ssE σ) (.lam 0))]]

theorem rejected_run : playK (ctxE false planRejected) (Faults.only .showRejected) (toSignE ++ rejectedPhases)
    State.init (fun σ => noLuckIn (ctxE false planRejected) σ && keyB σ (ssE σ) (.lam 0)) = true := by
  decide +kernel

theorem rejected_none {σ : St} {s : Sd} (pub : Pub ℕ Z) :
    ¬ (ctxE false planRejected).Prescribed Faults.none σ s (.lam 0) pub :=
  not_prescribed_attempt rfl (fun _ _ => by
    simp [Ctx.runsAttempt, Ctx.looseAttempt, Ctx.picked, Ctx.accepted, ctxE, circE, planRejected, Faults.none]) pub

theorem keyHidden_needs_accepted : (ctxE false planRejected).Fails (Faults.only .showRejected) (fun σ =>
    (ctxE false planRejected).KeyHidden Faults.none σ) :=
  fails_of_run goodE preFreeE rejected_run fun _ h => not_keyHidden_of_sent h rejected_none

end Wit

end Gyre.Async
