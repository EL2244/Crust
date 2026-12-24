import Gyre.Async.Witness.Control.EndsBase

namespace Gyre.Async

namespace Wit

def planVoided : Plan := ⟨fun _ => true, fun _ => true, fun _ => true⟩

def voidedPhases : List (St → List Ac) :=
  [fun σ => each fun a => [ar a (.showPts (ssE σ) (.w 0))],
    fun σ => (each fun a => [ar a (.showDec (ssE σ) (.w 0) [1, 2, 3] 1)]) ++ [ar 0 (.toKings (ssE σ) (.psi 0))]]

theorem voided_run : playK (ctxE false planVoided) (Faults.only .openVoided) (toSignE ++ voidedPhases)
    State.init (fun σ => noLuckIn (ctxE false planVoided) σ && keyB σ (ssE σ) (.psi 0)) = true := by
  decide +kernel

theorem voided_none {σ : St} {s : Sd} (pub : Pub ℕ Z) :
    ¬ (ctxE false planVoided).Prescribed Faults.none σ s (.psi 0) pub :=
  not_prescribed_attempt rfl (fun _ _ => by simp [Ctx.runsAttempt, Ctx.looseAttempt, Ctx.voided, ctxE, circE, planVoided, Faults.none]) pub

theorem keyHidden_needs_unvoided : (ctxE false planVoided).Fails (Faults.only .openVoided) (fun σ =>
    (ctxE false planVoided).KeyHidden Faults.none σ) :=
  fails_of_run goodE preFreeE voided_run fun _ h => not_keyHidden_of_sent h voided_none

end Wit

end Gyre.Async
