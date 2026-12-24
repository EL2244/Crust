import Gyre.Async.Witness.Control.EndsPast
import Gyre.Async.Witness.Control.MoreEndsBareOff

namespace Gyre.Async

namespace Wit

theorem bareVoided_run : playK ctxBare (Faults.only .openVoided) (toSignFour ++ attemptFour 2) State.init
    (fun σ => noLuckIn ctxBare σ && (keyB σ (ssFour σ) (.psi 2) && readsKeyFour σ 2)) = true := by
  decide +kernel

theorem keyHidden_needs_unvoidedMask : ctxBare.Fails (Faults.only .openVoided) (ctxBare.KeyHidden Faults.none) :=
  fails_of_run goodBare preFreeBare bareVoided_run fun _ h =>
    not_keyHidden_of_sent (Bool.and_eq_true_iff.1 h).1 (not_prescribed_attempt rfl fun _ _ => by
      simp [Ctx.runsAttempt, Ctx.looseAttempt, Ctx.voided, ctxBare, circBare, circE, planBare, Faults.none])

theorem bareRejected_run : playK ctxBare (Faults.only .showRejected)
    (toSignFour ++ attemptSetTests ssFour [0] ++ (showingStep ssFour (.lam 0) 1).take 1) State.init
    (fun σ => noLuckIn ctxBare σ && (keyB σ (ssFour σ) (.lam 0) && readsEight σ 0)) = true := by
  decide +kernel

theorem keyHidden_needs_acceptedMask : ctxBare.Fails (Faults.only .showRejected) (ctxBare.KeyHidden Faults.none) :=
  fails_of_run goodBare preFreeBare bareRejected_run fun _ h =>
    not_keyHidden_of_sent (Bool.and_eq_true_iff.1 h).1 (not_prescribed_attempt rfl fun _ _ => by
      simp [Ctx.runsAttempt, Ctx.looseAttempt, Ctx.picked, Ctx.accepted, ctxBare, circBare, circE, planBare, Faults.none])

end Wit

end Gyre.Async
