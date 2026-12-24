import Gyre.Async.Witness.Control.EndsPast
import Gyre.Async.Witness.Control.MoreEndsBareOff

namespace Gyre.Async

namespace Wit

theorem bareLive_run : playK ctxBare (Faults.only .runNotLive) (toSignFour ++ attemptFour 3) State.init
    (fun σ => noLuckIn ctxBare σ && (keyB σ (ssFour σ) (.psi 3) && readsKeyFour σ 3)) = true := by
  decide +kernel

theorem keyHidden_needs_liveMask : ctxBare.Fails (Faults.only .runNotLive) (ctxBare.KeyHidden Faults.none) :=
  fails_of_run goodBare preFreeBare bareLive_run fun _ h =>
    not_keyHidden_of_sent (Bool.and_eq_true_iff.1 h).1 (not_prescribed_attempt rfl fun _ _ => by
      simp [Ctx.runsAttempt, Ctx.looseAttempt, Ctx.liveAttempts, ctxBare, circBare, circE, planBare, Faults.none])

end Wit

end Gyre.Async
