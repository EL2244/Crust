import Gyre.Async.Proof.Lemmas.WitDrop
import Gyre.Async.Witness.Control.EndsBase

namespace Gyre.Async

namespace Wit

def turnsSignPhases : List (St → List Ac) :=
  attemptSetTests ssE [2, 3] ++ signing ssE 3 ++ attemptSetTests ssE [0, 1] ++ signing ssE 0

theorem turnsSign_run : playDrop (ctxE false plan0) (Faults.only .attemptsAtOnce) (toSignE ++ turnsSignPhases) State.init
    (fun σ => noLuckIn (ctxE false plan0) σ && twoResultsB σ (ssE σ) 1) = true := by
  rw [playDrop_each]; decide +kernel

theorem oneSignature_needs_turns : (ctxE false plan0).Fails (Faults.only .attemptsAtOnce) State.OneSignature :=
  fails_of_drop goodE preFreeE turnsSign_run (fun _ _ => rfl) fun _ h => not_oneSignature h

end Wit

end Gyre.Async
