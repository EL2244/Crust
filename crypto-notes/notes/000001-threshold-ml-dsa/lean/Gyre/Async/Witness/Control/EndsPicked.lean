import Gyre.Async.Proof.Lemmas.WitDrop
import Gyre.Async.Witness.Control.EndsBase

namespace Gyre.Async

namespace Wit

def pickedPhases : List (St → List Ac) := attemptSetTests ssE [0, 1] ++ signing ssE 0 ++ signing ssE 1

theorem picked_run : playDrop (ctxE false plan0) (Faults.only .showEachAccepted) (toSignE ++ pickedPhases) State.init
    (fun σ => noLuckIn (ctxE false plan0) σ && twoResultsB σ (ssE σ) 1) = true := by
  rw [playDrop_each]; decide +kernel

theorem oneSignature_needs_first : (ctxE false plan0).Fails (Faults.only .showEachAccepted) State.OneSignature :=
  fails_of_drop goodE preFreeE picked_run (fun _ _ => rfl) fun _ h => not_oneSignature h

end Wit

end Gyre.Async
