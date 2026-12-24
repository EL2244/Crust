import Gyre.Async.Witness.Control.EndsBase

namespace Gyre.Async

namespace Wit

def earlyPhases : List (St → List Ac) := keygenFixE ++ showing (fun _ => keygenE) committee2

theorem early_run : playK (ctxE false plan0) (Faults.only .endorseEarly) earlyPhases State.init
    (fun σ => noLuckIn (ctxE false plan0) σ && badReadB (ctxE false plan0) σ 1) = true := by
  decide +kernel

theorem outputsTrue_needs_values : (ctxE false plan0).Fails (Faults.only .endorseEarly)
    ((ctxE false plan0).OutputsTrue Faults.none) :=
  fails_of_run goodE preFreeE early_run fun _ h => not_outputsTrue bitsOkE h

end Wit

end Gyre.Async
