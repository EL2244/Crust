import Gyre.Async.Witness.Control.SecondOpen

namespace Gyre.Async

namespace Fallback

open Gyre.Async.Wit

theorem anyStep_run : playK ctxO (Faults.only .secondRunAnyStep) (upToTwo ++ sendAll) State.init
    (fun σ => noLuckIn ctxO σ && offTest ctxO (isFrame 12 1 4) σ) = true := by
  decide +kernel

theorem pointsTrue_needs_mulOnly : ctxO.Fails (Faults.only .secondRunAnyStep) (ctxO.PointsTrue Faults.none) :=
  fails_of_run (goodOn (by decide)) preFree anyStep_run fun _ h => (off_fails (c := ctxO) preFree h).1

theorem keyHidden_needs_mulOnly : ctxO.Fails (Faults.only .secondRunAnyStep) (ctxO.KeyHidden Faults.none) :=
  fails_of_run (goodOn (by decide)) preFree anyStep_run fun _ h => (off_fails (c := ctxO) preFree h).2

end Fallback

end Gyre.Async
