import Gyre.Async.Witness.Control.SecondBase

namespace Gyre.Async

namespace Fallback

open Gyre.Async.Wit

theorem noZeros_run : playK ctx (Faults.only .mulNoZeros) (upToTwo ++ sendAll) State.init (fun σ =>
    noLuckIn ctx σ && (offTest ctx (isFrame 12 1 4) σ && readsTop ctx σ (seenHead σ 12))) = true := by
  decide +kernel

theorem pointsTrue_needs_zeros : ctx.Fails (Faults.only .mulNoZeros) (ctx.PointsTrue Faults.none) :=
  fails_of_run good preFree noZeros_run fun _ h => (off_fails preFree (Bool.and_eq_true_iff.1 h).1).1

theorem keyHidden_needs_zeros : ctx.Fails (Faults.only .mulNoZeros) (ctx.KeyHidden Faults.none) :=
  fails_of_run good preFree noZeros_run fun _ h => (off_fails preFree (Bool.and_eq_true_iff.1 h).1).2

end Fallback

end Gyre.Async
