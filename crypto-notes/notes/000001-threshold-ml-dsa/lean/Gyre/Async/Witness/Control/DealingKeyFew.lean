import Gyre.Async.Witness.Control.DealingTrue

namespace Gyre.Async

namespace BoxD

open Gyre.Async.Wit

theorem outputsTrue_needs_dealers : ctx.Fails (Faults.only .keyFew) (ctx.OutputsTrue Faults.none) :=
  fails_of_run good preFree (ps := keygenDeal ++ keygenKing ++ keygenRest ++ reshareOn) (t := wrongKeyB ctx)
    (by rw [playK_steps]; decide +kernel) (not_outputsTrue rfl)

end BoxD

end Gyre.Async
