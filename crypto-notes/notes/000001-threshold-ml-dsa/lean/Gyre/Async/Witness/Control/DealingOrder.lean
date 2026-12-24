import Gyre.Async.Witness.Control.MoreOrderRuns

namespace Gyre.Async

namespace BoxD

open Gyre.Async.Wit

theorem outputsTrue_needs_order : ctx.Fails (Faults.only .keyByArrival) (ctx.OutputsTrue Faults.none) :=
  fails_of_run good preFree (ps := orderPhases) (t := wrongKeyB ctx) (by decide +kernel) (not_outputsTrue rfl)

end BoxD

end Gyre.Async
