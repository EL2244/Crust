import Gyre.Async.Witness.Control.DealingTrue

namespace Gyre.Async

namespace BoxD

open Gyre.Async.Wit

def comPhases : List (St → List Ac) :=
  reshareDeals ctxCom committee2 1 [1, 2, 4] ++ giving (reshareTo committee2) 3 ++
  deciding (reshareTo committee2) .fix (fun σ => .fix (reshareTo committee2 σ) (acksOf σ (reshareTo committee2 σ))) ++
  opening (reshareTo committee2) .coms ++ opening (reshareTo committee2) .rho ++ opening (reshareTo committee2) .pub ++
  showing (reshareTo committee2) committee1

theorem outputsTrue_needs_product : ctxCom.Fails (Faults.only .goodAnyProduct) (ctxCom.OutputsTrue Faults.none) :=
  fails_of_run goodCom (preFree_of rfl) (ps := comPhases) (t := wrongKeyB ctxCom) (by rw [playK_steps]; decide +kernel)
    (not_outputsTrue rfl)

end BoxD

end Gyre.Async
