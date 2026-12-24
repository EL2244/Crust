import Gyre.Async.Proof.Model.DealingWit
import Gyre.Async.Witness.Model.Stage

namespace Gyre.Async

namespace BoxD

open Gyre.Async.Wit

theorem keygenStageDegree : ∃ σ, Stage ctxD (Faults.only .goodAnyDegree) 3 (showsOf blankOut 0) (·.procs.length = 3) σ :=
  stage_first (ps := keygenDeal ++ keygenKing ++ keygenRest) (t := fun σ => decide (σ.procs.length = 3)) (preFrom 3)
    (by decide +kernel) fun _ h => of_decide_eq_true h

end BoxD

end Gyre.Async
