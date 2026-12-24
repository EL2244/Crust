import Gyre.Async.Witness.Control.DealingTrue

namespace Gyre.Async

namespace BoxD

open Gyre.Async.Wit

def shortReshare : List (St → List Ac) :=
  reshareOn.take 2 ++
  [fun σ => each fun a => goodsOf σ (hsOf σ) 1 a [1, 2] ++ [.loc a (.deal (.state (hsOf σ) 1))]] ++ reshareOn.drop 3

theorem outputsTrue_needs_dealCount : ctx.Fails (Faults.only .dealShort) (ctx.OutputsTrue Faults.none) :=
  fails_of_run good preFree (ps := keygenDeal ++ keygenKing ++ keygenRest ++ shortReshare) (t := wrongKeyB ctx)
    (by decide +kernel) (not_outputsTrue rfl)

end BoxD

end Gyre.Async
