import Gyre.Async.Witness.Control.KingsRun

namespace Gyre.Async

namespace Control

namespace Kings

open Gyre.Async.Wit

def lagging (H : Header ℕ Z) (e : Z) : List (St → List Ac) :=
  opening (each fun a => [oneDeals H (if a = 1 then e else 0) a]) ++
    [fun σ => each fun a => fromOne a (.stmt (oneSays H [2, 3, 4] σ)) ::
        testBy σ a (if a = 1 then [2, 3, 4] else [1, 2, 3, 4]),
      fun _ => [0, 2].flatMap fun a => [dl a (.ask sid 1 1),
        fromOne a (.answer 1 [] (Ctx.leafAt sid H 3 (a + 2)).toList), dl a (.forward sid 1 1 3), dl a (.state sid 1)]] ++
    holding fun σ => (1, oneSays H [2, 3, 4] σ) :: lastOf σ

theorem pointsTrue_needs_passedKey : ctx.Fails (Faults.only .padUntested) (ctx.PointsTrue Faults.none) :=
  fails_of_run good preFree (ps := lagging oneHd 1 ++ [fun _ => [dl 1 (.rebuild sid 1 1 [2, 4]), kg 1 .part]])
    (t := sentOff ctx) (by decide +kernel) (not_true_off preFree)

def bentHd : Header ℕ Z :=
  { oneHd with roots := oneHd.roots.modify 2 fun r => r.modify 1 fun lf => { lf with part := lf.part + 1 } }

theorem pointsTrue_needs_key : ctx.Fails (Faults.only .partLackingKey) (ctx.PointsTrue Faults.none) :=
  fails_of_run good preFree (ps := lagging bentHd 0 ++ [fun _ => [dl 1 (.rebuild sid 1 1 [2, 4])],
      fun _ => [0, 2].flatMap fun a => [dl a (.confirm sid 1 1 3), dl a (.help sid 1 1)],
      fun _ => each fun a => [dl a (.relay sid 1 1 3 [2, 4])], fun _ => [dl 1 (.helped sid 1 1 [2, 3, 4]), kg 1 .part]])
    (t := sentOff ctx) (by decide +kernel) (not_true_off preFree)

end Kings

end Control

end Gyre.Async
