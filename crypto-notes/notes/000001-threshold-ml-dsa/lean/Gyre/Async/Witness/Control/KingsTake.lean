import Gyre.Async.Witness.Control.KingsRun

namespace Gyre.Async

namespace Control

namespace Kings

open Gyre.Async.Wit

def takeRun (pre : List (St → List Ac)) (v : Z) (js : List ℕ) : List (St → List Ac) :=
  pre ++ [echoing fun _ => 7, checking, taking v js]

theorem pointsTrue_needs_check : ctx.Fails (Faults.only .takeNoCheck) (ctx.PointsTrue Faults.none) ∧
    ctx.Fails (Faults.only .takeNoCheck) (ctx.DecodedTrue Faults.none) :=
  fails_both good preFree (fun _ => rfl) (ps := takeRun unproved 8 [1, 2, 3, 4]) (by decide +kernel)

theorem pointsTrue_needs_manyChecks : ctx.Fails (Faults.only .checksShort) (ctx.PointsTrue Faults.none) ∧
    ctx.Fails (Faults.only .checksShort) (ctx.DecodedTrue Faults.none) :=
  fails_both good preFree (fun _ => rfl) (ps := takeRun unproved 7 [1, 2, 3]) (by decide +kernel)

theorem pointsTrue_needs_degree : ctx.Fails (Faults.only .takeAnyDegree) (ctx.PointsTrue Faults.none) ∧
    ctx.Fails (Faults.only .takeAnyDegree) (ctx.DecodedTrue Faults.none) :=
  fails_both good preFree (fun _ => rfl) (ps := takeRun unproved 7 [1, 2, 3, 4]) (by decide +kernel)

theorem pointsTrue_needs_distinctChecks : ctx.Fails (Faults.only .checksRepeat) (ctx.PointsTrue Faults.none) ∧
    ctx.Fails (Faults.only .checksRepeat) (ctx.DecodedTrue Faults.none) :=
  fails_both good preFree (fun _ => rfl) (ps := takeRun unproved 7 [1, 2, 3, 3]) (by decide +kernel)

theorem pointsTrue_needs_standing : ctx.Fails (Faults.only .checkUnproved) (ctx.PointsTrue Faults.none) ∧
    ctx.Fails (Faults.only .checkUnproved) (ctx.DecodedTrue Faults.none) :=
  fails_both good preFree (fun _ => rfl) (ps := takeRun proved 7 [1, 2, 3]) (by decide +kernel)

theorem pointsTrue_needs_meet : ctx.Fails (Faults.only .takeNoProduct) (ctx.PointsTrue Faults.none) ∧
    ctx.Fails (Faults.only .takeNoProduct) (ctx.DecodedTrue Faults.none) :=
  fails_both good preFree (fun _ => rfl) (ps := proved ++ [echoing fun _ => 7, checking,
      fun σ => [fromOne 0 (fitting σ 7), fromOne 1 (fitting σ 7), fromOne 2 (fitting σ 7)],
      fun _ => each fun a => [1, 2, 3].map fun j => ar a (.proofEcho sid (.pre 0) 1 j),
      fun _ => each fun a => [1, 2, 3].flatMap fun j => [ar a (.proofHold sid (.pre 0) 1 j), ar a (.endsShow sid (.pre 0) 1 j)],
      fun _ => ([1, 2, 3].map fun j => ar 0 (.endsDec sid (.pre 0) 1 j [2, 3, 4])) ++
        [ar 0 (.take sid (.pre 0) [1, 2, 3]), .loc 0 (.out (.give sid 1))]]) (by decide +kernel)

end Kings

end Control

end Gyre.Async
