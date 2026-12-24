import Gyre.Async.Witness.Control.SecondTake

namespace Gyre.Async

namespace Fallback

open Gyre.Async.Wit

def vecLong (σ : St) : List Z := [(trueVec σ).headD 0 + 1, 0, (trueVec σ).getD 1 0 - 1]

theorem anyLength_run : playK ctx (Faults.only .takeAnyLength)
    (attemptTake (fun σ => hashOn (vecLong σ) (trueProof σ)) vecLong) State.init
    (fun σ => noLuckIn ctx σ && takeTest σ) = true := by
  decide +kernel

theorem pointsTrue_needs_vecLength : ctx.Fails (Faults.only .takeAnyLength) (ctx.PointsTrue Faults.none) :=
  fails_of_run good preFree anyLength_run fun _ h => (off_fails preFree (Bool.and_eq_true_iff.1 h).1).1

theorem takenTrue_needs_vecLength : ctx.Fails (Faults.only .takeAnyLength) (ctx.TakenTrue Faults.none) :=
  fails_of_run good preFree anyLength_run fun _ h => not_takenTrue (Bool.and_eq_true_iff.1 h).2

def longer (pf : Proof ℕ Z) : Proof ℕ Z := { pf with ts := pf.ts ++ [1] }

theorem anyForm_run : playK ctx (Faults.only .echoAnyForm)
    (attemptTake (fun σ => longer (hashOn (vecUp σ) (trueProof σ))) vecUp) State.init
    (fun σ => noLuckIn ctx σ && takeTest σ) = true := by
  decide +kernel

theorem pointsTrue_needs_proofForm : ctx.Fails (Faults.only .echoAnyForm) (ctx.PointsTrue Faults.none) :=
  fails_of_run good preFree anyForm_run fun _ h => (off_fails preFree (Bool.and_eq_true_iff.1 h).1).1

theorem takenTrue_needs_proofForm : ctx.Fails (Faults.only .echoAnyForm) (ctx.TakenTrue Faults.none) :=
  fails_of_run good preFree anyForm_run fun _ h => not_takenTrue (Bool.and_eq_true_iff.1 h).2

def endsFrom (σ : St) (h : ℕ) : List Z := ((σ.procs[0]?).bind fun x => x.vecOf late h (15, some (.pre 0), 2, 4)).getD []

def unheldTake : List (St → List Ac) :=
  upToTwo ++ sendAll ++ endsUp [1, 2] ++
    [fun σ => [fromFour 0 (.proof (.pre 0) (bump (hashOn (vecUp σ) (trueProof σ)))),
        fromFour 0 (.mulVec (.pre 0) (vecUp σ) 1)] ++ [1, 2].flatMap fun a =>
        [fromFour a (.proof (.pre 0) (trueProof σ)), ar a (.proofEcho late (.pre 0) 2 4),
          fromFour a (.proofEcho (.pre 0) 2 4 (trueProof σ))],
      fun _ => [1, 2].flatMap fun a => [ar a (.proofHold late (.pre 0) 2 4), ar a (.endsShow late (.pre 0) 2 4)],
      fun σ => [fromFour 0 (.ends (.pre 0) 2 4 (List.zipWith (fun e2 e3 => 2 * e3 - e2) (endsFrom σ 2) (endsFrom σ 3))),
        ar 0 (.endsDec late (.pre 0) 2 4 [2, 3, 4])] ++ kingEnds [1, 2] ++
        [ar 0 (.mulKing late (.pre 0) [1, 2, 4] 1)]]

theorem unheld_run : playK ctx (Faults.only .takeUnheld) unheldTake State.init
    (fun σ => noLuckIn ctx σ && takeTest σ) = true := by
  decide +kernel

theorem pointsTrue_needs_heldProof : ctx.Fails (Faults.only .takeUnheld) (ctx.PointsTrue Faults.none) :=
  fails_of_run good preFree unheld_run fun _ h => (off_fails preFree (Bool.and_eq_true_iff.1 h).1).1

theorem takenTrue_needs_heldProof : ctx.Fails (Faults.only .takeUnheld) (ctx.TakenTrue Faults.none) :=
  fails_of_run good preFree unheld_run fun _ h => not_takenTrue (Bool.and_eq_true_iff.1 h).2

theorem shortKing_run : playK ctx (Faults.only .decodeShort) (upToTwo ++ sendAll ++ endsUp [1, 2] ++
    [fun _ => ([1, 2].map fun j => ar 0 (.endsDec late (.pre 0) 2 j [1, 2])) ++
      [ar 0 (.mulKing late (.pre 0) [1, 2] 1)]]) State.init
    (fun σ => noLuckIn ctx σ && offTest ctx (isFrame 11 1 2) σ) = true := by
  decide +kernel

theorem pointsTrue_needs_kingCount : ctx.Fails (Faults.only .decodeShort) (ctx.PointsTrue Faults.none) :=
  fails_of_run good preFree shortKing_run fun _ h => (off_fails preFree h).1

theorem repeatKing_run : playK ctx (Faults.only .decodeRepeats) (upToTwo ++ sendAll ++ endsUp [1, 2] ++
    [fun _ => kingEnds [1, 2] ++ [ar 0 (.mulKing late (.pre 0) [1, 2, 2] 1)]]) State.init
    (fun σ => noLuckIn ctx σ && offTest ctx (isFrame 11 1 2) σ) = true := by
  decide +kernel

theorem pointsTrue_needs_kingPositions : ctx.Fails (Faults.only .decodeRepeats) (ctx.PointsTrue Faults.none) :=
  fails_of_run good preFree repeatKing_run fun _ h => (off_fails preFree h).1

end Fallback

end Gyre.Async
