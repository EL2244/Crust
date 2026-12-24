import Gyre.Async.Witness.Control.SecondOpen

namespace Gyre.Async

namespace Fallback

open Gyre.Async.Wit

def kingAt (σ : St) (k : ℕ) : Z := (((σ.procs[0]?).bind fun x => x.vecOf late k (11, some (.pre 0), 1, 0)).getD []).headD 0

def lineFour (σ : St) : List Z := [kingAt σ 1 - 34 * (7 - kingAt σ 1), 34 * (7 - kingAt σ 1)]

def bent (σ : St) : List Z := [2 * kingAt σ 1 - kingAt σ 2 + 2, kingAt σ 2 - kingAt σ 1 - 3, 1]

def openSplit (v : St → Z) (js : List ℕ) (col : St → List Z) (ks : List ℕ) : List (St → List Ac) :=
  toKingsAll ++ [fun _ => each fun a => [ar a (.king late (.pre 0) ks 1)],
    fun σ => [fromFour 0 (.fromKing (.pre 0) 1 [v σ]), ar 0 (.opened late (.pre 0) js [col σ]),
      ar 1 (.opened late (.pre 0) ks (colsAt σ 1 late (.pre 0)))]]

theorem anyColumns_run : playK ctxO (Faults.only .openAnyColumns) (openSplit (fun _ => 7) [1, 2, 3] lineFour [1, 2, 3])
    State.init (fun σ => noLuckIn ctxO σ && twoValues σ late (.pre 0) 0 1) = true := by
  decide +kernel

theorem oneOutcome_needs_columns : ctxO.Fails (Faults.only .openAnyColumns) State.OneOutcome :=
  fails_of_run (goodOn (by decide)) preFree anyColumns_run fun _ => not_oneOutcome

theorem shortColumns_run : playK ctxO (Faults.only .decodeShort) (openSplit (fun _ => 7) [1, 4] lineFour [1, 2])
    State.init (fun σ => noLuckIn ctxO σ && twoValues σ late (.pre 0) 0 1) = true := by
  decide +kernel

theorem oneOutcome_needs_kings : ctxO.Fails (Faults.only .decodeShort) State.OneOutcome :=
  fails_of_run (goodOn (by decide)) preFree shortColumns_run fun _ => not_oneOutcome

theorem repeatColumns_run : playK ctxO (Faults.only .decodeRepeats)
    (openSplit (fun _ => 7) [1, 4, 4] lineFour [1, 2, 3]) State.init
    (fun σ => noLuckIn ctxO σ && twoValues σ late (.pre 0) 0 1) = true := by
  decide +kernel

theorem oneOutcome_needs_kingPositions : ctxO.Fails (Faults.only .decodeRepeats) State.OneOutcome :=
  fails_of_run (goodOn (by decide)) preFree repeatColumns_run fun _ => not_oneOutcome

theorem degreeColumns_run : playK ctxO (Faults.only .decodeAnyDegree)
    (openSplit (fun σ => evalCol (bent σ) 4) [1, 2, 4] bent [1, 2, 3]) State.init
    (fun σ => noLuckIn ctxO σ && twoValues σ late (.pre 0) 0 1) = true := by
  decide +kernel

theorem oneOutcome_needs_columnDegree : ctxO.Fails (Faults.only .decodeAnyDegree) State.OneOutcome :=
  fails_of_run (goodOn (by decide)) preFree degreeColumns_run fun _ => not_oneOutcome

end Fallback

end Gyre.Async
