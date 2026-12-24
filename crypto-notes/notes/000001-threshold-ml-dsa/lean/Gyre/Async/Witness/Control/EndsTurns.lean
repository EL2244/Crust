import Gyre.Async.Witness.Control.EndsFour

namespace Gyre.Async

namespace Wit

def turnsPhases : List (St → List Ac) :=
  toSignFour ++ (attemptSetTests ssFour [0]).take 3 ++
  [fun σ => [ar 0 (.opened (ssFour σ) (.psi 0) [1, 2, 3] (colsAt σ 0 (ssFour σ) (.psi 0)))]] ++ secondMsg 0

theorem turns_run : playK (ctxE false plan0) (Faults.only .attemptsAtOnce) (turnsPhases ++ sevensFour 2) State.init
    (fun σ => noLuckIn (ctxE false plan0) σ && twiceTest σ 2 6 5) = true := by
  decide +kernel

theorem oneChallenge_needs_turns : (ctxE false plan0).Fails (Faults.only .attemptsAtOnce) State.OneChallenge :=
  fails_of_run goodE preFreeE turns_run fun _ => twice_oneChallenge

theorem keyHidden_needs_turns : (ctxE false plan0).Fails (Faults.only .attemptsAtOnce) (fun σ =>
    (ctxE false plan0).KeyHidden Faults.none σ) :=
  fails_of_run goodE preFreeE turns_run fun _ => twice_keyHidden

end Wit

end Gyre.Async
