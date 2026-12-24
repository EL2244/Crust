import Gyre.Async.Witness.Control.EndsFour

namespace Gyre.Async

namespace Wit

def servePhases : List (St → List Ac) := toSignFour ++ secondMsg 1 ++ sevensFour 0

theorem serve_run : playK (ctxE false plan0) (Faults.only .serveNewest) servePhases State.init
    (fun σ => noLuckIn (ctxE false plan0) σ && twiceTest σ 0 5 6) = true := by
  decide +kernel

theorem oneChallenge_needs_count : (ctxE false plan0).Fails (Faults.only .serveNewest) State.OneChallenge :=
  fails_of_run goodE preFreeE serve_run fun _ => twice_oneChallenge

theorem keyHidden_needs_count : (ctxE false plan0).Fails (Faults.only .serveNewest) (fun σ =>
    (ctxE false plan0).KeyHidden Faults.none σ) :=
  fails_of_run goodE preFreeE serve_run fun _ => twice_keyHidden

end Wit

end Gyre.Async
