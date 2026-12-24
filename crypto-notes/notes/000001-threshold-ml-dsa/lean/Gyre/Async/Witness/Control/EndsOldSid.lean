import Gyre.Async.Witness.Control.EndsBase

namespace Gyre.Async

namespace Wit

def acksAll (σ : St) (s : Sd) : Acks Z :=
  σ.sigs.reverse.filterMap fun y => match y.x with
    | .ack s' r v => if s' = s then (positionIn s.hd.target y.p).map fun j => (j, r, v) else none
    | _ => none

def oldSidPhases : List (St → List Ac) :=
  [fun σ => (each fun a => [.approve a (.task .reshare 6 (some (blankE σ)) committee2 committee2)]) ++
      reading (.opn (hsE σ)) ++ each fun a => [.loc a (.join (hsE σ))]] ++
  dealing hsE ++ deciding hsE .fix (fun σ => .fix (hsE σ) (acksAll σ keygenE)) ++
  opening hsE .coms ++ opening hsE .rho ++ opening hsE .pub ++ showing hsE committee2

theorem oldSid_run : playK (ctxE false plan0) (Faults.only .fixOldSid) (keygenPhasesE ++ oldSidPhases) State.init
    (fun σ => noLuckIn (ctxE false plan0) σ && badReadB (ctxE false plan0) σ 1) = true := by
  decide +kernel

theorem outputsTrue_needs_ackSid : (ctxE false plan0).Fails (Faults.only .fixOldSid)
    ((ctxE false plan0).OutputsTrue Faults.none) :=
  fails_of_run goodE preFreeE oldSid_run fun _ h => not_outputsTrue bitsOkE h

end Wit

end Gyre.Async
