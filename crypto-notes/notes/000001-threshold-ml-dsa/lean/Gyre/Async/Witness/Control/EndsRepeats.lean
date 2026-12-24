import Gyre.Async.Witness.Control.EndsBase

namespace Gyre.Async

namespace Wit

def keygenR1 : Sd := ⟨⟨0, .keygen, committee1, 9, 1, [some 0, some 1, some 2, some 9]⟩, []⟩

def repeatsPhases : List (St → List Ac) :=
  [fun _ => [.start 0 0, .approve 0 (.committee committee1), .approve 0 (.task .keygen 9 none committee1 committee1),
    .read 0 0 (.opn keygenR1), .loc 0 (.join keygenR1), .inject 0 3 (.give keygenR1 1 [(0, 0), (0, 0), (0, 0)]),
    .loc 0 (.out (.decode keygenR1 [4, 4, 4])), .loc 0 (.out (.ack keygenR1))]]

theorem repeats_run : playK (ctxE false plan0) (Faults.only .giveRepeats) repeatsPhases State.init
    (fun σ => noLuckIn (ctxE false plan0) σ && ackedB (ctxE false plan0) σ keygenR1 1) = true := by
  decide +kernel

theorem sharesCounted_needs_distinctGivers : (ctxE false plan0).Fails (Faults.only .giveRepeats)
    ((ctxE false plan0).SharesCounted Faults.none) :=
  fails_of_run goodE preFreeE repeats_run fun _ h => not_sharesCounted_ack h

end Wit

end Gyre.Async
