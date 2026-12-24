import Gyre.Async.Witness.Control.EndsBase

namespace Gyre.Async

namespace Wit

def noResultPhases : List (St → List Ac) :=
  [fun _ => each fun a => [.start a 0]] ++
  joining (fun _ => keygenE) [.committee committee2, .task .keygen 5 none committee2 committee2] ++ dealing (fun _ => keygenE) ++
  [fun _ => [.loc 0 (.out (.give keygenE 1))]]

theorem noResult_run : playK (ctxE true plan0) (Faults.only .runNoResult) noResultPhases State.init
    (fun σ => noLuckIn (ctxE true plan0) σ && keyB σ keygenE .give) = true := by
  decide +kernel

theorem noResult_none {σ : St} {s : Sd} (pub : Pub ℕ Z) :
    ¬ (ctxE true plan0).Prescribed Faults.none σ s .give pub := by
  intro h
  have := h.2.2.2.2.2
  simp [Ctx.runsOn, ctxE, circE, Faults.none] at this

theorem keyHidden_needs_result : (ctxE true plan0).Fails (Faults.only .runNoResult) (fun σ =>
    (ctxE true plan0).KeyHidden Faults.none σ) :=
  fails_of_run goodE preFreeE noResult_run fun _ h => not_keyHidden_of_sent h noResult_none

end Wit

end Gyre.Async
