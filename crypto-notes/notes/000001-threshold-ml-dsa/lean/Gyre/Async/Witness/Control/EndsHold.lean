import Gyre.Async.Witness.Control.OutHash

namespace Gyre.Async

namespace Wit

def keyedThenApprove : List (St → List Ac) :=
  keygenPhasesE ++ resharePhasesE ++ [fun _ => [.approve 0 (.committee committee1), .approve 0 (.committee committee7)]]

def holdRaisedOn (r : Committee ℕ) (js : List ℕ) : List (St → List Ac) :=
  [fun σ => [.loc 0 (.out (.holdOut (raiseKey (keyedE σ)) r js))]]

theorem fails_of_raised {F : Faults} {r : Committee ℕ} {js : List ℕ}
    (h : playK (ctxE false plan0) F (keyedThenApprove ++ holdRaisedOn r js) State.init (fun σ =>
      noLuckIn (ctxE false plan0) σ && (unshownB σ && twoKeysB σ && !ControlBase.splitB σ)) = true) :
    (ctxE false plan0).Fails F (ctxE false plan0).HeldShown ∧
      (ctxE false plan0).Fails F ((ctxE false plan0).OutputsTrue Faults.none) ∧
      (ctxE false plan0).Fails F (ctxE false plan0).OneKey := by
  refine ⟨fails_of_run goodE preFreeE h fun _ k => ?_, fails_of_run goodE preFreeE h fun _ k => ?_,
    fails_of_run goodE preFreeE h fun _ k => ?_⟩ <;> simp only [Bool.and_eq_true, Bool.not_eq_true'] at k
  · exact not_heldShown_of_unshown k.1.1
  · exact not_outputsTrue_of_twoKeys goodE bitsOkE (oneDecision_of_unsplit k.2) k.1.2
  · exact not_oneKey' bitsOkE k.1.2

theorem cards_need_distinctShows :
    (ctxE false plan0).Fails (Faults.only .holdOutRepeats) (ctxE false plan0).HeldShown ∧
    (ctxE false plan0).Fails (Faults.only .holdOutRepeats) ((ctxE false plan0).OutputsTrue Faults.none) ∧
    (ctxE false plan0).Fails (Faults.only .holdOutRepeats) (ctxE false plan0).OneKey :=
  fails_of_raised (r := committee1) (js := [4, 4]) (by decide +kernel)

theorem cards_need_committeeF :
    (ctxE false plan0).Fails (Faults.only .holdOutSessionF) (ctxE false plan0).HeldShown ∧
    (ctxE false plan0).Fails (Faults.only .holdOutSessionF) ((ctxE false plan0).OutputsTrue Faults.none) ∧
    (ctxE false plan0).Fails (Faults.only .holdOutSessionF) (ctxE false plan0).OneKey :=
  fails_of_raised (r := committee7) (js := [5, 6]) (by decide +kernel)

theorem heldShown_needs_distinctShows : (ctxE false plan0).Fails (Faults.only .holdOutRepeats)
    (ctxE false plan0).HeldShown :=
  cards_need_distinctShows.1

theorem heldShown_needs_committeeF : (ctxE false plan0).Fails (Faults.only .holdOutSessionF)
    (ctxE false plan0).HeldShown :=
  cards_need_committeeF.1

end Wit

end Gyre.Async
