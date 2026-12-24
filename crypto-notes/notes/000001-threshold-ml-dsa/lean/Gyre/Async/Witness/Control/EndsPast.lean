import Gyre.Async.Witness.Control.EndsFour

namespace Gyre.Async

namespace Wit

def planPast : Plan := ⟨fun r => decide (r = 0 ∨ r = 4), fun _ => false, fun _ => true⟩

def attemptFour (r : ℕ) : List (St → List Ac) :=
  [fun σ => each fun a => [ar a (.showPts (ssFour σ) (.w r))],
    fun σ => each fun a => [ar a (.showDec (ssFour σ) (.w r) [1, 2, 3] 1)]] ++ (opening ssFour (.psi r)).take 2

def readsKeyFour (σ : St) (r : ℕ) : Bool :=
  (fourReads σ 16 (.w r)).any fun w => (fourReads σ 11 (.psi r)).any fun y =>
    decide (w + 5 ≠ 0 ∧ y = (w + 5) * keygenS1)

theorem past_run : playK (ctxE false planPast) (Faults.only .runPastCount) (toSignFour ++ attemptFour 4) State.init
    (fun σ => noLuckIn (ctxE false planPast) σ &&
      (pastB σ (ssFour σ) 4 && keyB σ (ssFour σ) (.psi 4) && readsKeyFour σ 4)) = true := by
  decide +kernel

theorem past_none {σ : St} {s : Sd} (pub : Pub ℕ Z) :
    ¬ (ctxE false planPast).Prescribed Faults.none σ s (.psi 4) pub :=
  not_prescribed_attempt rfl (fun η _ => by
    simp only [Ctx.runsAttempt, Ctx.looseAttempt_none, Ctx.liveAttempts, ctxE, circE, Bool.false_or, Bool.and_eq_false_iff,
      decide_eq_false_iff_not, List.mem_filter, List.mem_range]
    refine Or.inl fun h => ?_
    have h4 := h.1
    split at h4 <;> omega) pub

theorem planUse_needs_count : (ctxE false planPast).Fails (Faults.only .runPastCount)
    ((ctxE false planPast).PlanUse Faults.none) :=
  fails_of_run goodE preFreeE past_run fun _ h => by
    simp only [Bool.and_eq_true] at h
    exact not_planUse (fun _ => rfl) h.1.1

theorem keyHidden_needs_planCount : (ctxE false planPast).Fails (Faults.only .runPastCount)
    ((ctxE false planPast).KeyHidden Faults.none) :=
  fails_of_run goodE preFreeE past_run fun _ h => by
    simp only [Bool.and_eq_true] at h
    exact not_keyHidden_of_sent h.1.2 past_none

end Wit

end Gyre.Async
