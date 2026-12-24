import Gyre.Async.Witness.Control.MoreEndsSevenRuns

namespace Gyre.Async

namespace Wit

namespace Seven

/-- `runK`, where the later steps are evaluated as a value of their own. -/
def runSteps (c : Ctx Z Z ℕ) (F : Faults) (acts : List Ac) : St → (St → Bool) → Bool :=
  List.rec (fun σ k => k σ) (fun a _ ih σ k => stepK c F a σ fun τ => ih τ k && true) acts
/-- `playK` over `runSteps`. -/
def playSteps (c : Ctx Z Z ℕ) (F : Faults) (ps : List (St → List Ac)) : St → (St → Bool) → Bool :=
  List.rec (fun σ k => k σ) (fun p _ ih σ k => fN σ.net.length fun n => runSteps c F (p σ) σ fun σ1 =>
    runSteps c F (sendsNew σ1) σ1 fun σ2 => runSteps c F (arrivalsAll n σ2) σ2 fun τ => ih τ k) ps
theorem playK_steps (c : Ctx Z Z ℕ) (F : Faults) (ps : List (St → List Ac)) : playK c F ps = playSteps c F ps := by
  simp only [playK, playSteps, runK, runSteps, Bool.and_true]

theorem second_run : playOn cE (Faults.only .decodeTargetF) 4 (showsOf out7 0) (fun _ => True)
    (given true ++ carded [5, 6, 7]) (fun τ => badReadB cE τ 1) = true := by
  rw [playOn, playK_steps]; decide +kernel

end Seven

theorem outputsTrue_needs_sessionF : (ctxE false plan0).Fails (Faults.only .decodeTargetF)
    ((ctxE false plan0).OutputsTrue Faults.none) :=
  fails_of_stage goodE preFreeE (stage_first preFreeE Seven.first_run fun _ _ => trivial) Seven.second_run
    fun σ τ _ h hI => by
      obtain ⟨x, hx, h⟩ := List.any_eq_true.1 h
      obtain ⟨y, hy, h⟩ := List.any_eq_true.1 h
      exact not_outputsTrue bitsOkE (j := 1)
        (List.any_eq_true.2 ⟨x, mem_graft hI hx hy, List.any_eq_true.2 ⟨y, hy, h⟩⟩)

end Wit

end Gyre.Async
