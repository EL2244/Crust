import Gyre.Async.Witness.Control.EndsBase

namespace Gyre.Async

namespace Wit

def committee5 : Committee ℕ := ⟨[0, 1, 2, 3], 1, 4⟩

def hs5E (σ : St) : Sd := reshareE (blankE σ) committee5

def countPhases : List (St → List Ac) :=
  [fun σ => (each fun a => [.approve a (.committee committee5), .approve a (.task .reshare 6 (some (blankE σ)) committee2 committee5)]) ++
      reading (.opn (hs5E σ)) ++ each fun a => [.loc a (.join (hs5E σ))]] ++
  dealing hs5E ++ giving hs5E 4 ++
  deciding hs5E .fix (fun σ => .fix (hs5E σ) ((acksOf σ (hs5E σ)).take 2 ++ [(4, 0, [(0, 0)])])) ++
  opening hs5E .coms

def countTest (σ : St) : Bool :=
  revealedB (ctxE false plan0) σ (hs5E σ) 3 && originB σ (hs5E σ) && !(ctxE false plan0).honest' (hs5E σ) 4 &&
    decide (positionSet (hs5E σ).n' [3, 4] = true ∧ (hs5E σ).d' = 1)

theorem count_run : playK (ctxE false plan0) (Faults.only .fixSessionCount) (keygenPhasesE ++ countPhases) State.init
    (fun σ => noLuckIn (ctxE false plan0) σ && countTest σ) = true := by
  decide +kernel

theorem sharesCounted_needs_targetCount : (ctxE false plan0).Fails (Faults.only .fixSessionCount)
    ((ctxE false plan0).SharesCounted Faults.none) :=
  fails_of_run goodE preFreeE count_run fun _ h => by
    simp only [countTest, Bool.and_eq_true] at h
    exact not_sharesCounted_open h.1.1.1

theorem keyHidden_needs_targetCount : (ctxE false plan0).Fails (Faults.only .fixSessionCount) (fun σ =>
    (ctxE false plan0).KeyHidden Faults.none σ) := by
  refine fails_of_run goodE preFreeE count_run fun σ h => ?_
  simp only [countTest, revealedB, originB, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨hj, hk, -⟩, -⟩, x, hx, y, hy, hu⟩, ⟨-, hg⟩, ho, -⟩, h4⟩, hset, hd⟩ := h
  cases y <;> try simp only [Bool.false_eq_true] at hu
  case used s' st run pub =>
    cases st <;> simp only [Bool.false_eq_true, decide_eq_true_eq] at hu
    obtain ⟨rfl, hu⟩ := hu
    intro hK
    have h3 : (ctxE false plan0).Knows Faults.none σ (.share (hs5E σ) 3) := .shareOpened ⟨x, hx, hy⟩ hu
    have h4' : (ctxE false plan0).Knows Faults.none σ (.share (hs5E σ) 4) := .sharePosition h4
    refine (hK _ ho (joinedB_sound hg)).1 (.valOfShares (js := [3, 4]) (joinedB_sound hj) hk hset (by rw [hd]; decide) ?_)
    intro j hj'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj'
    rcases hj' with rfl | rfl
    · exact h3
    · exact h4'

end Wit

end Gyre.Async
