import Gyre.Async.Witness.Model.Turns

namespace Gyre.Async

namespace Wit

def undecodedPhases : List (St → List Ac) :=
  [fun σ => each fun a => [ar a (.showPts (ssE σ) (.w 0))], fun σ => [ar 0 (.toKings (ssE σ) (.psi 0))]]

def sixOn (s : Sd) (D : Stmts ℕ Z) (r : ℕ) : List Z :=
  padded s.f (ctxSigns.stepVals Faults.none s ⟨[D], [], none, []⟩ (.w r) (ctxSigns.truePt s 0))

theorem six_true {s : Sd} {D : Stmts ℕ Z} {ms : List ℕ} {r : ℕ} {xs : List Z}
    (h : ctxSigns.TrueInTurn Faults.none s D ms (.w r) xs) : xs = sixOn s D r := by
  cases h with
  | mk _ _ _ _ _ hx => exact hx

theorem attemptsInTurn_needs_taken : ctxSigns.Fails (Faults.only .readShown) (ctxSigns.AttemptsInTurn Faults.none) :=
  fails_of_run goodR preFreeR (ps := toSignE ++ undecodedPhases)
    (t := fun σ => usedB σ fun s st pub => decide (st = .psi 0) &&
      pub.vals.any fun y => decide (y.1 = .w 0) && decide (y.2.head? ≠ (sixOn s pub.deal 0).head?))
    (by decide +kernel) fun _ h hT => by
      obtain ⟨s, st, run, pub, hu, h⟩ := usedB_sound h
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
      obtain ⟨rfl, y, hy, e, hne⟩ := h
      have k := (hT.1 s _ run pub 0 hu rfl).2.2.1 y hy
      rw [e] at k
      exact hne (by rw [six_true k])

theorem attemptsInTurn_needs_values :
    ctxSigns.Fails (Faults.only .gateWithoutValues) (ctxSigns.AttemptsInTurn Faults.none) :=
  fails_of_run goodR preFreeR (ps := toSignE ++ undecodedPhases)
    (t := fun σ => usedB σ fun s st pub => decide (st = .psi 0) &&
      (ctxSigns.circ.reads s (ctxSigns.shape Faults.none s 1 pub.deal) st).any fun u => decide (u ∉ pub.vals.map (·.1)))
    (by decide +kernel) fun _ h hT => by
      obtain ⟨s, st, run, pub, hu, h⟩ := usedB_sound h
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
      obtain ⟨rfl, u, hr, hn⟩ := h
      exact hn ((hT.1 s _ run pub 0 hu rfl).2.1 u hr)

end Wit

end Gyre.Async
