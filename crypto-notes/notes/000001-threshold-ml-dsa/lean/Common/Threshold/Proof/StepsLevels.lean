import Common.Threshold.Proof.StepsTools
/-! # Proofs that each clause of the levels and of the ways of counting decides some play -/
set_option linter.unusedSimpArgs false
noncomputable section
namespace Common.Threshold.Steps
open Classical Finset Function Common Witness

/-- Sets up a play with party 5 corrupt and no move of the key, and leaves the verdicts on its log. -/
theorem parts_of {l : List (Move puppet)} (r : Runs False {5} [] l) (hc : ∀ i, Move.corrupt i ∉ l)
    (hw : ∀ i run h new aux, tell i run (.reshare h new aux) ∉ l) {P : Prop}
    (k : ∀ w : Log puppet, Shows w {5} l → (∀ i, w.Corrupt i ↔ i = 5) → (∀ level s,
      (chance static (static.unapproved level) l (forgery s) = if static.Trivial w w.Approved false home 0 level then 0 else 1) ∧
      (chance static (static.unanswered level) l (forgery s) = if static.Trivial w w.Answered true home 0 level then 0 else 1) ∧
      chance static (static.unreleased level) l (forgery s) =
        if ∃ y, static.Trivial w (w.Released y) true home 0 level then 0 else 1) → P) : P :=
  have s := shows_static {5} l r
  have c : ∀ i, (last static {5} l).Corrupt i ↔ i = 5 := fun i => by simp [s.corrupt, hc]
  k _ s c (plain c fun i run new aux => by simp [s.started, hw])
@[simp] theorem ask_share (D a m h) : (ask D a m h).share = h := rfl
@[simp] theorem ask_msg (D a m h) : (ask D a m h).msg = m := rfl
@[simp] theorem ask_signers (D a m h) : (ask D a m h).signers = D := rfl
@[simp] theorem ask_aux (D a m h) : (ask D a m h).aux = a := rfl
theorem ask_eq (D a m h D' a' m' h') : ask D a m h = ask D' a' m' h' ↔ h = h' ∧ D = D' ∧ m = m' ∧ a = a' := by simp [ask]
theorem sets : (({1, 2, 5} : Finset ℕ) = {2, 3, 5} ↔ False) ∧ (({2, 3, 5} : Finset ℕ) = {1, 2, 5} ↔ False) ∧
    (({1, 2, 5} : Finset ℕ) = {1, 3, 5} ↔ False) ∧ (({1, 3, 5} : Finset ℕ) = {1, 2, 5} ↔ False) := by decide

theorem level0 : ∀ way ∈ ways, Parts (way 0) (way 1)
    (answers 1 (ask {1, 2, 5})) := by
  refine parts_of (l := answers 1 (ask {1, 2, 5}))
    (by simp [Runs, tell, note, answers, issue]) (by simp [Runs, tell, note, answers, issue]) (by simp [Runs, tell, note, answers, issue]) fun w s c v => ?_
  simp only [ways, Parts, List.forall_mem_cons, v, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  clear v
  simp [triv0, triv1, triv2, triv3, triv4, enough_home c, honest_static c, Log.Approved, Log.Answered, Log.Released,
      Log.Echoed, party, s.started, s.noted, tell, note, answers, issue, ask_eq, sets, and_assoc, or_and_right, and_or_left,
      exists_or, or_imp, forall_and]
  simp [home]
theorem level1 : ∀ way ∈ ways, Parts (way 1) (way 2)
    (answers 1 (ask {1, 2, 5}) ++ answers 2 (ask {2, 3, 5})) := by
  refine parts_of (l := answers 1 (ask {1, 2, 5}) ++ answers 2 (ask {2, 3, 5}))
    (by simp [Runs, tell, note, answers, issue]) (by simp [Runs, tell, note, answers, issue]) (by simp [Runs, tell, note, answers, issue]) fun w s c v => ?_
  simp only [ways, Parts, List.forall_mem_cons, v, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  clear v
  simp [triv0, triv1, triv2, triv3, triv4, enough_home c, honest_static c, Log.Approved, Log.Answered, Log.Released,
      Log.Echoed, party, s.started, s.noted, tell, note, answers, issue, ask_eq, sets, and_assoc, or_and_right, and_or_left,
      exists_or, or_imp, forall_and]
theorem level2 : ∀ way ∈ ways, Parts (way 2) (way 3)
    (issue [1, 2, 3] ++ answers 1 (ask {1, 2, 3} [0, 11, 12, 13]) ++ answers 2 (ask {1, 2, 3} [0, 11, 12, 13])) := by
  refine parts_of (l := issue [1, 2, 3] ++ answers 1 (ask {1, 2, 3} [0, 11, 12, 13]) ++ answers 2 (ask {1, 2, 3} [0, 11, 12, 13]))
    (by simp [Runs, tell, note, answers, issue]) (by simp [Runs, tell, note, answers, issue]) (by simp [Runs, tell, note, answers, issue]) fun w s c v => ?_
  simp only [ways, Parts, List.forall_mem_cons, v, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  clear v
  simp [triv0, triv1, triv2, triv3, triv4, enough_home c, honest_static c, Log.Approved, Log.Answered, Log.Released,
      Log.Echoed, party, s.started, s.noted, tell, note, answers, issue, ask_eq, sets, and_assoc, or_and_right, and_or_left,
      exists_or, or_imp, forall_and]
theorem level3 : ∀ way ∈ ways, Parts (way 3) (way 4)
    (issue [1, 2] ++ answers 1 (ask {1, 2, 3} [0, 11, 12, 13]) ++ answers 2 (ask {1, 2, 3} [0, 11, 12, 13])) := by
  refine parts_of (l := issue [1, 2] ++ answers 1 (ask {1, 2, 3} [0, 11, 12, 13]) ++ answers 2 (ask {1, 2, 3} [0, 11, 12, 13]))
    (by simp [Runs, tell, note, answers, issue]) (by simp [Runs, tell, note, answers, issue]) (by simp [Runs, tell, note, answers, issue]) fun w s c v => ?_
  simp only [ways, Parts, List.forall_mem_cons, v, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  clear v
  simp [triv0, triv1, triv2, triv3, triv4, enough_home c, honest_static c, Log.Approved, Log.Answered, Log.Released,
      Log.Echoed, party, s.started, s.noted, tell, note, answers, issue, ask_eq, sets, and_assoc, or_and_right, and_or_left,
      exists_or, or_imp, forall_and]
theorem levels : Levels := fun way h => ⟨level0 way h, level1 way h, level2 way h, level3 way h⟩
theorem four_without_three : FourWithoutThree := by
  refine parts_of (l := issue [1] ++ answers 1 (ask {1, 2, 5} [0, 11, 12]) ++ answers 2 (ask {1, 2, 5} [0, 11, 12]))
    (by simp [Runs, tell, note, answers, issue]) (by simp [Runs, tell, note, answers, issue]) (by simp [Runs, tell, note, answers, issue]) fun w s c v => ?_
  simp only [FourWithoutThree, Parts, v]
  clear v
  simp [triv0, triv1, triv2, triv3, triv4, enough_home c, honest_static c, Log.Approved, Log.Answered, Log.Released,
      Log.Echoed, party, s.started, s.noted, tell, note, answers, issue, ask_eq, sets, and_assoc, or_and_right, and_or_left,
      exists_or, or_imp, forall_and]
theorem outsider : Outsider := by
  refine parts_of (l := answers 1 (ask {1, 2, 5}) ++ answers 2 (ask {1, 2, 5}) ++ answers 3 (ask {1, 2, 5}))
    (by simp [Runs, tell, note, answers, issue]) (by simp [Runs, tell, note, answers, issue]) (by simp [Runs, tell, note, answers, issue]) fun w s c v => ?_
  simp only [Outsider, Parts, List.forall_mem_cons, v, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  clear v
  simp [triv0, triv1, triv2, triv3, triv4, enough_home c, honest_static c, Log.Approved, Log.Answered, Log.Released,
      Log.Echoed, party, s.started, s.noted, tell, note, answers, issue, ask_eq, sets, and_assoc, or_and_right, and_or_left,
      exists_or, or_imp, forall_and]
theorem ways_part : Ways := by
  constructor
  · refine parts_of (l := [tell 1 0 (.sign (ask {1, 2, 5})), tell 2 0 (.sign (ask {1, 2, 5}))] ++
      answers 1 (ask {1, 2, 5} [] 1) 1 1 ++ answers 2 (ask {1, 2, 5} [] 1) 1 1) (by simp [Runs, tell, note, answers, issue]) (by simp [Runs, tell, note, answers, issue]) (by simp [Runs, tell, note, answers, issue]) fun w s c v level => ?_
    simp only [Parts, v]
    clear v
    match level with
    | 0 => simp [triv0, triv1, triv2, triv3, triv4, enough_home c, honest_static c, Log.Approved, Log.Answered, Log.Released,
        Log.Echoed, party, s.started, s.noted, tell, note, answers, issue, ask_eq, sets, and_assoc, or_and_right, and_or_left,
        exists_or, or_imp, forall_and]; simp [home]
    | 1 | 2 | 3 | 4 => simp [triv0, triv1, triv2, triv3, triv4, enough_home c, honest_static c, Log.Approved, Log.Answered, Log.Released,
        Log.Echoed, party, s.started, s.noted, tell, note, answers, issue, ask_eq, sets, and_assoc, or_and_right, and_or_left,
        exists_or, or_imp, forall_and]
  · refine parts_of (l := answers 1 (ask {1, 2, 5}) 1 ++ answers 2 (ask {1, 2, 5}) 2)
      (by simp [Runs, tell, note, answers, issue]) (by simp [Runs, tell, note, answers, issue]) (by simp [Runs, tell, note, answers, issue]) fun w s c v level h => ?_
    simp only [Parts, v]
    clear v
    match level with
    | 0 => exact absurd rfl h
    | 1 | 2 | 3 | 4 => simp [triv0, triv1, triv2, triv3, triv4, enough_home c, honest_static c, Log.Approved, Log.Answered, Log.Released,
        Log.Echoed, party, s.started, s.noted, tell, note, answers, issue, ask_eq, sets, and_assoc, or_and_right, and_or_left,
        exists_or, or_imp, forall_and]
theorem no_excuse : NoExcuse := by
  intro way hw level other
  have ne : (other = home ↔ False) ∧ (home = other ↔ False) := by simp [other, home]
  refine parts_of (l := answers 1 (ask {1, 2, 5} [] 0 other) ++ answers 2 (ask {1, 2, 5} [] 0 other) ++
    [tell 1 1 (.coordinate (ask {1, 2, 5})), note 1 1 (.release 1), tell 2 1 (.other []), note 2 1 (.release 1)])
    (by simp [Runs, tell, note, answers, issue]) (by simp [Runs, tell, note, answers, issue]) (by simp [Runs, tell, note, answers, issue]) fun w s c v => ?_
  simp only [ways, List.mem_cons, List.not_mem_nil, or_false] at hw
  clear_value other
  rcases hw with rfl | rfl | rfl <;> simp only [v] <;> clear v <;>
    match level with
    | 0 | 1 | 2 | 3 | 4 => simp [triv0, triv1, triv2, triv3, triv4, enough_home c, honest_static c, Log.Approved, Log.Answered, Log.Released,
        Log.Echoed, party, s.started, s.noted, tell, note, answers, issue, ask_eq, sets, and_assoc, or_and_right, and_or_left,
        exists_or, or_imp, forall_and]; simp [ne]
end Common.Threshold.Steps
