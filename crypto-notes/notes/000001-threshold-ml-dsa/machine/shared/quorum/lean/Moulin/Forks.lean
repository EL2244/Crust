import Moulin.Game
/-! Controls on states written by hand: a session is broken, and is not if one condition fails. No theorem on security uses them. -/
namespace Threshold.Moulin.Forks
open Classical

/-- Three of four with the overlap 3 and party 0 corrupt, and a batch of all four with the first w as holders. -/
def W4 : Num → Com := fun _ => ⟨3, 1, 4, 3, [0]⟩
def taskF (w : Nat) : Bytes := List.replicate 64 0 ++ [32, 2, w, 4, 0, 1, 2, 3]
/-- A process of party i on the coins u and the nonces ns, which has taken the requests l ++ l' and answered up to the end of l. -/
def procF (w i u : Nat) (ns l l' : List Nat) : Proc Unit :=
  let c : List Nat → List Call := fun l => ⟨.first, 0, ns, [], []⟩ :: l.map fun n => ⟨.begin, 0, [n], [], []⟩
  ⟨(0, i), ⟨.batch, 0, taskF w, [], [u]⟩, c (l ++ l'), c l, ()⟩
def worldF (l : List (Proc Unit)) : World Unit := { start Unit with procs := l }
/-- Two processes of party i that have answered different requests. -/
def twoF (w i : Nat) : List (Proc Unit) := [procF w i 0 [] [0] [], procF w i 0 [] [1] []]

theorem sets_task : ∀ w ∈ [2, 3], setOf (taskF w) = [0, 1, 2, 3] ∧ holders (taskF w) = [0, 1, 2].take w := by decide +kernel
theorem honest_f (d : Num) : ∀ i ∈ [1, 2, 3], Honest W4 (d, i) := by unfold Honest W4; dsimp only; decide
/-- A broken session is the session of a process. -/
theorem broken_run {w : World Unit} (h : w.NoGood W4) : ∃ P ∈ w.procs, ∃ ns L, Supports W4 P.run L ∧
    (∀ p ∈ places W4 P.run, Honest W4 p → ∃ Q ∈ w.procs, Q.In W4 p P.run ns) ∧ ∀ p ∈ L, Honest W4 p → w.Cloned W4 p P.run ns := by
  obtain ⟨⟨b, d, d', inp⟩, ns, L, q, a, c⟩ := h
  obtain ⟨p, m, y⟩ : ∃ p ∈ L, Honest W4 p := by
    cases b with
    | true =>
      simp only [Supports, if_true] at q
      obtain ⟨-, q2, q3, q4, q5, q6⟩ := q
      refine byContradiction fun n => ?_
      have := q4.length_le_of_subset (l₂ := [(d, 0)]) fun p m => by
        obtain ⟨i, k, rfl⟩ := List.mem_map.1 (q5 m)
        have : i ∈ [0] := byContradiction fun z => n ⟨_, m, q2 i k, z⟩
        simpa using this
      simp [W4, Com.gap, Com.least] at *; omega
    | false =>
      have m : (d', 1) ∈ parties W4 d' := List.mem_map.2 ⟨1, by simp [W4], rfl⟩
      refine ⟨(d', 1), ?_, honest_f _ _ (by simp)⟩
      simp only [Supports, Bool.false_eq_true, if_false] at q
      simp only [q, places, Bool.false_eq_true, if_false]
      split
      · next e => cases e; exact m
      · exact List.mem_append_right _ m
  obtain ⟨P, p, -, -, k, -⟩ := c p m y
  exact ⟨P, p, ns, L, k.2.1 ▸ ⟨q, a, c⟩⟩
theorem carries {L} (q : Supports W4 (true, 0, 0, taskF 3) L) : (0, 2) ∈ L := byContradiction fun n => by
  simp only [Supports, if_true, (sets_task 3 (by simp)).2] at q
  have := q.2.2.2.1.length_le_of_subset (l₂ := [(0, 0), (0, 1)]) fun p m => by
    have := q.2.2.2.2.1 m
    have : p ≠ (0, 2) := fun z => n (z ▸ m)
    simp_all
  exact absurd (Nat.le_trans q.2.2.2.2.2 this) (by decide)
theorem unbroken {l : List (Proc Unit)} (r : ∀ P ∈ l, P.run = (true, 0, 0, taskF 3))
    (h : ∀ ns, ¬ (worldF l).Cloned W4 (0, 2) (true, 0, 0, taskF 3) ns) : ¬ (worldF l).NoGood W4 := fun g => by
  obtain ⟨P, p, ns, L, q, -, c⟩ := broken_run g
  rw [r P p] at c q
  exact h ns (c _ (carries q) (honest_f _ _ (by simp)))

/-- **Both honest holders are forked, and the fourth party has joined: the session is broken.** -/
theorem broken_yes : (worldF (twoF 3 1 ++ twoF 3 2 ++ [procF 3 3 0 [] [] []])).NoGood W4 := by
  have e := sets_task 3 (by simp)
  have z : ∀ i l, (procF 3 i 0 [] l []).In W4 (0, i) (true, 0, 0, taskF 3) [] := fun i l => ⟨rfl, rfl, _, rfl, List.take_nil⟩
  refine ⟨(true, 0, 0, taskF 3), [], [(0, 0), (0, 1), (0, 2)], by simp only [Supports, if_true, e.2]; decide, fun p m h => ?_, fun p m h => ?_⟩
  · simp only [places, if_true, e.1, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl
    · exact absurd List.mem_cons_self h.2
    · exact ⟨_, by simp [worldF, twoF], z 1 [0]⟩
    · exact ⟨_, by simp [worldF, twoF], z 2 [0]⟩
    · exact ⟨_, by simp [worldF, twoF], z 3 []⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    · exact absurd List.mem_cons_self h.2
    · exact ⟨_, by simp [worldF, twoF], _, by simp [worldF, twoF], z 1 [0], z 1 [1], rfl, by simp [procF], by simp [procF]⟩
    · exact ⟨_, by simp [worldF, twoF], _, by simp [worldF, twoF], z 2 [0], z 2 [1], rfl, by simp [procF], by simp [procF]⟩
/-- **It is not broken** if the second process of holder 2 is absent (with the fourth party forked in its place), has taken no request, has refused its
request, runs on other coins or is in a session with other nonces. -/
theorem broken_needs_fork : ∀ l ∈ [twoF 3 3, [procF 3 2 0 [] [] []], [procF 3 2 0 [] [] [1]], [procF 3 2 1 [] [1] []], [procF 3 2 0 [7] [1] []]],
    ¬ (worldF (twoF 3 1 ++ [procF 3 2 0 [] [0] [], procF 3 3 0 [] [] []] ++ l)).NoGood W4 := by
  have n : (places W4 (true, 0, 0, taskF 3)).length = 4 := by simp [places, (sets_task 3 (by simp)).1]
  intro l m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl <;> refine unbroken (by simp [twoF, procF, Proc.run]) fun ns => ?_ <;>
    simp [World.Cloned, Proc.In, worldF, twoF, procF, Proc.run, n] <;> grind
/-- Nor if the fourth party has not joined, if the task names too few holders, or if the second process of holder 2 has another task. -/
theorem broken_needs_all : ¬ (worldF (twoF 3 1 ++ twoF 3 2)).NoGood W4 ∧
    ¬ (worldF (twoF 2 1 ++ twoF 2 2 ++ twoF 2 3)).NoGood W4 ∧
    ¬ (worldF (twoF 3 1 ++ [procF 3 2 0 [] [0] [], procF 3 3 0 [] [] [], procF 4 2 0 [] [1] []])).NoGood W4 := by
  refine ⟨fun g => ?_, fun g => ?_, fun g => ?_⟩ <;> obtain ⟨P, p, ns, L, q, a, c⟩ := broken_run g
  · rw [show P.run = (true, 0, 0, taskF 3) by revert P; simp [worldF, twoF, procF, Proc.run]] at a
    obtain ⟨Q, m, k, -⟩ := a (0, 3) (by simp [places, (sets_task 3 (by simp)).1]) (honest_f _ _ (by simp))
    revert Q; simp [worldF, twoF, procF]
  · rw [show P.run = (true, 0, 0, taskF 2) by revert P; simp [worldF, twoF, procF, Proc.run]] at q
    simp only [Supports, if_true, (sets_task 2 (by simp)).2] at q
    exact absurd q.2.2.1 (by decide)
  · have ne : taskF 4 ≠ taskF 3 := by decide +kernel
    rcases (show P.run = (true, 0, 0, taskF 3) ∨ P.run = (true, 0, 0, taskF 4) by revert P; simp [worldF, twoF, procF, Proc.run]) with e | e <;> rw [e] at a c q
    · have := c (0, 2) (carries q) (honest_f _ _ (by simp))
      simp [World.Cloned, Proc.In, worldF, twoF, procF, Proc.run, ne] at this
    · obtain ⟨Q, m, k, r, -⟩ := a (0, 1) (List.mem_map.2 ⟨1, by decide +kernel, rfl⟩) (honest_f _ _ (by simp))
      revert Q; simp [worldF, twoF, procF, Proc.run, ne.symm]
/-- **Nor if all four parties hold the batch**, since then two quorums meet in four. -/
theorem broken_needs_overlap : ¬ (worldF (twoF 4 1 ++ twoF 4 2 ++ [procF 4 3 0 [] [] []])).NoGood W4 := fun g => by
  obtain ⟨P, p, ns, L, q, -, c⟩ := broken_run g
  rw [show P.run = (true, 0, 0, taskF 4) by revert P; simp [worldF, twoF, procF, Proc.run]] at c q
  have e : holders (taskF 4) = [0, 1, 2, 3] := by decide +kernel
  simp only [Supports, if_true, e] at q
  have m : (0, 3) ∈ L := byContradiction fun n => by
    have := q.2.2.2.1.length_le_of_subset (l₂ := [(0, 0), (0, 1), (0, 2)]) fun p m => by
      have := q.2.2.2.2.1 m
      have : p ≠ (0, 3) := fun z => n (z ▸ m)
      simp_all
    exact absurd (Nat.le_trans q.2.2.2.2.2 this) (by decide)
  have := c _ m (honest_f _ _ (by simp))
  simp [World.Cloned, Proc.In, worldF, twoF, procF, Proc.run] at this
/-- Values of gap: at 17 of 25 for the overlaps 17, 13 and 9, with a half rounded up, and where the least size of a run decides. -/
theorem gap_values : (∀ b ∈ [17, 13, 9], Com.gap ⟨17, 8, 25, b, []⟩ 25 = b) ∧ Com.gap ⟨17, 8, 25, 17, []⟩ 24 = 18 ∧ Com.gap ⟨5, 1, 5, 2, []⟩ 5 = 5 := by decide

end Threshold.Moulin.Forks

/-- info: 'Threshold.Moulin.Forks.broken_yes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Forks.broken_yes
/-- info: 'Threshold.Moulin.Forks.broken_needs_fork' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Forks.broken_needs_fork
/-- info: 'Threshold.Moulin.Forks.broken_needs_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Forks.broken_needs_all
/-- info: 'Threshold.Moulin.Forks.broken_needs_overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Forks.broken_needs_overlap
/-- info: 'Threshold.Moulin.Forks.gap_values' does not depend on any axioms -/
#guard_msgs in #print axioms Threshold.Moulin.Forks.gap_values
