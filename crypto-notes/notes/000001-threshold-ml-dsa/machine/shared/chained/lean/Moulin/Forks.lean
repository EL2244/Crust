import Moulin.Game
/-! Controls on states written by hand: a session is broken, and is not if one condition fails; a message is signed, and is not if one condition fails.
No theorem on security uses them. -/
namespace Threshold.Moulin.Forks
open Classical

/-- Three of four with party 0 corrupt, and a batch of all four with the first w as signers. -/
def W4 : Num → Com := fun _ => ⟨3, 1, 4, [0]⟩
def taskF (w : Nat) : Bytes := List.replicate 64 0 ++ [32, 2, w, 4, 0, 1, 2, 3]
/-- A process of party i on the coins u and the nonces ns, which has taken the requests l ++ l' and answered up to the end of l. -/
def procF (w i u : Nat) (ns l l' : List Nat) : Proc Unit :=
  let c : List Nat → List Call := fun l => ⟨.first, 0, ns, [], []⟩ :: l.map fun n => ⟨.begin, 0, [n], [], []⟩
  ⟨(0, i), ⟨.batch, 0, taskF w, [], [u]⟩, c (l ++ l'), c l, ()⟩
def worldF (l : List (Proc Unit)) : World Unit := { start Unit with procs := l }
/-- Two processes of party i that have answered different requests. -/
def twoF (w i : Nat) : List (Proc Unit) := [procF w i 0 [] [0] [], procF w i 0 [] [1] []]

theorem sets_task : ∀ w ∈ [2, 3], setOf (taskF w) = [0, 1, 2, 3] ∧ signers (taskF w) = [0, 1, 2].take w := by decide +kernel
theorem honest_f (d : Num) : ∀ i ∈ [1, 2, 3], Honest W4 (d, i) := by unfold Honest W4; dsimp only; decide
/-- A broken session is the session of a process. -/
theorem broken_run {w : World Unit} (h : w.NoGood W4) : ∃ P ∈ w.procs, ∃ ns, (P.run.1 → Quorum W4 P.run.2.1 (signers P.run.2.2.2)) ∧
    (∀ p ∈ places W4 P.run, Honest W4 p → ∃ Q ∈ w.procs, Q.In W4 p P.run ns) ∧ ∀ p ∈ bearers W4 P.run, Honest W4 p → w.Cloned W4 p P.run ns := by
  obtain ⟨⟨b, d, d', inp⟩, ns, q, a, c⟩ := h
  obtain ⟨p, m, y⟩ : ∃ p ∈ bearers W4 (b, d, d', inp), Honest W4 p := by
    cases b with
    | true =>
      obtain ⟨i, m, y⟩ : ∃ i ∈ signers inp, Honest W4 (d, i) := byContradiction fun n => by
        have := (q rfl).2.1.length_le_of_subset (l₂ := [0]) fun i m => byContradiction fun z => n ⟨i, m, (q rfl).2.2 i m, z⟩
        have := (q rfl).1; simp [W4] at *; omega
      exact ⟨_, List.mem_map.2 ⟨i, m, rfl⟩, y⟩
    | false =>
      have m : (d', 1) ∈ parties W4 d' := List.mem_map.2 ⟨1, by simp [W4], rfl⟩
      refine ⟨(d', 1), ?_, honest_f _ _ (by simp)⟩
      simp only [bearers, places, Bool.false_eq_true, if_false]
      split
      · next e => cases e; exact m
      · exact List.mem_append_right _ m
  obtain ⟨P, p, -, -, k, -⟩ := c p m y
  exact ⟨P, p, ns, k.2.1 ▸ ⟨q, a, c⟩⟩
theorem unbroken {l : List (Proc Unit)} (r : ∀ P ∈ l, P.run = (true, 0, 0, taskF 3))
    (h : ∀ ns, ¬ (worldF l).Cloned W4 (0, 2) (true, 0, 0, taskF 3) ns) : ¬ (worldF l).NoGood W4 := fun g => by
  obtain ⟨P, p, ns, -, -, c⟩ := broken_run g
  rw [r P p] at c
  exact h ns (c _ (by simp [bearers, (sets_task 3 (by simp)).2]) (honest_f _ _ (by simp)))

/-- **Both honest signers are forked, and the helper has joined: the session is broken.** -/
theorem broken_yes : (worldF (twoF 3 1 ++ twoF 3 2 ++ [procF 3 3 0 [] [] []])).NoGood W4 := by
  have e := sets_task 3 (by simp)
  have z : ∀ i l, (procF 3 i 0 [] l []).In W4 (0, i) (true, 0, 0, taskF 3) [] := fun i l => ⟨rfl, rfl, _, rfl, List.take_nil⟩
  refine ⟨(true, 0, 0, taskF 3), [], fun _ => by rw [e.2]; unfold Quorum W4; decide, fun p m h => ?_, fun p m h => ?_⟩
  · simp only [places, if_true, e.1, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl
    · exact absurd List.mem_cons_self h.2
    · exact ⟨_, by simp [worldF, twoF], z 1 [0]⟩
    · exact ⟨_, by simp [worldF, twoF], z 2 [0]⟩
    · exact ⟨_, by simp [worldF, twoF], z 3 []⟩
  · simp only [bearers, if_true, e.2, List.take, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    · exact absurd List.mem_cons_self h.2
    · exact ⟨_, by simp [worldF, twoF], _, by simp [worldF, twoF], z 1 [0], z 1 [1], rfl, by simp [procF], by simp [procF]⟩
    · exact ⟨_, by simp [worldF, twoF], _, by simp [worldF, twoF], z 2 [0], z 2 [1], rfl, by simp [procF], by simp [procF]⟩
/-- **It is not broken** if the second process of signer 2 is absent (with the helper forked in its place), has taken no request, has refused its
request, runs on other coins or is in a session with other nonces. -/
theorem broken_needs_fork : ∀ l ∈ [twoF 3 3, [procF 3 2 0 [] [] []], [procF 3 2 0 [] [] [1]], [procF 3 2 1 [] [1] []], [procF 3 2 0 [7] [1] []]],
    ¬ (worldF (twoF 3 1 ++ [procF 3 2 0 [] [0] [], procF 3 3 0 [] [] []] ++ l)).NoGood W4 := by
  have n : (places W4 (true, 0, 0, taskF 3)).length = 4 := by simp [places, (sets_task 3 (by simp)).1]
  intro l m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl <;> refine unbroken (by simp [twoF, procF, Proc.run]) fun ns => ?_ <;>
    simp [World.Cloned, Proc.In, worldF, twoF, procF, Proc.run, n] <;> grind
/-- Nor if the helper has not joined, if the task names fewer than T signers, or if the second process of signer 2 has another task. -/
theorem broken_needs_all : ¬ (worldF (twoF 3 1 ++ twoF 3 2)).NoGood W4 ∧
    ¬ (worldF (twoF 2 1 ++ twoF 2 2 ++ twoF 2 3)).NoGood W4 ∧
    ¬ (worldF (twoF 3 1 ++ [procF 3 2 0 [] [0] [], procF 3 3 0 [] [] [], procF 4 2 0 [] [1] []])).NoGood W4 := by
  refine ⟨fun g => ?_, fun g => ?_, fun g => ?_⟩ <;> obtain ⟨P, p, ns, q, a, c⟩ := broken_run g
  · rw [show P.run = (true, 0, 0, taskF 3) by revert P; simp [worldF, twoF, procF, Proc.run]] at a
    obtain ⟨Q, m, k, -⟩ := a (0, 3) (by simp [places, (sets_task 3 (by simp)).1]) (honest_f _ _ (by simp))
    revert Q; simp [worldF, twoF, procF]
  · rw [show P.run = (true, 0, 0, taskF 2) by revert P; simp [worldF, twoF, procF, Proc.run]] at q
    have := (q rfl).1
    rw [(sets_task 2 (by simp)).2] at this
    exact absurd this (by decide)
  · have ne : taskF 4 ≠ taskF 3 := by decide +kernel
    rcases (show P.run = (true, 0, 0, taskF 3) ∨ P.run = (true, 0, 0, taskF 4) by revert P; simp [worldF, twoF, procF, Proc.run]) with e | e <;> rw [e] at a c
    · have := c (0, 2) (by simp [bearers, (sets_task 3 (by simp)).2]) (honest_f _ _ (by simp))
      simp [World.Cloned, Proc.In, worldF, twoF, procF, Proc.run, ne] at this
    · obtain ⟨Q, m, k, r, -⟩ := a (0, 1) (List.mem_map.2 ⟨1, by decide +kernel, rfl⟩) (honest_f _ _ (by simp))
      revert Q; simp [worldF, twoF, procF, Proc.run, ne.symm]

def begunF (l : List (Nat × List Nat × Nat × Nat)) : World Unit := { start Unit with begun := l.map fun x => ((0, x.1), x.2.1, [x.2.2.1], [x.2.2.2]) }
/-- **Both honest signers of a set have approved: the message is signed.** -/
theorem approved_yes : (begunF [(1, [0, 1, 2], 7, 9), (2, [0, 1, 2], 7, 9)]).Signed W4 [7] [9] :=
  ⟨0, [0, 1, 2], by unfold Quorum W4; decide, fun i m h => by
    have : i = 0 ∨ i = 1 ∨ i = 2 := by simpa using m
    rcases this with rfl | rfl | rfl
    · exact absurd List.mem_cons_self h.2
    · simp [begunF]
    · simp [begunF]⟩
/-- **It is not** if the second approval is by a party outside the set, names another set, key or message, or if the set is short of T. -/
theorem approved_needs : (∀ x ∈ [(3, [0, 1, 2], 7, 9), (2, [0, 2, 3], 7, 9), (2, [0, 1, 2], 8, 9), (2, [0, 1, 2], 7, 8)],
    ¬ (begunF [(1, [0, 1, 2], 7, 9), x]).Signed W4 [7] [9]) ∧ ¬ (begunF [(1, [1, 2], 7, 9), (2, [1, 2], 7, 9)]).Signed W4 [7] [9] := by
  have key : ∀ l, (begunF l).Signed W4 [7] [9] → ∃ x ∈ l, 3 ≤ x.2.1.length ∧ ∀ i ∈ x.2.1, i ∈ [1, 2, 3] → (i, x.2.1, 7, 9) ∈ l := fun l ⟨d, L, q, z⟩ => by
    have on : ∀ i ∈ L, Honest W4 (d, i) → (i, L, 7, 9) ∈ l := fun i m y => by
      obtain ⟨⟨_, _, _, _⟩, k, e⟩ := List.mem_map.1 (z i m y)
      simp only [Prod.mk.injEq, List.cons.injEq, and_true] at e
      obtain ⟨⟨-, rfl⟩, rfl, rfl, rfl⟩ := e
      exact k
    obtain ⟨i, m, y⟩ : ∃ i ∈ L, Honest W4 (d, i) := byContradiction fun n => by
      have := q.2.1.length_le_of_subset (l₂ := [0]) fun i m => byContradiction fun z => n ⟨i, m, q.2.2 i m, z⟩
      have := q.1; simp [W4] at *; omega
    exact ⟨_, on i m y, q.1, fun j m u => on j m (honest_f d j u)⟩
  exact ⟨fun x m g => absurd (key _ g) (by clear g; revert x; decide), fun g => absurd (key _ g) (by decide)⟩
end Threshold.Moulin.Forks

/-- info: 'Threshold.Moulin.Forks.broken_yes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Forks.broken_yes
/-- info: 'Threshold.Moulin.Forks.broken_needs_fork' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Forks.broken_needs_fork
/-- info: 'Threshold.Moulin.Forks.broken_needs_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Forks.broken_needs_all
/-- info: 'Threshold.Moulin.Forks.approved_yes' depends on axioms: [propext] -/
#guard_msgs in #print axioms Threshold.Moulin.Forks.approved_yes
/-- info: 'Threshold.Moulin.Forks.approved_needs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Forks.approved_needs
