import Ogive.Proof.Integers.KitTable
/-! # The rule Table ends by itself

The alias table runs one turn for each index. A turn takes one index off the two lists, and a state with an empty list stays as it is. So
the turns are enough: at the end one list is empty, and further turns change nothing. At the two tables of the rows the empty list is `small`. -/
namespace Ogive.Alias

/-- A state at which the loop of the rule has ended. -/
def Ended (t : Alias) : Prop := t.small = [] ∨ t.large = []

theorem step_ended {t : Alias} (h : t.Ended) : t.step = t := by
  obtain ⟨n, thr, al, small, large⟩ := t
  rcases h with h | h <;> (dsimp only at h; subst h)
  · rfl
  · cases small <;> rfl

theorem step_shorter {t : Alias} (h : ¬ t.Ended) : t.step.small.length + t.step.large.length + 1 = t.small.length + t.large.length := by
  obtain ⟨n, thr, al, _ | ⟨s, small⟩, _ | ⟨g, large⟩⟩ := t <;> simp [Ended] at h
  simp only [step]
  split_ifs <;> simp <;> omega

theorem ended_after : ∀ (k : ℕ) (t : Alias), t.small.length + t.large.length ≤ k → (step^[k] t).Ended
  | 0, t, h => Or.inl (List.eq_nil_of_length_eq_zero (by simp at h ⊢; exact h.1))
  | k + 1, t, h => by
    by_cases e : t.Ended
    · rw [Function.iterate_fixed (step_ended e)]; exact e
    · rw [Function.iterate_succ_apply]; exact ended_after k _ (by have := step_shorter e; omega)

/-- The table of each list of masses is a state at which the loop has ended. -/
theorem of_ended (n : List ℕ) : (Alias.of n).Ended := by
  refine ended_after _ _ ?_
  have := List.length_eq_length_filter_add (l := (List.range n.length).reverse) (fun i => decide (n.getD i 0 < 2 ^ 80))
  simp only [List.length_reverse, List.length_range] at this
  have e : ((List.range n.length).reverse.filter fun i => decide (2 ^ 80 ≤ n.getD i 0)) =
      (List.range n.length).reverse.filter fun i => !decide (n.getD i 0 < 2 ^ 80) :=
    List.filter_congr fun i _ => by rw [← decide_not]; exact decide_eq_decide.2 not_lt.symm
  dsimp only
  rw [e]; omega

/-- Further turns change nothing. -/
theorem of_enough (n : List ℕ) (k : ℕ) : step^[k] (Alias.of n) = Alias.of n := Function.iterate_fixed (step_ended (of_ended n)) k

/-- At the two tables that the rows use, the list small is the empty one, which is the rule's own test. -/
theorem of_small : ∀ g ∈ [3, 4], (Alias.of (lowMasses g)).small = [] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  rw [Ogive.Ints.Kit.low_three, Ogive.Ints.Kit.low_four]
  decide +kernel
end Ogive.Alias
