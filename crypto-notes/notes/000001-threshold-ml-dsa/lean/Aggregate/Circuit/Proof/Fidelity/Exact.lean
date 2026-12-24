import Mathlib.Tactic.Push
import Aggregate.Circuit.Statement.Fidelity.ExactMeaning

/-! # What the test exact shows: proof -/

namespace Aggregate.Iop.Fidelity.Tie

theorem marks_go (l : List Nat) (a : Array Bool) (b : Bool) :
    let r := l.foldl (init := (a, b)) fun (a, ok) x => (a.setIfInBounds x true, ok && !a.getD x true)
    (r.2 = true → b = true ∧ l.Nodup ∧ ∀ x ∈ l, a.getD x true = false) ∧
      ∀ i, r.1.getD i false = true → i ∈ l ∨ a.getD i false = true := by
  induction l generalizing a b with
  | nil => simp
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := ih (a.setIfInBounds x true) (b && !a.getD x true)
    have get (i d) : (a.setIfInBounds x true).getD i d = if i = x ∧ x < a.size then true else a.getD i d := by
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
      by_cases e : x = i
      · subst e
        by_cases l : x < a.size
        · simp [l]
        · simp [l]
      · simp [e, Ne.symm e]
    refine ⟨fun h => ?_, fun i h => ?_⟩
    · obtain ⟨q1, q2, q3⟩ := h1 h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at q1
      have lt : x < a.size := by
        by_contra c
        simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt c)] at q1
      refine ⟨q1.1, List.nodup_cons.2 ⟨fun m => by simpa [get, lt] using q3 x m, q2⟩, fun y hy => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact q1.2
      · have := q3 y hy
        rw [get] at this
        split at this
        · cases this
        · exact this
    · rcases h2 i h with m | m
      · exact .inl (List.mem_cons_of_mem _ m)
      · rw [get] at m
        split at m
        · next c => exact .inl (c.1 ▸ List.mem_cons_self)
        · exact .inr m

theorem exact_means : Exact := by
  intro C _ _ _ val L ly P s h T z
  simp only [exact, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, -⟩, -⟩, -⟩, h3⟩ := h
  refine ⟨((marks_go _ _ _).1 h1).2.1, fun i hi t ht => ?_, ((marks_go _ _ _).1 h3).2.1⟩
  have lt : i < T.size := by
    by_contra c
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt c)] at ht
  rcases h2 i lt with m | m
  · rcases (marks_go _ _ _).2 i m with m | m
    · exact (hi m).elim
    · simp [Array.getD_eq_getD_getElem?, Array.getElem?_replicate] at m
      split at m <;> simp at m
  · simp only [same, List.append_nil, List.all_eq_true, decide_eq_true_eq] at m
    exact m t ht

end Aggregate.Iop.Fidelity.Tie
