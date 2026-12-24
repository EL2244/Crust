import Mathlib.Tactic.Linarith
import MoulinHelped.Fallback.Rule
/-! A log that follows the rule meets its bounds. -/
namespace MoulinHelped.Fallback
theorem Bounded.cons {L l} (h : Bounded L l) (x : Spent) (n : ℕ) (hn : 0 < n) (hs : x.signatures ≤ x.attempts) (hh : x.helpers = 0 → x.linked)
    (hf : x.four ↔ allows L l x.msg n x.linked ≠ 0) (ha : x.four → x.attempts ≤ allows L l x.msg n x.linked) : Bounded L (x :: l) := fun y l' s => by
  rcases List.suffix_cons_iff.1 s with e | s
  · cases e
    simp only [allows] at hf ha
    refine ⟨hs, hh, fun c => ?_, fun c => ?_⟩
    · rw [if_pos c] at hf ha
      have f := hf.2 (by omega)
      exact ⟨f, by have := ha f; omega⟩
    · rw [if_neg (not_lt.2 c)] at hf
      rw [hf]; split_ifs with k <;> simp [k]; omega
  · exact h y l' s
theorem since_le (l : Log) : since (fun x => x.four ∧ x.linked) l ≤ since (·.four) l := by
  induction l with
  | nil => exact le_rfl
  | cons x l ih => simp only [since, decide_eq_true_eq]; split_ifs with a b c <;> first | omega | exact absurd b.1 c
theorem Bounded.linked {L log} (h : Bounded L log) : LinkedBounded L log := fun l s m => by
  induction l with
  | nil => simp [count, since]
  | cons x l ih =>
    have ih := ih ((List.suffix_cons ..).trans s)
    obtain ⟨-, -, lo, hi⟩ := h x l s
    have a := since_le l
    have b := since_le (l.filter (·.msg = x.msg))
    simp only [count] at ih lo hi ⊢
    by_cases f : x.four ∧ x.linked
    · have := (lo (not_le.1 fun c => (hi c).1 f.1 f.2)).2
      by_cases e : x.msg = m
      · subst e; simp only [List.filter_cons, decide_true, if_true, since, f, and_self]; split_ifs <;> omega
      · simp only [List.filter_cons, e, decide_false, Bool.false_eq_true, if_false, since, f, and_self, decide_true, if_true]; split_ifs <;> omega
    · by_cases e : x.msg = m
      · subst e; simp only [List.filter_cons, decide_true, if_true, since, f, decide_false, Bool.false_eq_true, if_false]; split_ifs <;> omega
      · simp only [List.filter_cons, e, decide_false, Bool.false_eq_true, if_false, since, f]; split_ifs <;> omega
end MoulinHelped.Fallback
