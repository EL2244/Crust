import Aggregate.Outer.Statement.Entries

open Finset Aggregate.Iop.Decode
open scoped Classical

namespace Aggregate.Iop.Entries

def Call.Short : Call → Prop
  | .each pairLists => ∀ pairList ∈ pairLists, ∀ p ∈ pairList, p.2.length ≤ 207
  | .one M => M.length ≤ 207

theorem message_short {call : Call} (h : call.Short) (r j : ℕ) : (call.message r j).length ≤ 207 := by
  cases call with
  | one M => exact h
  | each pairLists =>
    have key : ∀ l : List (ℕ × Bytes), (∀ p ∈ l, p.2.length ≤ 207) →
        ((l.lookup j).getD []).length ≤ 207 := by
      intro l hl
      induction l with
      | nil => simp
      | cons a t ih =>
        obtain ⟨i, M⟩ := a
        rw [List.lookup_cons]
        cases j == i
        · exact ih fun p hp => hl p (List.mem_cons_of_mem _ hp)
        · exact hl _ List.mem_cons_self
    refine key _ fun p hp => ?_
    by_cases hr : r < pairLists.length
    · exact h _ (by simp [List.getD_eq_getElem?_getD, hr]) p hp
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 hr)] at hp

end Aggregate.Iop.Entries
