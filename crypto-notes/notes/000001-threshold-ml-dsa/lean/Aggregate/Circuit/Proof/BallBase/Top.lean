import Aggregate.Circuit.Proof.BallBase.Alg

open Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Rounds.Circ

theorem accK_le (s : ℕ → ℕ) : ∀ k, ∀ t < (accK s k).length, (accK s k).getD t 0 ≤ 207 + t
  | 0 => by simp [accK]
  | k + 1 => by
      intro t ht
      rw [accK_succ] at ht ⊢
      by_cases h : nacc s k < 49 ∧ s k ≤ 207 + nacc s k
      · simp only [h, and_self, if_true, List.length_append, List.length_singleton] at ht ⊢
        rcases Nat.lt_or_ge t (accK s k).length with h' | h'
        · rw [List.getD_append _ _ _ _ h']; exact accK_le s k t h'
        · have ht' : t = (accK s k).length := by omega
          rw [List.getD_append_right _ _ _ _ h', ht', Nat.sub_self, accK_length]
          simp [h.2]
      · simp only [h, if_false, List.append_nil] at ht ⊢
        exact accK_le s k t ht

end Aggregate.Circuit.Rounds.Circ
