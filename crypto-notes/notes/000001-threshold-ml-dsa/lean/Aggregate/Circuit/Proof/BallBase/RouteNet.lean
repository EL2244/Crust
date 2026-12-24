import Aggregate.Circuit.Proof.BallBase.Sem

namespace Aggregate.Circuit.Rounds.Circ.Route

variable (s : ℕ → ℕ)

def swOf (l p : ℕ) : ℕ := p / 2 ^ (l + 1) * 2 ^ l + p % 2 ^ l

def partner (l p : ℕ) : ℕ := if p / 2 ^ l % 2 = 0 then p + 2 ^ l else p - 2 ^ l

theorem nacc_succ (k : ℕ) : nacc s (k + 1) = nacc s k + if nacc s k < 49 ∧ s k ≤ 207 + nacc s k then 1 else 0 := rfl

theorem nacc_le_add (a : ℕ) : ∀ b, nacc s (a + b) ≤ nacc s a + b
  | 0 => le_rfl
  | b + 1 => by
      have := nacc_le_add a b
      rw [← add_assoc, nacc_succ]; split_ifs <;> omega

theorem nacc_mono (a : ℕ) : ∀ b, nacc s a ≤ nacc s (a + b)
  | 0 => le_rfl
  | b + 1 => by
      have := nacc_mono a b
      rw [← add_assoc, nacc_succ]; split_ifs <;> omega

theorem nacc_mono' {a b : ℕ} (h : a ≤ b) : nacc s a ≤ nacc s b := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h; exact nacc_mono s a c

theorem nacc_le' {a b : ℕ} (h : a ≤ b) : nacc s b ≤ nacc s a + (b - a) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h; simpa using nacc_le_add s a c

theorem nacc_lt_of_acc {k m : ℕ} (hk : nacc s k < 49 ∧ s k ≤ 207 + nacc s k) (h : k < m) :
    nacc s k + 1 ≤ nacc s m := by
  have h1 : nacc s (k + 1) = nacc s k + 1 := by rw [nacc_succ, if_pos hk]
  have := nacc_mono' s (show k + 1 ≤ m by omega)
  omega

theorem nacc_le49 : ∀ k, nacc s k ≤ 49
  | 0 => by simp [nacc]
  | k + 1 => by have := nacc_le49 k; rw [nacc_succ]; split_ifs with h <;> omega

end Aggregate.Circuit.Rounds.Circ.Route

namespace Aggregate.Circuit.Rounds.Circ.Route

variable (s : ℕ → ℕ)

def accB (k : ℕ) : Bool := decide (nacc s k < 49 ∧ s k ≤ 207 + nacc s k)

theorem filter_length : ∀ n, ((List.range n).filter (accB s)).length = nacc s n
  | 0 => rfl
  | n + 1 => by
      rw [List.range_succ, List.filter_append, List.length_append, filter_length n, nacc_succ]
      by_cases h : nacc s n < 49 ∧ s n ≤ 207 + nacc s n
      · have : accB s n = true := by simp [accB, h]
        simp [List.filter, this, h]
      · have : accB s n = false := by simp [accB, h]
        simp [List.filter, this, h]

end Aggregate.Circuit.Rounds.Circ.Route
