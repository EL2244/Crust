import Aggregate.Circuit.Proof.BallBase.Sem

namespace Aggregate.Circuit.Rounds.Circ

theorem bval_succ (f : ℕ → Bool) (n : ℕ) : bval f (n + 1) = bval f n + if f n then 2 ^ n else 0 := by
  unfold bval; rw [Finset.sum_range_succ]

theorem bval_lt (f : ℕ → Bool) : ∀ n, bval f n < 2 ^ n
  | 0 => by simp [bval]
  | n + 1 => by
      rw [bval_succ, pow_succ]
      have := bval_lt f n
      split_ifs <;> omega

theorem testBit_bval (f : ℕ → Bool) : ∀ n j, (bval f n).testBit j = (decide (j < n) && f j)
  | 0, j => by simp [bval]
  | n + 1, j => by
      rw [bval_succ]
      have ih := testBit_bval f n j
      have hl := bval_lt f n
      by_cases hf : f n
      · rw [if_pos hf, Nat.add_comm]
        rcases Nat.lt_trichotomy j n with h | rfl | h
        · rw [Nat.testBit_two_pow_add_gt h, ih]; simp [h, show j < n + 1 by omega]
        · rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hl]; simp [hf]
        · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : 2 ^ n + bval f n < 2 ^ (n + 1))
            (Nat.pow_le_pow_right (by norm_num) h))]
          simp; omega
      · rw [if_neg hf, Nat.add_zero, ih]
        by_cases hj : j = n
        · subst hj; simp [hf]
        · simp only [show (j < n) = (j < n + 1) from propext (by omega)]

theorem bval_congr {f g : ℕ → Bool} {n : ℕ} (h : ∀ i < n, f i = g i) : bval f n = bval g n :=
  Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.1 hi)]

theorem bval_testBit (x n : ℕ) (hx : x < 2 ^ n) : bval (fun i => x.testBit i) n = x := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_bval]
  by_cases hj : j < n
  · simp [hj]
  · simp only [hj, decide_false, Bool.false_and]
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega)))).symm

end Aggregate.Circuit.Rounds.Circ
