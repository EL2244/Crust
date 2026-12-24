import Cost.Statement.Circuit
/-! # Controls: walks that clear a table, and sums of writes under a potential -/
noncomputable section
namespace Cost.Circuit.Walks
open Classical Common Val Finset

/-- The turns that hold a pair or a number above 0. -/
def filled : Val → ℕ | .num n => if n = 0 then 0 else 1 | .pair x y => filled x + filled y + 1
/-- The filled turns of the first value that lie below a number of the second. apart does not count them. -/
def cleared : Val → Val → ℕ
  | v, .num _ => filled v.fst + filled v.snd | v, .pair x y => if v = pair x y then 0 else cleared v.fst x + cleared v.snd y
theorem parts_le (v : Val) : filled v.fst + filled v.snd ≤ filled v := by cases v <;> simp [filled, Val.fst, Val.snd]
theorem first_write : ∀ s, apart (num 0) s = filled s
  | .num n => by by_cases h : n = 0 <;> simp [apart, filled, h, eq_comm]
  | .pair x y => by simp [apart, filled, Val.fst, Val.snd, first_write x, first_write y]
/-- Summed over a run, this bounds the cleared turns by those that apart counts (proofs/counted-premises.md, Lemma 2). -/
theorem cleared_paid : ∀ s' s : Val, filled s' + cleared s s' ≤ filled s + apart s s'
  | .num n, s => by
    cases s with
    | num m => by_cases h : m = n <;> simp [cleared, apart, filled, Val.fst, Val.snd, h] <;> split_ifs <;> omega
    | pair x y => simp [cleared, apart, filled, Val.fst, Val.snd]; split_ifs <;> omega
  | .pair x y, s => by
    have := cleared_paid x s.fst; have := cleared_paid y s.snd; have := parts_le s
    by_cases h : s = pair x y
    · simp [cleared, apart, h]
    · simp only [cleared, apart, filled, if_neg h]; omega
/-- The first write and the writes of n moves come to at most room + n c, for each potential. -/
theorem kept_sum (Φ m : ℕ → ℕ) (c room : ℕ) : ∀ n, (∀ i < n, m i + Φ i ≤ c + Φ (i + 1)) → Φ n ≤ room →
    Φ 0 + ∑ i ∈ range n, m i ≤ room + n * c := fun n h r => by
  have : ∀ k ≤ n, Φ 0 + ∑ i ∈ range k, m i ≤ Φ k + k * c := fun k => by
    induction k with
    | zero => simp
    | succ k ih => intro l; have := ih (by omega); have := h k (by omega); rw [sum_range_succ, add_mul]; omega
  have := this n le_rfl; omega
end Cost.Circuit.Walks
