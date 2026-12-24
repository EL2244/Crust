import Gyre.Async.Statement.Circuit.Base

noncomputable section
namespace Gyre.Async.Arith
open Classical Finset

namespace Carry

theorem sum_lt {B : ℕ} {v : ℕ → ℕ} (hv : ∀ i, v i < B) (m : ℕ) : ∑ i ∈ range m, B ^ i * v i < B ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, pow_succ]
    calc _ < B ^ m * (v m + 1) := by rw [mul_add, mul_one]; omega
      _ ≤ B ^ m * B := Nat.mul_le_mul_left _ (hv m)

theorem digit_sum {B : ℕ} {v : ℕ → ℕ} (hv : ∀ i, v i < B) {m j : ℕ} (hj : j < m) :
    (∑ i ∈ range m, B ^ i * v i) / B ^ j % B = v j := by
  have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (hv 0)
  induction j generalizing v m with
  | zero =>
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have : ∑ i ∈ range (m + 1), B ^ i * v i = v 0 + B * ∑ i ∈ range m, B ^ i * v (i + 1) := by
      rw [sum_range_succ', mul_sum, add_comm]
      simp [pow_succ, mul_comm, mul_assoc]
    rw [this, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hv 0)]
  | succ j ih =>
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have : ∑ i ∈ range (m + 1), B ^ i * v i = v 0 + B * ∑ i ∈ range m, B ^ i * v (i + 1) := by
      rw [sum_range_succ', mul_sum, add_comm]
      simp [pow_succ, mul_comm, mul_assoc]
    rw [this, pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt (hv 0), zero_add]
    exact ih (fun i => hv (i + 1)) (by omega)

theorem nth_lt {n B : ℕ} (hB : 0 < B) {v : Fin n → ℕ} (hv : ∀ i, v i < B) (i : ℕ) : nth v i < B := by
  unfold nth
  split_ifs
  · exact hv _
  · exact hB

theorem nth_val {α : Type} [Zero α] {n : ℕ} (v : Fin n → α) (i : Fin n) : nth v i = v i := by
  simp [nth]

end Carry

end Gyre.Async.Arith
