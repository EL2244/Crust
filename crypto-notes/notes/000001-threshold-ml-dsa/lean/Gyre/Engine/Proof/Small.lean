import Gyre.Engine.Statement.Game
/-! # The luck of one query is small -/
namespace Gyre.Engine
open Common
theorem choose_le_of_le {n : ℕ} (hn : n ≤ 128) (k : ℕ) : n.choose k ≤ 2 ^ 125 := by
  refine (Nat.choose_le_choose k hn).trans ((Nat.choose_le_middle k 128).trans ?_)
  rw [Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel
theorem small : Small := by
  intro p hp
  have key (r e : ℕ) (hr : p.rows ≤ 2 ^ r) (h : 2 ^ 125 * 2 ^ r + 16 ^ 6 ≤ 2 ^ (126 + r))
      (h' : (2 : ℝ) ^ (126 + r) * 2 ^ e ≤ 1 * (q : ℝ) ^ 16) : luck p ≤ 1 / 2 ^ e := by
    have h1 : (min (p.T + p.f) p.N).choose (p.f + 2) * p.rows + 16 ^ 6 ≤ 2 ^ (126 + r) :=
      (Nat.add_le_add_right (Nat.mul_le_mul (choose_le_of_le ((min_le_right _ _).trans hp.1) _) hr) _).trans h
    have h2 : (((min (p.T + p.f) p.N).choose (p.f + 2) : ℝ) * p.rows + 16 ^ 6) ≤ 2 ^ (126 + r) := by exact_mod_cast h1
    rw [luck, div_le_div_iff₀ (by norm_num [q]) (by positivity)]
    exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans h'
  exact ⟨fun hr => key 20 220 hr (by norm_num) (by norm_num [q]), fun hr => key 24 217 hr (by norm_num) (by norm_num [q])⟩
end Gyre.Engine
