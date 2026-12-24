import Gyre.Reshare.Statement
import Gyre.Engine.Proof.Small
/-! # The luck of one query is small -/
namespace Gyre.Reshare
open Common
theorem small : Small := by
  intro p hp
  have key (r e : ℕ) (hr : p.rows ≤ 2 ^ r) (h : 2 ^ 125 * 2 ^ r + 16 ^ 6 ≤ 2 ^ (126 + r))
      (h' : (2 : ℝ) ^ (126 + r) * 2 ^ e ≤ 1 * (q : ℝ) ^ 16) : luck p ≤ 1 / 2 ^ e := by
    have h1 : p.T.choose (min (p.f + 2) (p.T / 2)) * p.rows + 16 ^ 6 ≤ 2 ^ (126 + r) :=
      (Nat.add_le_add_right (Nat.mul_le_mul (Engine.choose_le_of_le hp _) hr) _).trans h
    have h2 : ((p.T.choose (min (p.f + 2) (p.T / 2)) : ℝ) * p.rows + 16 ^ 6) ≤ 2 ^ (126 + r) := by exact_mod_cast h1
    rw [luck, div_le_div_iff₀ (by norm_num [q]) (by positivity)]
    exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans h'
  exact ⟨fun hr => key 20 220 hr (by norm_num) (by norm_num [q]), fun hr => key 24 217 hr (by norm_num) (by norm_num [q])⟩
end Gyre.Reshare
