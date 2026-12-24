import Refine.MoulinLines.Proof.Roots
/-! # The values after each layer of the forward transform -/
noncomputable section
namespace Refine.MoulinLines.Forward
open Finset
open _root_.Moulin (Fp)

/-- Place g after d layers, with blocks of s places. -/
def stage (s d : ℕ) (f : ℕ → Fp) (g : ℕ) : Fp := ∑ t ∈ range (2 ^ d), f (g % s + t * s) * node d (g / s) ^ t

theorem sum_pairs (F : ℕ → Fp) (k : ℕ) : ∑ t ∈ range (k * 2), F t = ∑ t ∈ range k, (F (2 * t) + F (2 * t + 1)) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [add_mul, one_mul, sum_range_succ, sum_range_succ, sum_range_succ, ih, add_assoc, mul_comm k]

/-- A place of a half block is read from the two places of the whole block that share its offset. -/
theorem stage_succ {m d i j b : ℕ} (hd : d + 1 ≤ 17) (hj : j < m) (hb : b < 2) (f : ℕ → Fp) :
    stage m (d + 1) f (2 * m * i + (m * b + j)) =
      stage (2 * m) d f (2 * m * i + j) + node (d + 1) (2 * i + b) * stage (2 * m) d f (2 * m * i + (m + j)) := by
  have e : 2 * m * i + (m * b + j) = m * (2 * i + b) + j := by ring
  have sq : node (d + 1) (2 * i + b) ^ 2 = node d i := by rw [node_sq hd, show (2 * i + b) / 2 = i by omega]
  have j1 : j < 2 * m := by omega
  have j2 : m + j < 2 * m := by omega
  simp only [stage, e, Nat.mul_add_mod, Nat.mul_add_div (show 0 < m by omega), Nat.mul_add_div (show 0 < 2 * m by omega),
    Nat.mod_eq_of_lt hj, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt j1, Nat.div_eq_of_lt j1, Nat.mod_eq_of_lt j2,
    Nat.div_eq_of_lt j2, add_zero]
  rw [pow_succ, sum_pairs, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [← sq, show j + 2 * t * m = j + t * (2 * m) by ring, show j + (2 * t + 1) * m = m + j + t * (2 * m) by ring]
  ring
end Refine.MoulinLines.Forward
