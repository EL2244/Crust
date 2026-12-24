import Graupel.Adaptive.Whole.Statement.Claim
import Graupel.Proof.Top.NumSizes
/-! # Across resharing under adaptive corruption: the small terms of all hops add up -/
noncomputable section
namespace Graupel.Reshare.Moves
open Real

set_option exponentiation.threshold 600 in
/-- The sum of the terms of all hops lies below the bound, for q oracle calls and M other moves. -/
theorem numbers {p out ε all core S q M : ℝ} (one : p ≤ 1) (c0 : 0 ≤ out) (e0 : 0 ≤ ε) (a0 : 0 ≤ all) (k0 : 0 ≤ core) (S0 : 0 ≤ S)
    (q0 : 0 ≤ q) (M0 : 0 ≤ M) {n q₁ m k k' s q₂ m₂ r : ℝ} (hr : 3 ≤ r) (hn : n = 2 * q + 2 ^ 32 * M + 2 ^ 68) (h1 : q₁ = q + 2 ^ 16 * M + 3)
    (hm : m = 2 ^ 22 * M) (hk : k = q + 2 ^ 15 * (M + 2)) (hk' : k' = q₁ + 2 ^ 8 * (m + 2)) (hs : s = q₁ + 408 * m + 6)
    (h2 : q₂ = q + 2 ^ 16 * M) (hm₂ : m₂ = 2 ^ 16 * M)
    (inner : s ≤ 2 ^ 256 → S ≤ splitFactor * (all + 1.25 * (s + 2 ^ 66) / 2 ^ 256 + 1 / 2 ^ 197 + rejection core))
    (main : p ≤ out + 1 / 2 ^ 256 + k * (k - 1) / 2 / 2 ^ 512 + ((4 * q₂ + 2 ^ 11 * m₂) / 2 ^ 256 + 2 ^ 9 * m₂ ^ 2 / 2 ^ 512) +
      (ε + 1 / 2 ^ 193 + (1.04 * S + 1 / 2 ^ 250) ^ (4095 / 4096 : ℝ) + (q₁ + m) / 2 ^ 441 +
      (k' / 2 ^ 319 + 1 / 2 ^ 250 + k' * (k' - 1) / 2 / 2 ^ 512) + (q₁ + 56 * m) / 2 ^ 256)) :
    p ≤ bound n ε (out + r * n / 2 ^ 257) all core := by
  have j := rejection_nonneg k0
  have n0 : 2 ^ 68 ≤ n := by linarith
  have wide : 3 * n ≤ r * n := mul_le_mul_of_nonneg_right hr (by linarith)
  generalize r * n = t at wide
  unfold bound
  rcases le_total (2 ^ 256) n with top | top
  · have := rpow_nonneg (x := 1.048 * (all + n / 2 ^ 255 + rejection core)) (by positivity) (4095 / 4096)
    linarith
  have square {x : ℝ} (x0 : 0 ≤ x) (l : x ≤ n / 2) : x * (x - 1) / 2 / 2 ^ 512 ≤ x / 2 ^ 258 := by
    have : x * (x - 1) ≤ x * 2 ^ 255 := mul_le_mul_of_nonneg_left (by linarith) x0
    linarith
  have w : m₂ ^ 2 ≤ m₂ * 2 ^ 240 := by rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have s0 : 0 ≤ s := by linarith
  have Z0 : 0 ≤ all + 1.25 * (s + 2 ^ 66) / 2 ^ 256 + 1 / 2 ^ 197 + rejection core := by positivity
  have f : 1.04 * splitFactor ≤ 1.048 := by norm_num [splitFactor]
  have u := rpow_le_rpow (by positivity) (show 1.04 * S + 1 / 2 ^ 250 ≤
      1.048 * (all + 1.25 * (s + 2 ^ 66) / 2 ^ 256 + 1 / 2 ^ 197 + rejection core + 1 / 2 ^ 250) by
    have := (mul_le_mul_of_nonneg_left (inner (by linarith)) (show (0 : ℝ) ≤ 1.04 by norm_num)).trans
      ((mul_assoc ..).symm.trans_le (mul_le_mul_of_nonneg_right f Z0))
    linarith) (show 0 ≤ (4095 / 4096 : ℝ) by norm_num)
  have v := square (x := k) (by linarith) (by linarith)
  have v' := square (x := k') (by linarith) (by linarith)
  generalize k * (k - 1) / 2 / 2 ^ 512 = a at main v
  generalize k' * (k' - 1) / 2 / 2 ^ 512 = a' at main v'
  generalize m₂ ^ 2 = a'' at main w
  generalize (1.04 * S + 1 / 2 ^ 250) ^ (4095 / 4096 : ℝ) = b at main u
  refine (fold (δ := 2.7 * q / 2 ^ 256) (c := 1.048) (θ := 4095 / 4096) one (by linarith) (by positivity)
    (add_nonneg Z0 (show (0 : ℝ) ≤ 1 / 2 ^ 250 by positivity)) (by norm_num) (by norm_num)
    (by norm_num) ?_).trans (add_le_add_right (rpow_le_rpow (by positivity) ?_ (by norm_num)) _)
  all_goals linarith
end Graupel.Reshare.Moves
