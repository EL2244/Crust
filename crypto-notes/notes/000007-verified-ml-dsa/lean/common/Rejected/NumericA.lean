import Rejected.NumericE
import Rejected.Window
open Finset Real
namespace Rejected
namespace Numeric

/-- acc + f 1 + ... + f n. -/
def total (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | n + 1, acc => force (acc + f (n + 1)) fun acc' => total f n acc'

theorem total_eq (f : ℕ → ℕ) : ∀ n acc, total f n acc = acc + ∑ j ∈ Icc 1 n, f j := by
  intro n
  induction n with
  | zero => intro acc; simp [total]
  | succ n ih =>
    intro acc
    unfold total
    rw [force_eq, ih, Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]; omega

/-- From (s / 2^64)^r to a multiple of 2^-1024 above it. -/
def up (s r : ℕ) : ℕ := s ^ r * 2 ^ 1024 / (2 ^ 64) ^ r + 1

theorem up_le (s r : ℕ) : ((s : ℝ) / 2 ^ 64) ^ r ≤ (up s r : ℝ) / 2 ^ 1024 := by
  have hK : (0 : ℝ) < 2 ^ 1024 := by positivity
  rw [le_div_iff₀ hK]
  refine le_trans (le_of_eq ?_) (ceil_div _ _ (by positivity))
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, div_pow,
    div_mul_eq_mul_div]

end Numeric
end Rejected
