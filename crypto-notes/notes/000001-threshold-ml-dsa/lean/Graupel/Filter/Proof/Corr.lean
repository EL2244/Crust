import Graupel.Statement.Plain
import Common.Tools.ChallengeMoment
/-! # The coefficients of c c*, as sums over pairs of places at one distance -/
namespace Graupel.Filter
open Finset Common.Challenge
set_option linter.constructorNameAsVariable false
attribute [local irreducible] ball

/-- The coefficients continued by X ^ 256 = -1. -/
def ext (c : Fin 256 → ℤ) (n : ℕ) : ℤ := (-1) ^ (n / 256) * c (Fin.ofNat 256 n)
def corr (c : Fin 256 → ℤ) (k : ℕ) : ℤ := ∑ i : Fin 256, c i * ext c (i + k)
theorem ext_val (c) (i : Fin 256) : ext c i = c i := by simp [ext, Nat.div_eq_of_lt i.2]
theorem ext_add (c n q) : ext c (n + 256 * q) = (-1) ^ q * ext c n := by
  rw [ext, ext, Nat.add_mul_div_left _ _ (by decide), pow_add, show Fin.ofNat 256 (n + 256 * q) = Fin.ofNat 256 n from
    Fin.ext (by simp)]
  ring
theorem ext_pair (c n k) : c (Fin.ofNat 256 n) * ext c ((Fin.ofNat 256 n).val + k) = ext c n * ext c (n + k) := by
  have := ext_add c (n % 256 + k) (n / 256)
  rw [show n % 256 + k + 256 * (n / 256) = n + k by omega] at this
  rw [this, ext.eq_1 c n, Fin.val_ofNat, mul_mul_mul_comm, ← mul_pow]; simp
theorem polyMul_eq (c : Fin 256 → ℤ) (k : Fin 256) : polyMul c (polyConj c) k = corr c k := by
  rw [polyMul, corr, ← Equiv.sum_comp (Equiv.neg (Fin 256))]
  refine sum_congr rfl fun i _ => ?_
  have place : k - -i = Fin.ofNat 256 (i + k) := by rw [sub_neg_eq_add, add_comm]; exact Fin.ext (by simp [Fin.val_add])
  rw [Equiv.neg_apply, place, polyConj, neg_neg, ext]
  by_cases z : i = 0
  · subst z; simp [Nat.div_eq_of_lt k.2, mul_comm]
  have v : (-i).val = 256 - i.val := by
    have : i.val ≠ 0 := fun e => z (Fin.ext e)
    rw [Fin.val_neg']; omega
  rw [if_neg (neg_ne_zero.2 z)]
  split_ifs with h <;> rw [Fin.le_def, v] at h
  · rw [show (i.val + k.val) / 256 = 1 by omega]; ring
  · rw [show (i.val + k.val) / 256 = 0 by omega]; ring
theorem sum_sq {c} (hc : c ∈ ball 49) : ∑ k, c k * c k = 49 := by exact_mod_cast sum_sq_coeff hc
theorem abs_ext {c} (hc : c ∈ ball 49) (n) : |ext c n| ≤ 1 := by
  rw [ext, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rcases (mem_ball.1 hc).1 (Fin.ofNat 256 n) with h | h | h <;> rw [h] <;> decide
theorem abs_corr {c} (hc : c ∈ ball 49) (k) : |corr c k| ≤ 49 := by
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun i _ => ?_).trans (sum_sq hc).le)
  have := abs_ext hc (i + k)
  rcases (mem_ball.1 hc).1 i with h | h | h <;> simp [h, this]
end Graupel.Filter
