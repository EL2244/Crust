import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Rat.Floor
namespace Graupel.Proof.Head.Label
open Finset Real

def drop (y : ℚ) : ℚ :=
  let s := ⌊1024 * y⌋₊
  ((2 ^ 128 * (2 ^ 41) ^ 1024 / (2 ^ 41 + 2 ^ 21 * s + s ^ 2) ^ 1024 + 1 : ℕ) : ℚ) / 2 ^ 128

theorem div_le_above (a : ℕ) {b : ℕ} (h : 0 < b) : (a : ℝ) / b ≤ (a / b + 1 : ℕ) := by
  rw [div_le_iff₀' (by exact_mod_cast h)]; exact_mod_cast (Nat.lt_mul_div_succ a h).le

theorem exp_neg_le (n : ℕ) {y u : ℝ} (hu : 0 ≤ u) (h : n * u ≤ y) : exp (-y) ≤ 1 / (1 + u + u ^ 2 / 2) ^ n := by
  rw [exp_neg, one_div]
  refine inv_anti₀ (by positivity) ((pow_le_pow_left₀ (by positivity) (quadratic_le_exp_of_nonneg hu) n).trans ?_)
  rw [← exp_nat_mul]; exact exp_le_exp.2 h

theorem exp_le_above (n s : ℕ) {y : ℝ} (h : n * (s / 2 ^ 20 : ℝ) ≤ y) :
    exp (-y) ≤ ((2 ^ 128 * (2 ^ 41) ^ n / (2 ^ 41 + 2 ^ 21 * s + s ^ 2) ^ n + 1 : ℕ) : ℝ) / 2 ^ 128 := by
  refine (exp_neg_le n (by positivity) h).trans ?_
  rw [le_div_iff₀ (by positivity)]
  refine le_of_eq_of_le ?_ (div_le_above _ (by positivity))
  have e : (1 + (s : ℝ) / 2 ^ 20 + (s / 2 ^ 20) ^ 2 / 2) = (2 ^ 41 + 2 ^ 21 * s + s ^ 2) / 2 ^ 41 := by ring
  rw [e]
  simp only [div_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]
  rw [one_div_div, mul_comm, mul_div_assoc]

theorem exp_le_drop {y : ℝ} {z : ℚ} (h0 : 0 ≤ z) (h : (z : ℝ) ≤ y) : exp (-y) ≤ drop z := by
  have hs : ((⌊1024 * z⌋₊ : ℕ) : ℝ) ≤ 1024 * z := by exact_mod_cast Nat.floor_le (by positivity : 0 ≤ 1024 * z)
  have := exp_le_above 1024 ⌊1024 * z⌋₊ (y := y) (by push_cast; linarith)
  rw [drop, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat]
  exact this

def check (g : ℕ → ℚ) (n : ℕ) (B : ℚ) : Bool :=
  decide (((∑ k ∈ range n, ⌈2 ^ 128 * g (k + 1)⌉₊ : ℕ) : ℚ) ≤ 2 ^ 128 * B)

theorem sum_le {f : ℕ → ℝ} {g : ℕ → ℚ} {n : ℕ} {B : ℚ} (hc : check g n B = true)
    (h : ∀ k, 0 < k → k ≤ n → f k ≤ g k) : ∑ k ∈ range n, f (k + 1) ≤ B := by
  have h1 : ((∑ k ∈ range n, ⌈2 ^ 128 * g (k + 1)⌉₊ : ℕ) : ℝ) ≤ 2 ^ 128 * B := by exact_mod_cast of_decide_eq_true hc
  refine le_of_mul_le_mul_left (le_trans ?_ h1) (by positivity : (0 : ℝ) < 2 ^ 128)
  rw [mul_sum, Nat.cast_sum]
  refine sum_le_sum fun k hk => ?_
  have h2 := (Rat.cast_le (K := ℝ)).2 (Nat.le_ceil (2 ^ 128 * g (k + 1)))
  rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_natCast] at h2
  exact (mul_le_mul_of_nonneg_left (h _ k.succ_pos (mem_range.1 hk)) (by positivity)).trans h2
end Graupel.Proof.Head.Label
