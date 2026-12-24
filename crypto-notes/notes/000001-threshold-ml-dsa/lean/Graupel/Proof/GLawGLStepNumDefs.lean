import Mathlib

open Finset
open scoped Nat

namespace Mldsa.LawG.Lb.LNumP

def tayUB (y : ℚ) : ℚ := (∑ i ∈ range 10, y ^ i / (i ! : ℚ)) + |y| ^ 10 * (11 / ((10 ! : ℚ) * 10))

def ru (a : ℚ) : ℚ := ((⌈a * 2 ^ 200⌉ : ℤ) : ℚ) / 2 ^ 200

def sqUB : ℕ → ℚ → ℚ
  | 0, a => a
  | k + 1, a => sqUB k (ru (a * a))

def expUB (x : ℚ) : ℚ := sqUB 7 (ru (tayUB (x / 2 ^ 7)))

lemma ru_ge (a : ℚ) : a ≤ ru a := by
  unfold ru
  rw [le_div_iff₀ (by positivity)]
  exact Int.le_ceil _

lemma exp_le_tay (y : ℚ) (hy : |y| ≤ 1) : Real.exp y ≤ tayUB y := by
  have h := Real.exp_bound (x := (y : ℝ)) (by exact_mod_cast hy) (n := 10) (by norm_num)
  have h2 := (abs_le.1 h).2
  unfold tayUB
  push_cast
  have e : ((Nat.succ 10 : ℕ) : ℝ) / (((10 ! : ℕ) : ℝ) * ((10 : ℕ) : ℝ)) = 11 / ((10 ! : ℝ) * 10) := by
    push_cast; norm_num
  rw [e] at h2
  linarith

lemma sqUB_ge : ∀ (k : ℕ) (a : ℚ) (z : ℝ), Real.exp z ≤ a → Real.exp (2 ^ k * z) ≤ sqUB k a
  | 0, a, z, h => by simpa [sqUB] using h
  | k + 1, a, z, h => by
    have h0 : (0 : ℝ) ≤ a := (Real.exp_pos z).le.trans h
    have h2 : Real.exp (2 * z) ≤ ((ru (a * a) : ℚ) : ℝ) := by
      rw [show 2 * z = z + z by ring, Real.exp_add]
      calc Real.exp z * Real.exp z ≤ (a : ℝ) * a := mul_le_mul h h (Real.exp_pos _).le h0
        _ = ((a * a : ℚ) : ℝ) := by push_cast; ring
        _ ≤ _ := by exact_mod_cast ru_ge (a * a)
    have := sqUB_ge k (ru (a * a)) (2 * z) h2
    rw [show (2 : ℝ) ^ (k + 1) * z = 2 ^ k * (2 * z) by ring]
    simpa [sqUB] using this

theorem exp_le_expUB (x : ℚ) (hx : |x| ≤ 128) : Real.exp x ≤ expUB x := by
  have hy : |x / 2 ^ 7| ≤ 1 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℚ) < 2 ^ 7), div_le_one (by norm_num)]
    linarith
  have h1 : Real.exp ((x / 2 ^ 7 : ℚ) : ℝ) ≤ ((ru (tayUB (x / 2 ^ 7)) : ℚ) : ℝ) :=
    (exp_le_tay _ hy).trans (by exact_mod_cast ru_ge _)
  have := sqUB_ge 7 _ _ h1
  have e : (2 : ℝ) ^ 7 * ((x / 2 ^ 7 : ℚ) : ℝ) = x := by push_cast; ring
  rw [e] at this
  exact this

def P2b {K : Type} [Field K] (t f1 f2 : K) : K := 2 / t ^ 2 * (f1 + f2)

lemma geo_le {gb x y : ℝ} (N : ℕ) (h0 : 0 ≤ gb) (hx : 0 ≤ x) (hxy : x ≤ y) (h1 : gb * y < 1) :
    (gb * x) ^ (N + 1) / (1 - gb * x) ≤ (gb * y) ^ (N + 1) / (1 - gb * y) := by
  have a : gb * x ≤ gb * y := mul_le_mul_of_nonneg_left hxy h0
  have b : 0 < 1 - gb * y := by linarith
  exact div_le_div₀ (pow_nonneg (mul_nonneg h0 (hx.trans hxy)) _)
    (pow_le_pow_left₀ (mul_nonneg h0 hx) a _) b (by linarith)

end Mldsa.LawG.Lb.LNumP
