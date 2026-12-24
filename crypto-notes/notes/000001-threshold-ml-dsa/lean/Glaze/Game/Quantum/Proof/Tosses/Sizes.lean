import Glaze.Game.Quantum.Statement.Tosses
import Mathlib.Analysis.Real.Pi.Bounds
/-! # The terms for tosses in numbers -/
set_option exponentiation.threshold 600
noncomputable section
namespace Glaze.Game.Quantum.Tossing
open Common Real

theorem root_under {x y : ℝ} (y0 : 0 ≤ y) (h : x ≤ y ^ 2) : √x ≤ y := sqrt_le_iff.2 ⟨y0, h⟩
theorem tossSizes : TossSizes := by
  intro q hq d hd h hh n hn v
  have q' : (q : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hq
  have d' : (d : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hd
  have h' : (h : ℝ) ≤ 2 ^ 96 := by exact_mod_cast hh
  have n' : (n : ℝ) ≤ 2 ^ 74 := by exact_mod_cast hn
  have t' : ((2 * (128 + 1) * (n + 2) : ℕ) : ℝ) ≤ 2 ^ 83 := by exact_mod_cast (show 2 * (128 + 1) * (n + 2) ≤ 2 ^ 83 by omega)
  simp only [tossRoot, tossPlain, v, Gains.quantum]
  generalize 2 * (128 + 1) * (n + 2) = t at t'
  simp only [Nat.cast_one, one_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat, show max (2 - 1 : ℝ) 0 = 1 by norm_num]
  constructor
  · have a : √((d : ℝ) * q * (1 / 2 ^ 512)) ≤ 1 / 2 ^ 160 := root_under (by positivity) ((by gcongr : _ ≤ (2 : ℝ) ^ 64 * 2 ^ 128 * (1 / 2 ^ 512)).trans (by norm_num))
    have b : √((d : ℝ) * q * (n / 2 ^ 512)) ≤ 1 / 2 ^ 123 :=
      root_under (by positivity) ((by gcongr : _ ≤ (2 : ℝ) ^ 64 * 2 ^ 128 * (2 ^ 74 / 2 ^ 512)).trans (by norm_num))
    have k : (2 * (1 / 2 ^ 160) + 2 * (1 / 2 ^ 160) + 2 * (1 / 2 ^ 123) : ℝ) ≤ 1 / 2 ^ 121 := by norm_num
    linarith only [a, b, k]
  · have a : ((t : ℝ) + h) * (1 / 2 ^ 512) ≤ (2 ^ 83 + 2 ^ 96) * (1 / 2 ^ 512) := by gcongr
    have b : ((t : ℝ) + h) * (n / 2 ^ 512) ≤ (2 ^ 83 + 2 ^ 96) * (2 ^ 74 / 2 ^ 512) := by gcongr
    have c : (n : ℝ) ^ 2 / (2 * 2 ^ 512) ≤ (2 ^ 74) ^ 2 / (2 * 2 ^ 512) := by gcongr
    have r : √(2 * ((d : ℝ) + h) * (q + h)) ≤ 2 ^ 114 :=
      root_under (by positivity) ((by gcongr : _ ≤ 2 * ((2 : ℝ) ^ 64 + 2 ^ 96) * (2 ^ 128 + 2 ^ 96)).trans (by norm_num))
    have e : (2 * √(2 * ((d : ℝ) + h) * (q + h)) + t) ^ 2 * ((q + h + t) * (1 / 2 ^ 512)) ≤
      (2 * 2 ^ 114 + 2 ^ 83) ^ 2 * ((2 ^ 128 + 2 ^ 96 + 2 ^ 83) * (1 / 2 ^ 512)) := by gcongr
    have p := pi_lt_d2.le
    have f : π ^ 2 * (2 * (q : ℝ) + (t + h)) ^ 3 / (3 * 2 ^ 512) ≤ 3.15 ^ 2 * (2 * 2 ^ 128 + (2 ^ 83 + 2 ^ 96)) ^ 3 / (3 * 2 ^ 512) := by
      have := pi_pos.le; gcongr
    exact (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add a e) f) a) b) c).trans (by norm_num)
end Glaze.Game.Quantum.Tossing
