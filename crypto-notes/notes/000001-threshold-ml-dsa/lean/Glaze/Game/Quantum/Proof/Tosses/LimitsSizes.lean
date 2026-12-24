import Glaze.Game.Quantum.Statement.TossLimits
import Glaze.Game.Quantum.Proof.Tosses.Sizes
/-! # The void region of the terms for tosses, and figures off the caps -/
set_option exponentiation.threshold 600
noncomputable section
namespace Glaze.Game.Quantum.Tossing
open Common Real

theorem tossVoid : TossVoid := by
  intro q d h N n a c H
  have H' : (2 : ℝ) ^ 171 ≤ 2 * q + h := by exact_mod_cast H
  simp only [tossPlain, Gains.quantum]
  generalize 2 * (N + 1) * (n + 2) = t
  simp only [Nat.cast_one, one_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat, show max (2 - 1 : ℝ) 0 = 1 by norm_num]
  have f : 1 ≤ π ^ 2 * (2 * (q : ℝ) + (t + h)) ^ 3 / (3 * 2 ^ 512) := by
    have p : (3 : ℝ) ≤ π ^ 2 := by nlinarith [pi_gt_three]
    have x : (2 : ℝ) ^ 171 ≤ 2 * (q : ℝ) + (t + h) := by have : (0 : ℝ) ≤ t := Nat.cast_nonneg _; linarith
    rw [le_div_iff₀ (by positivity)]
    calc (1 : ℝ) * (3 * 2 ^ 512) ≤ 3 * ((2 : ℝ) ^ 171) ^ 3 := by norm_num
      _ ≤ _ := by gcongr
  have key : ∀ A B F C D E : ℝ, 0 ≤ A → 0 ≤ B → 1 ≤ F → 0 ≤ C → 0 ≤ D → 0 ≤ E → 1 ≤ A + B + F + C + D + E := by intros; linarith
  exact key _ _ _ _ _ _ (by positivity) (by positivity) f (by positivity) (by positivity) (by positivity)
theorem root_at {x y : ℝ} (y0 : 0 ≤ y) (h : x = y ^ 2) : √x = y := by rw [h, sqrt_sq y0]
theorem tossLines : TossLines := by
  unfold TossLines
  intro root plain deep capped
  refine ⟨⟨by simp [root, tossRoot, Gains.counted], by simp only [plain, tossPlain, Gains.counted]; norm_num⟩, ?_, fun t => ?_⟩
  · simp only [root, plain, deep, tossRoot, tossPlain, Gains.quantum]
    have t' : ((2 * (128 + 1) * (2 ^ 74 + 2) : ℕ) : ℝ) ≤ 2 ^ 83 := by exact_mod_cast (show 2 * (128 + 1) * (2 ^ 74 + 2) ≤ 2 ^ 83 by norm_num)
    have t0 : (0 : ℝ) ≤ ((2 * (128 + 1) * (2 ^ 74 + 2) : ℕ) : ℝ) := Nat.cast_nonneg _
    generalize ((2 * (128 + 1) * (2 ^ 74 + 2) : ℕ) : ℝ) = t at t' t0
    simp only [Nat.cast_one, one_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat, show max (2 - 1 : ℝ) 0 = 1 by norm_num]
    rw [root_at (x := 2 ^ 128 * 2 ^ 128 * (1 / 2 ^ 512)) (y := 1 / 2 ^ 128) (by positivity) (by norm_num),
      root_at (x := 2 ^ 128 * 2 ^ 128 * (2 ^ 74 / 2 ^ 512)) (y := 1 / 2 ^ 91) (by positivity) (by norm_num)]
    refine ⟨by norm_num, by norm_num, ?_⟩
    have r : √(2 * ((2 : ℝ) ^ 128 + 2 ^ 96) * (2 ^ 128 + 2 ^ 96)) ≤ 1.5 * 2 ^ 128 := root_under (by positivity) (by norm_num)
    have p := pi_lt_d2.le
    have := pi_pos.le
    calc _ ≤ ((2 : ℝ) ^ 83 + 2 ^ 96) * (1 / 2 ^ 512) + (2 * (1.5 * 2 ^ 128) + 2 ^ 83) ^ 2 * ((2 ^ 128 + 2 ^ 96 + 2 ^ 83) * (1 / 2 ^ 512)) +
          3.15 ^ 2 * (2 * 2 ^ 128 + (2 ^ 83 + 2 ^ 96)) ^ 3 / (3 * 2 ^ 512) + (2 ^ 83 + 2 ^ 96) * (1 / 2 ^ 512) +
          (2 ^ 83 + 2 ^ 96) * (2 ^ 74 / 2 ^ 512) + (2 ^ 74) ^ 2 / (2 * 2 ^ 512) := by gcongr
      _ ≤ _ := by norm_num
  · simp only [capped, Gains.quantum, Nat.cast_one, one_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [root_at (x := 2 ^ 64 * 2 ^ 128 * (2 ^ 74 / 2 ^ 512)) (y := 1 / 2 ^ 123) (by positivity) (by norm_num),
      root_at (x := 2 ^ 64 * 2 ^ 128 * (1 / 2 ^ 512)) (y := 1 / 2 ^ 160) (by positivity) (by norm_num)]
    exact ⟨by norm_num, by norm_num⟩
end Glaze.Game.Quantum.Tossing
