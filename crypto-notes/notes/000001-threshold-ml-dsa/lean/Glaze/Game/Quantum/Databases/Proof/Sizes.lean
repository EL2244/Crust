import Glaze.Game.Quantum.Databases.Statement
import Mathlib.Analysis.Real.Pi.Bounds
/-! # The two terms in numbers -/
namespace Glaze.Game.Quantum.Databases.Proof
set_option exponentiation.threshold 600

theorem digestSizes : DigestSizes := by
  have two : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  refine ⟨fun q d h₁ h₂ ρ ε hq hρ => ?_, fun s ρ hs => ?_, ?_⟩
  · intro x
    have q' : (2 ^ 128 : ℝ) ≤ q := by exact_mod_cast hq
    have r : (1 / 2 ^ 128 : ℝ) ≤ √ρ := Real.le_sqrt_of_sq_le (le_trans (by linarith) hρ)
    have a : (6 : ℝ) ≤ 6 * (q + h₁) * √ρ :=
      calc (6 : ℝ) = 6 * 2 ^ 128 * (1 / 2 ^ 128) := by norm_num
        _ ≤ _ := by have := h₁.cast_nonneg (α := ℝ); gcongr; linarith
    have b : 6 ≤ x := le_add_of_nonneg_of_le (by positivity) a
    have c : (1 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
    have e : (0 : ℝ) ≤ 3 * h₂ * √ε := by positivity
    have f := Real.sqrt_nonneg (5 * h₂ * ε)
    have g : 6 ≤ √2 * x := by nlinarith
    constructor <;> exact one_le_pow₀ (by linarith)
  · intro t
    have up {S c : ℝ} (hS : s ≤ S) (hc : 0 ≤ c) (h : ρ ≤ 6 * s / c) : t ≤ 2 * (36 * S ^ 2 * (6 * S / c)) := by
      have r : √ρ ^ 2 ≤ 6 * S / c := by
        rw [Real.sq_sqrt']; exact max_le (h.trans (by gcongr)) (div_nonneg (by linarith) hc)
      have := hs.trans hS
      simp only [t, mul_pow, two]
      gcongr; norm_num
    exact ⟨fun h => ⟨fun a => (up h (by positivity) a).trans (by norm_num), fun a => (up h (by positivity) a).trans (by norm_num)⟩,
      fun h a => (up h (by positivity) a).trans (by norm_num)⟩
  · intro u
    have form (ε : ℝ) (h : 0 ≤ ε) : u ε = 2 * (Real.pi ^ 2 * (2 ^ 192 * ε)) := by
      simp only [u, mul_pow, two]; rw [Real.sq_sqrt (by positivity)]
    have lo : 3 ^ 2 ≤ Real.pi ^ 2 := pow_le_pow_left₀ (by norm_num) Real.pi_gt_three.le 2
    have hi : Real.pi ^ 2 ≤ 3.15 ^ 2 := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 2
    rw [form _ (by positivity), form _ (by positivity)]
    refine ⟨?_, ?_, ?_⟩ <;> linarith

end Glaze.Game.Quantum.Databases.Proof
