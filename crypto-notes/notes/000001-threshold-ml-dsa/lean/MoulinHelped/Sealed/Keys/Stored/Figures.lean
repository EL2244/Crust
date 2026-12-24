import MoulinHelped.Sealed.Keys.Stored.Statement
import MoulinHelped.Sealed.Keys.Witness.Quantum
/-! # The figures for stored shares -/
noncomputable section
namespace MoulinHelped.Sealed.Keys
open MoulinMajority Common Common.Threshold
set_option exponentiation.threshold 600
set_option maxRecDepth 8000

theorem consistentFigures : ConsistentFigures := by
  have root {x : ℝ} {k : ℕ} (h : x ≤ (1 / 2 ^ k) ^ 2) : √x ≤ 1 / 2 ^ k := Real.sqrt_le_iff.2 ⟨by positivity, h⟩
  let G : Setup := { broad with maxRuns := 2 ^ 64, maxKeys := 2 ^ 23, maxReshares := 2 ^ 54 }
  have game : (G.maxRuns : ℝ) / 2 ^ 329 + G.maxKeys / 2 ^ 146 ≤ (1 / 2 ^ 122 : ℝ) := by dsimp only [G, broad]; norm_num
  have a : addedTerm (.counted (2 ^ 128)) G (own G (2 ^ 54)) (2 ^ 54) ≤ (1 / 2 ^ 120 : ℝ) := by
    unfold addedTerm own secrets
    dsimp only [Gains.counted, G, broad]
    norm_num
  refine ⟨G, rfl, rfl, rfl, rfl, ⟨broad_ok, by decide, by decide, by decide⟩, (add_le_add game a).trans (by norm_num), ?_⟩
  intro v
  have x : rootTerm v G (own G (2 ^ 54)) (2 ^ 54) ≤ (1 / 2 ^ 46 : ℝ) := by
    unfold rootTerm own secrets
    dsimp only [v, Gains.quantum, G, broad]
    refine le_trans (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (root (k := 130) ?_) zero_le_two) (by norm_num))
      (mul_le_mul_of_nonneg_left (root (k := 48) ?_) zero_le_two)) (root (k := 99) ?_ |>.trans_eq' rfl)) (mul_le_mul_of_nonneg_left (root (k := 112) ?_) zero_le_two)) ?_ <;> norm_num
  have x0 : 0 ≤ rootTerm v G (own G (2 ^ 54)) (2 ^ 54) := by unfold rootTerm; dsimp only [v, Gains.quantum]; positivity
  have e : addedTerm v G (own G (2 ^ 54)) (2 ^ 54) ≤ (1 / 2 ^ 120 : ℝ) := by
    have : √(2 * (1 * (2 : ℝ) ^ 32 + 1 * 2 ^ 64) * (1 * 2 ^ 128 + 1 * 2 ^ 64)) ≤ 2 ^ 97 := Real.sqrt_le_iff.2 ⟨by positivity, by norm_num⟩
    have e : (Gains.quantum (2 ^ 128) (2 ^ 32) (2 ^ 64)).collide 1 (own broad (2 ^ 54)) (1 / 2 ^ 512) ≤
        (2 * 2 ^ 97 + own broad (2 ^ 54)) ^ 2 * ((1 * 2 ^ 128 + 1 * 2 ^ 64 + own broad (2 ^ 54)) * (1 / 2 ^ 512)) := by
      simp only [Gains.quantum, Nat.cast_one, show max ((2 : ℝ) * 1 - 1) 0 = 1 by norm_num, Nat.cast_pow, Nat.cast_ofNat]
      gcongr
    unfold addedTerm
    refine le_trans (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add le_rfl e) le_rfl) le_rfl) le_rfl) le_rfl) ?_
    unfold own secrets
    dsimp only [v, Gains.quantum, G, broad]
    norm_num
  have r := root (k := 59) ((add_le_add game e).trans (by norm_num))
  exact (pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) x0) (add_le_add r x) 2).trans (by norm_num)
end MoulinHelped.Sealed.Keys
