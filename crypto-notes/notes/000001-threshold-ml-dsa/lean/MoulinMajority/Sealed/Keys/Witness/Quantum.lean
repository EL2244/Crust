import MoulinMajority.Sealed.Keys.Claims
import MoulinMajority.Sealed.Keys.Witness.Controls
/-! # Room for the quantum form -/
noncomputable section
namespace MoulinMajority.Sealed.Keys
open Classical Finset Function Common Common.Threshold Common.Hop
set_option exponentiation.threshold 1024 in
theorem roomy_quantum : RoomyQuantum := by
  have root {x : ℝ} {k : ℕ} (h : x ≤ (1 / 2 ^ k) ^ 2) : √x ≤ 1 / 2 ^ k := Real.sqrt_le_iff.2 ⟨by positivity, h⟩
  refine ⟨wider, rfl, by decide, ⟨⟨wider_ok, by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide, by norm_num [moves]⟩, by norm_num [own, wider]⟩, ?_, ?_⟩
  · unfold rootTerm own secrets
    dsimp only [Gains.quantum, wider]
    refine le_trans (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (root (k := 130) ?_) zero_le_two) (by norm_num))
      (mul_le_mul_of_nonneg_left (root (k := 48) ?_) zero_le_two)) (root (k := 99) ?_ |>.trans_eq' rfl)) (mul_le_mul_of_nonneg_left (root (k := 112) ?_) zero_le_two)) ?_ <;> norm_num
  · have : √(2 * (1 * (2 : ℝ) ^ 32 + 1 * 2 ^ 64) * (1 * 2 ^ 128 + 1 * 2 ^ 64)) ≤ 2 ^ 97 := Real.sqrt_le_iff.2 ⟨by positivity, by norm_num⟩
    have e : (Gains.quantum (2 ^ 128) (2 ^ 32) (2 ^ 64)).collide 1 (own wider (2 ^ 54)) (1 / 2 ^ 512) ≤
        (2 * 2 ^ 97 + own wider (2 ^ 54)) ^ 2 * ((1 * 2 ^ 128 + 1 * 2 ^ 64 + own wider (2 ^ 54)) * (1 / 2 ^ 512)) := by
      simp only [Gains.quantum, Nat.cast_one, show max ((2 : ℝ) * 1 - 1) 0 = 1 by norm_num, Nat.cast_pow, Nat.cast_ofNat]
      gcongr
    unfold addedTerm
    refine le_trans (add_le_add (add_le_add (add_le_add (add_le_add le_rfl e) le_rfl) le_rfl) le_rfl) ?_
    unfold own secrets
    dsimp only [Gains.quantum, wider]
    norm_num
end MoulinMajority.Sealed.Keys
