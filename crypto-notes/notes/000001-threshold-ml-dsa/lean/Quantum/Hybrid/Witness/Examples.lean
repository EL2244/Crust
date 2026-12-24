import Quantum.Hybrid.Main
import Quantum.Witness.Collide
import Quantum.Textbook.Witness.Examples
/-! # A witness, a control and cases where the rules gain -/
noncomputable section
namespace Quantum.Hybrid.Witness
open Common
/-- A program with no query meets the bound exactly. -/
def Tight : Prop := Textbook.collision (.ret (0, 1) : Textbook.Program (Fin 2) (ZMod 16) _) = factor 0 0 (0 + 2) / 16
/-- Two quantum queries break the value with c = 0, so the terms in c are needed. -/
def NeedsQueries : Prop := CollideWit.two.Caps Sum.isLeft 1 2 1 0 ∧
  ¬ Collide.Resists Sum.isLeft (CollideWit.two.shadow ()) 1 2 (1 / 256) (factor 0 1 2 * (1 / 256))
/-- With 2^64 quantum queries in 2^40 layers and 2^128 classical queries on a digest of 48 bytes, the value is under
2^-125, where both values of CollideLooks pass 1. -/
def Gains : Prop := factor (2 ^ 64) (2 ^ 40) (2 ^ 128) * (1 / 2 ^ 384) ≤ 1 / 2 ^ 125 ∧
  1 ≤ collisionBound (2 ^ 64) (2 ^ 40) (2 ^ 128) (1 / 2 ^ 384) ∧
  1 ≤ collisionBound (2 ^ 64 + 2 ^ 128) (2 ^ 40 + 2 ^ 128) 0 (1 / 2 ^ 384)
/-- Trees with witnesses of 64 entries, 2^16 names a point, heads of 64 bytes and a share 2^-256. -/
def sizes : HashChain.Sizes := ⟨1, 63, 2 ^ 16, 1 / 2 ^ 512, fun _ => 1 / 2 ^ 256⟩
/-- With 2^64 quantum queries in 2^40 layers and 2^170 classical queries the value is under 2^-75, where both values of
HashChainLooks pass 1. -/
def ChainGains : Prop := chainValue sizes (1 / 2 ^ 256) (2 ^ 64) (2 ^ 40) (2 ^ 170) (2 ^ 170) ≤ 1 / 2 ^ 75 ∧
  1 ≤ chainBound sizes (1 / 2 ^ 256) (2 ^ 64) (2 ^ 40) (2 ^ 170) (2 ^ 170) ∧
  1 ≤ chainBound sizes (1 / 2 ^ 256) (2 ^ 64 + 2 ^ 170) (2 ^ 40 + 2 ^ 170) 0 0
set_option exponentiation.threshold 600 in
theorem chainGains : ChainGains := by
  have up {a b : ℝ} (hb : 0 ≤ b) (h : a ≤ b ^ 2) : √a ≤ b := Real.sqrt_le_iff.2 ⟨hb, h⟩
  have one {A r : ℝ} (h : 1 ≤ A) : 1 ≤ (A + √r) ^ 2 := one_le_pow₀ (le_add_of_le_of_nonneg h (Real.sqrt_nonneg _))
  refine ⟨?_, one ?_, one ?_⟩ <;> simp only [chainValue, sizes] <;> push_cast
  · calc _ ≤ (8 / 3 * (2 * 2 ^ 52 * (1 / 2 ^ 128 + 1 / 2 ^ 159)) + 2 * (33 / 4) * (1 / 2 ^ 42) : ℝ) ^ 2 := by
          gcongr <;> exact up (by positivity) (by norm_num)
      _ ≤ _ := by norm_num
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    calc (1 : ℝ) ≤ 2 ^ 170 * 2 ^ 8 * (1 / 2 ^ 171) := by norm_num
      _ ≤ _ := by gcongr <;> exact Real.le_sqrt_of_sq_le (by norm_num)
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    calc (1 : ℝ) ≤ 2 * 2 ^ 170 * (1 / 2 ^ 128 + 0) := by norm_num
      _ ≤ _ := by gcongr; exacts [Real.le_sqrt_of_sq_le (by norm_num), Real.le_sqrt_of_sq_le (by norm_num), by positivity]
theorem two (δ : ℝ) (h : 0 ≤ δ) : factor 0 δ 2 = 1 := by
  have := (shape 0 δ 2 le_rfl h).1
  norm_num at this; exact this
set_option exponentiation.threshold 400 in
theorem gains : Gains := by
  refine ⟨?_, ?_, ?_⟩
  · have h := (shape (2 ^ 64) (2 ^ 40) (2 ^ 128) (by positivity) (by positivity)).2
    rw [show ((2 ^ 128 : ℕ) : ℝ) = 2 ^ 128 by norm_num] at h
    refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
    calc _ ≤ 4 * (2 * 2 ^ 53 + 2 ^ 64) ^ 2 * (2 ^ 64 + 2 ^ 128) * (1 / 2 ^ 384 : ℝ) := by
          gcongr <;> exact Real.sqrt_le_iff.2 ⟨by positivity, by norm_num⟩
      _ ≤ _ := by norm_num
  · have := Real.sqrt_nonneg (2 * 2 ^ 40 * 2 ^ 64 : ℝ)
    calc (1 : ℝ) = (2 ^ 128) ^ 2 * (2 ^ 128 * (1 / 2 ^ 384)) := by norm_num
      _ ≤ _ := by unfold collisionBound; gcongr <;> linarith [show (0 : ℝ) ≤ 2 ^ 64 by positivity]
  · have : (2 : ℝ) ^ 128 ≤ √(2 * (2 ^ 40 + 2 ^ 128) * (2 ^ 64 + 2 ^ 128)) := Real.le_sqrt_of_sq_le (by norm_num)
    calc (1 : ℝ) = (2 ^ 128) ^ 2 * (2 ^ 128 * (1 / 2 ^ 384)) := by norm_num
      _ ≤ _ := by unfold collisionBound; gcongr <;> linarith [show (0 : ℝ) ≤ 2 ^ 64 by positivity, show (0 : ℝ) ≤ 2 ^ 128 by positivity]
theorem witnesses : Tight ∧ NeedsQueries ∧ Gains ∧ ChainGains :=
  ⟨by rw [Tight, Textbook.Witness.collides.2, zero_add, two 0 le_rfl],
    ⟨CollideWit.witness.1, by rw [two 1 zero_le_one, one_mul]; exact CollideWit.witness.2.2.2.2.1⟩, gains, chainGains⟩
end Quantum.Hybrid.Witness
