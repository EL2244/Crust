import Graupel.Adaptive.Quantum.Witness.Spec
import Graupel.Adaptive.Whole.Witness.Limit
/-! # Adaptive corruption with calls in superposition: the sizes, and the limit for the thief -/
noncomputable section
namespace Graupel.Adaptive.Steady
open Classical Finset Common Real Graupel.Proof.Two.Flood Graupel.Sizes Graupel.Falls Graupel.Adaptive.Control
open Graupel.Key (leaves_run)

set_option exponentiation.threshold 400 in
theorem sizes : Sizes := by
  have root {x y : ℝ} (y0 : 0 ≤ y) (h : x ≤ y ^ 2) : √x ≤ y := sqrt_le_iff.2 ⟨y0, h⟩
  have p := rpow_nonneg zero_le_two (-136.6 : ℝ); have p' := rpow_nonneg zero_le_two (-130.91 : ℝ)
  have p'' := rpow_nonneg zero_le_two (-193 : ℝ)
  have a : √(2 ^ (-136.6 : ℝ)) ≤ 0.8124 / 2 ^ 68 := root (by norm_num) (least_le.trans (by norm_num))
  have e := two_small (k := 193) 193 (by norm_num)
  have up {D r r' x b c y z : ℝ} (D0 : 0 ≤ D) (r0 : 0 ≤ r) (h1 : D / 2 ^ 252 ≤ r ^ 2) (r1 : 0 ≤ r') (h2 : D / 2 ^ 251 ≤ r' ^ 2)
      (h3 : 1.048 * (0.8124 / 2 ^ 68 + r) ^ 2 ≤ 2 ^ x) (h4 : x * (4095 / 4096) ≤ b) (h5 : (2 : ℝ) ^ b ≤ c) (y0 : 0 ≤ y)
      (h6 : 2 ^ (-131 : ℤ) * 1.0718 + 1 / 2 ^ 193 + c ≤ y ^ 2) (h7 : (y + r' + D / 2 ^ 250) ^ 2 ≤ z) :
      bound D (2 ^ (-130.91 : ℝ)) 0 0 0 ≤ z := by
    simp only [bound, rejection_zero, zero_add]
    have u := power_le (θ := 4095 / 4096) (by positivity) ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (add_le_add a (root r0 h1)) 2) (show (0 : ℝ) ≤ 1.048 by norm_num)).trans h3) (by norm_num) h4
    exact (pow_le_pow_left₀ (by positivity) (add_le_add (add_le_add (root y0 ((add_le_add (add_le_add Sizes.error_le' e)
      (u.trans h5)).trans h6)) (root r1 h2)) le_rfl) 2).trans h7
  refine ⟨?_, ?_, ?_, ?_⟩
  · have d := two_le (x := -121.5) (-122) 1 2 1.4143 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨D, hD, lo, hi⟩ : ∃ D : ℝ, D = (2 ^ 64 : ℕ) * (2 ^ 64 : ℕ) + calls (2 ^ 64 + 2 ^ 64) (2 ^ 64) ∧ 2 ^ 128 ≤ D ∧ D ≤ 2 ^ 129 :=
      ⟨_, rfl, by norm_num [calls], by norm_num [calls]⟩
    simp only [size, bound, rejection_zero, zero_add, ← hD]
    have r : 1 / 2 ^ 62 ≤ √(D / 2 ^ 252) := le_sqrt_of_sq_le (by linarith)
    have r' : 1.4142 / 2 ^ 62 ≤ √(D / 2 ^ 251) := le_sqrt_of_sq_le (by linarith)
    have r'' : √(D / 2 ^ 252) ≤ 1 / 2 ^ 61 := root (by norm_num) (by linarith)
    have z := pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_of_le (sqrt_nonneg (2 ^ (-136.6 : ℝ))) r) 2
    have z' := pow_le_pow_left₀ (by positivity) (add_le_add a r'') 2
    have u := self_le_rpow_of_le_one (x := 1.048 * (√(2 ^ (-136.6 : ℝ)) + √(D / 2 ^ 252)) ^ 2) (y := 4095 / 4096)
      (by positivity) (by linarith) (by norm_num)
    have v : 1.0237 / 2 ^ 62 ≤ √(2 ^ (-130.91 : ℝ) + 2 ^ (-193 : ℝ) +
        (1.048 * (√(2 ^ (-136.6 : ℝ)) + √(D / 2 ^ 252)) ^ 2) ^ (4095 / 4096 : ℝ)) := le_sqrt_of_sq_le (by linarith)
    exact d.trans (le_trans (by norm_num) (pow_le_pow_left₀ (by positivity)
      (le_add_of_le_of_nonneg (add_le_add v r') (show 0 ≤ D / 2 ^ 250 by linarith)) 2))
  · refine up (r := 1.0001 / 2 ^ 62) (r' := 1.4143 / 2 ^ 62) (x := -124 + 1 / 9) (b := -124 + 1 / 7) (y := 1.0548 / 2 ^ 62)
      (by norm_num [calls]) (by norm_num) (by norm_num [calls]) (by norm_num) (by norm_num [calls])
      (le_trans (by norm_num) (le_two (-124) 1 9 1.08 (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
      (two_le (-124) 1 7 1.1041 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
      (le_trans (by norm_num [calls]) (le_two (x := -121.3) (-122) 7 10 1.62 (by norm_num) (by norm_num) (by norm_num) (by norm_num)))
  · refine up (r := 1.002 / 2 ^ 74) (r' := 1.4171 / 2 ^ 74) (x := -137 + 6 / 11) (b := -137 + 3 / 5) (y := 1.4803 / 2 ^ 66)
      (by norm_num [calls]) (by norm_num) (by norm_num [calls]) (by norm_num) (by norm_num [calls])
      (le_trans (by norm_num) (le_two (-137) 6 11 1.459 (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
      (two_le (-137) 3 5 1.516 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
      (le_trans (by norm_num [calls]) (le_two (x := -130.8) (-131) 1 5 1.148 (by norm_num) (by norm_num) (by norm_num) (by norm_num)))
  · intro D ε o m c hD e o0
    unfold bound
    have a : 0.2864 ≤ √(D / 2 ^ 252) := le_sqrt_of_sq_le (by rw [le_div_iff₀ (by positivity)]; linarith)
    have b : 0.405 ≤ √(D / 2 ^ 251) := le_sqrt_of_sq_le (by rw [le_div_iff₀ (by positivity)]; linarith)
    have d : 0.328 ≤ D / 2 ^ 250 := by rw [le_div_iff₀ (by positivity)]; linarith
    have z : (0.2864 : ℝ) ^ 2 ≤ (√(m + rejection c) + √(D / 2 ^ 252)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (le_add_of_nonneg_of_le (sqrt_nonneg _) a) 2
    have u : (0.0859 : ℝ) ≤ (1.048 * (√(m + rejection c) + √(D / 2 ^ 252)) ^ 2) ^ (4095 / 4096 : ℝ) :=
      (self_le_rpow_of_le_one (by norm_num) (by norm_num) (by norm_num)).trans (rpow_le_rpow (by norm_num) (by linarith) (by norm_num))
    have v : 0.293 ≤ √(ε + 2 ^ (-193 : ℝ) + (1.048 * (√(m + rejection c) + √(D / 2 ^ 252)) ^ 2) ^ (4095 / 4096 : ℝ)) :=
      le_sqrt_of_sq_le (by linarith)
    exact le_add_of_nonneg_of_le o0 (one_le_pow₀ (by linarith))
theorem small : Small := fun E F T N S msg rel ε q d h M one size => by
  have b : ∀ i, Leaves Bad ((Wide.Steady.imitate F T N).run ((front F T N).run (thief F T N S msg)) i) :=
    leaves_run (Wide.Steady.imitate F T N) (thief_front F T N S msg one size) fun a s h => (show Bad a from h)
  have c : ∀ i, Leaves Bad (central F T N (thief F T N S msg) i) := leaves_run (Sums.Steady.toSign E T) b fun a s h => (show Bad a from h)
  have z : Signer.machinery rel (central F T N (thief F T N S msg)) = 0 ∧ Signer.advForgery rel (central F T N (thief F T N S msg)) = 0 := by
    generalize central F T N (thief F T N S msg) = B at c ⊢
    exact ⟨no_machinery c rel, no_key c rel⟩
  rw [limit, z.1, z.2, no_collision, mul_zero, Steady.size]
end Graupel.Adaptive.Steady
