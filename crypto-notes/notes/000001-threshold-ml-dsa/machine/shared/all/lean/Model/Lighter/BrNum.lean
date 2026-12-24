import Model.Reject.Bridge
import Model.Smooth.DeliverConvert
/-! The small factors of the bridge. -/
set_option exponentiation.threshold 600
namespace Lighter.Br
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo Sm.prodTo expPow vecE sumVec sumSub
open Rej.Br (k2 one_le_k2)
theorem small_pow {x : ℝ} (h0 : 0 ≤ x) (h1 : 262144 * x ≤ 1) {n : Nat} (hn : n ≤ 131072) : (1 + x) ^ n ≤ 1 + 262144 * x := by
  have a := Noise.cast_le (K := ℝ) hn
  rw [Noise.cast_lit 131072] at a
  have b := mul_le_right h0 a
  exact Std.le_trans (one_add_pow_le h0 n (by grind)) (by grind)
theorem k2_pow {n : Nat} (hn : n ≤ 131072) : 1 ≤ k2 ^ n ∧ k2 ^ n ≤ 1 + 1 / 2 ^ 493 :=
  ⟨Noise.one_le_pow' one_le_k2 _, Std.le_trans (small_pow (x := 1 / 2 ^ 511) (by grind) (by grind) hn) (by grind)⟩
theorem k3_pow {n : Nat} (hn : n ≤ 131072) : (1 + 1 / 2 ^ 180 : ℝ) ^ n ≤ 1 + 1 / 2 ^ 162 :=
  Std.le_trans (small_pow (x := 1 / 2 ^ 180) (by grind) (by grind) hn) (by grind)
noncomputable def F1 : ℝ := ofRat (1 + 3 / 2 ^ 83) ^ 32
theorem F1_le : 1 ≤ F1 ∧ F1 ≤ 1 + 97 / 2 ^ 83 := by
  unfold F1
  rw [← Real.ofRat_pow, show (1 + 97 / 2 ^ 83 : ℝ) = ofRat (1 + 97 / 2 ^ 83) by
    rw [Real.ofRat_add, Real.ofRat_div, Real.ofRat_pow]; rfl]
  exact ⟨Real.ofRat_le (r := 1).2 (by decide +kernel), Real.ofRat_le.2 (by decide +kernel)⟩
theorem C_of {x y : ℝ} (f2 : 1 ≤ x ∧ x ≤ 1 + 1 / 2 ^ 493) (f3 : 1 ≤ y ∧ y ≤ 1 + 1 / 2 ^ 162) : F1 * (x * y) ≤ 1 + 98 / 2 ^ 83 := by
  have f1 := F1_le
  have a := Noise.mul_le_mul4 (show 0 ≤ x by grind) f2.2 (show 0 ≤ y by grind) f3.2
  have b := Noise.mul_le_mul4 (show 0 ≤ F1 by grind) f1.2 (mul_nonneg' (show 0 ≤ x by grind) (show 0 ≤ y by grind)) a
  exact Std.le_trans b (by grind)
theorem C_pow (e : Nat) (he : e ≤ 4096) : (1 + 98 / 2 ^ 83 : ℝ) ^ (e + 2) ≤ 1 + ((e : ℝ) + 2) / 2 ^ 76 := by
  have e0 := Noise.cast_nonneg (K := ℝ) e
  have e1 : (e : ℝ) ≤ 4096 := by have := Noise.cast_le (K := ℝ) he; rwa [Noise.cast_lit 4096] at this
  have ec : ((e + 2 : Nat) : ℝ) = (e : ℝ) + 2 := by rw [Noise.cast_add, Noise.cast_lit 2]
  have a := dl_pow_le_exp (x := 98 / 2 ^ 83) (by grind) (e + 2)
  rw [ec] at a
  have b := dl_exp_small (y := ((e : ℝ) + 2) * (98 / 2 ^ 83)) (by grind) (by grind)
  exact Std.le_trans a (Std.le_trans b (by grind))
theorem del_lt {g d j G δ δ' : ℝ} (inv : G * j = 1) (f2 : 1 ≤ G ∧ G ≤ 1 + 1 / 2 ^ 493) (n0 : 0 ≤ g * j) (m1 : g * j ≤ 1)
    (mass : 1 - 1 / 2 ^ 382 ≤ d + g) (g2 : d ≤ δ) (hδ0 : 0 ≤ δ) (hδ : (1 + 1 / 2 ^ 76) * δ + 1 / 2 ^ 380 ≤ δ') : F1 * (1 - g * j) < δ' := by
  have f1 := F1_le
  have a : g ≤ g * j + 1 / 2 ^ 493 := by
    have := mul_le_right n0 f2.2
    have e : G * (g * j) = g * (G * j) := by grind
    rw [e, inv] at this
    grind
  have b : 1 - g * j ≤ δ + 1 / 2 ^ 382 + 1 / 2 ^ 493 := by grind
  have := Noise.mul_le_mul4 (show 0 ≤ F1 by grind) f1.2 (show 0 ≤ 1 - g * j by grind) b
  refine Std.lt_of_le_of_lt this (Std.lt_of_lt_of_le ?_ hδ)
  grind
theorem pos_of {x : ℝ} (h : 1 ≤ x) : 0 < x := by grind
theorem ne_of {x : ℝ} (h : 1 ≤ x) : x ≠ 0 := by grind
theorem sub_nn {x y : ℝ} (h : x ≤ y) : 0 ≤ y - x := by grind
theorem add_back {x a g j d : ℝ} (h : x ≤ a * d) : x ≤ a * (g * j) + a * (d - g * j) := by grind
theorem c_nn (n : Nat) : (0 : ℝ) ≤ (1 + 98 / 2 ^ 83) ^ n := pow_nonneg' (by grind) n
end Lighter.Br
