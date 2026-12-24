import OutsideTables.Work.Statement
import MoulinCores.Proof.Join.Figures

/-! # The terms of the bound in one count of work -/
noncomputable section
namespace OutsideTables.Work
open Common Finset SeedEngine Wire Run Run.Frame
open MoulinCores (bits)
open MoulinCores.Join (bits_ofNat)
open MoulinTables (Row floor factors prime)
set_option exponentiation.threshold 1000

theorem factors_le {M : ℕ} (h : M ≤ 25) : 0 ≤ factors M ∧ factors M ≤ 1.002 := by
  have b : bits 23.4 ≤ 1 / 2 ^ 23 := by
    rw [← bits_ofNat 23]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have b₀ : 0 ≤ bits 23.4 := Real.rpow_nonneg (by norm_num) _
  have m : (M : ℝ) ≤ 25 := by exact_mod_cast h
  have x : (M : ℝ) * bits 23.4 ≤ 25 * (1 / 2 ^ 23) := by gcongr
  have e := Real.exp_bound_div_one_sub_of_interval (x := 25 * (1 / 2 ^ 23)) (by norm_num) (by norm_num)
  have := (Real.exp_le_exp.2 x).trans e
  refine ⟨by unfold factors; positivity, ?_⟩
  unfold factors
  exact (mul_le_mul_of_nonneg_left this (by norm_num)).trans (by norm_num)
variable {p : Profile} {F : Frame p} {W cap : ℕ} (one : 1 ≤ W) (hW : W ≤ 2 ^ 208)
include one hW
theorem square (c : ℝ) (hc : 0 ≤ c) : c * (W : ℝ) ^ 2 ≤ c * 2 ^ 208 * W := by
  have : (W : ℝ) ≤ 2 ^ 208 := by exact_mod_cast hW
  rw [sq, mul_assoc]; gcongr
theorem engine (hM : p.M ≤ 25) (hD : Fintype.card F.Dg = 2 ^ 512) (hA : Fintype.card F.Mac = 2 ^ 256) (hK : 2 ^ 256 ≤ Fintype.card F.R.K)
    (hL : 2 ^ 256 ≤ residues F.words.check.Λ) : F.error (2 ^ 256) (W + W) W + (W + W : ℕ) ^ 2 / Fintype.card F.Dg ≤ W * (1 / 2 ^ 249) := by
  have p0 : SeedEngine.parts 0 = 0 := by decide
  have k : (1 : ℝ) / Fintype.card F.R.K ≤ 1 / 2 ^ 256 := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hK)
  have l : (1 : ℝ) / residues F.words.check.Λ ≤ 1 / 2 ^ 256 := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hL)
  have m : (p.M : ℝ) ≤ 25 := by exact_mod_cast hM
  have s := square one hW (3 * 113 ^ 2 / 2 ^ 512 + 4 / 2 ^ 512) (by positivity)
  have w : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  simp only [Frame.error, p0, hD, hA]
  push_cast
  refine le_trans (b := (3 : ℝ) * ((25 + 3) * ((W : ℝ) + W + (2 + (25 + 1) * 0) * W) + W) ^ 2 / 2 ^ 512 + W * (1 / 2 ^ 256 + 1 / 2 ^ 256) +
    (W + W + (2 + (25 + 1) * 0) * W) * (14 * (1 / 2 ^ 256 + 1 / 2 ^ 256)) + (W + W) ^ 2 / 2 ^ 512) (by simp only [mul_zero, add_zero]; gcongr <;> norm_num) ?_
  nlinarith
theorem counts (hm : p.most ≤ 512) : let m₁ := W + (4 * p.most + 1) * W; let h₂ := W + 34 * m₁; let m₂ := 3 * m₁ + p.most * W
    h₂ ≤ 69701 * W ∧ m₂ ≤ 6662 * W := by
  have a : (4 * p.most + 1) * W ≤ 2049 * W := Nat.mul_le_mul_right _ (by omega)
  have b : p.most * W ≤ 512 * W := Nat.mul_le_mul_right _ hm
  constructor <;> omega
theorem collisions {h m : ℕ} (hh : h ≤ 69701 * W) (hm : m ≤ 6662 * W) : ((h : ℝ) + 2 ^ 18 * (m + 1)) ^ 2 * bits 512 ≤ W * bits 242 := by
  have a : (h : ℝ) ≤ 69701 * W := by exact_mod_cast hh
  have b : (m : ℝ) ≤ 6662 * W := by exact_mod_cast hm
  have o : (1 : ℝ) ≤ W := by exact_mod_cast one
  have s := square one hW ((69701 + 2 ^ 18 * 6663) ^ 2 / 2 ^ 512) (by positivity)
  rw [bits_ofNat 512, bits_ofNat 242]
  refine le_trans (b := (69701 * (W : ℝ) + 2 ^ 18 * (6662 * W + W)) ^ 2 * (1 / 2 ^ 512)) (by gcongr) ?_
  nlinarith
theorem rest (hh' : p.h ≤ 12) {h m : ℕ} (hh : h ≤ 69701 * W) (hm : m ≤ 6662 * W) :
    1.002 * (layer p cap W W (bits 256) (1 / prime ^ 4) + m * bits 256 + floor cap h m) + W * (1 / 2 ^ 249) ≤ (bits 216 + 1.01 * cap * bits 159) + W * bits 238 := by
  have a : (h : ℝ) ≤ 69701 * W := by exact_mod_cast hh
  have b : (m : ℝ) ≤ 6662 * W := by exact_mod_cast hm
  have c : (p.h : ℝ) ≤ 12 := by exact_mod_cast hh'
  have o : (1 : ℝ) ≤ W := by exact_mod_cast one
  have z : (0 : ℝ) ≤ cap := Nat.cast_nonneg _
  have q : (prime : ℝ) = 506115506930881 := by norm_num [show Common.q = 8380417 from rfl]
  have far : bits Row.three.farBits = 1 / 2 ^ 160 := by simp only [Row.farBits]; exact bits_ofNat 160
  have s := square one hW (1.002 * (225 / 2 ^ 511 + (69701 + 2 ^ 18 * 6663) * 6663 / 2 ^ 490)) (by positivity)
  simp only [layer, floor, Row.floor, far, q, bits_ofNat 256, bits_ofNat 511, bits_ofNat 217, bits_ofNat 299, bits_ofNat 333, bits_ofNat 490, bits_ofNat 216,
    bits_ofNat 159, bits_ofNat 238]
  refine le_trans (b := (1.002 : ℝ) * ((2 * ((W : ℝ) + (12 + 1) * W) + W + cap + W) * (1 / 2 ^ 256) + cap * (1 / 506115506930881 ^ 4) + (W + (12 + 1) * W + W) ^ 2 * (1 / 2 ^ 511) +
    6662 * W * (1 / 2 ^ 256) + (1 / 2 ^ 217 + 1 / 2 ^ 299 + (6662 * W + W) * (1 / 2 ^ 333) + (69701 * W + 2 ^ 18 * (6662 * W + W)) * (6662 * W + W) * (1 / 2 ^ 490) +
    2 * cap * (1 / 2 ^ 160))) + W * (1 / 2 ^ 249)) (by gcongr) ?_
  nlinarith

end OutsideTables.Work
