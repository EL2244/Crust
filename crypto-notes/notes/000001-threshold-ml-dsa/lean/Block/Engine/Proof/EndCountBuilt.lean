import Block.Engine.Proof.EndCountCost
import Block.Engine.Proof.EndLaw
import Moulin.Proof.Engine.EndCountBuilt
open Moulin.Sampler
noncomputable section
namespace MoulinBlock.Engine
export Moulin.Engine (End.built_near End.le_two_rpow End.ofNat_mul_ofReal End.price_wide End.two_rpow_le
  End.weights_length)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.End
open Classical Finset
open Moulin.Sampler (w weights)
open scoped ENNReal

theorem price_sum : 154112 * (2 : ℝ) ^ (-100.48 : ℝ) + 732755953 * 2 ^ (-104.04 : ℝ) + 709891524 * 2 ^ (-104.61 : ℝ) ≤
    2 ^ (-73.85 : ℝ) := by
  have e1 : (2 : ℝ) ^ (-100.48 : ℝ) = 2 ^ (-104 : ℝ) * 2 ^ (((88 : ℤ) : ℝ) / (25 : ℕ)) := by
    rw [← Real.rpow_add two_pos]; norm_num
  have e2 : (2 : ℝ) ^ (-104.04 : ℝ) = 2 ^ (-104 : ℝ) * 2 ^ (((-1 : ℤ) : ℝ) / (25 : ℕ)) := by
    rw [← Real.rpow_add two_pos]; norm_num
  have e3 : (2 : ℝ) ^ (-104.61 : ℝ) = 2 ^ (-104 : ℝ) * 2 ^ (((-61 : ℤ) : ℝ) / (100 : ℕ)) := by
    rw [← Real.rpow_add two_pos]; norm_num
  have e4 : (2 : ℝ) ^ (-73.85 : ℝ) = 2 ^ (-104 : ℝ) * (2 ^ (30 : ℝ) * 2 ^ (0.15 : ℝ)) := by
    rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; norm_num
  have b1 : (2 : ℝ) ^ (((88 : ℤ) : ℝ) / (25 : ℕ)) ≤ 11.472 := two_rpow_le (by norm_num) (by norm_num) (by norm_num)
  have b2 : (2 : ℝ) ^ (((-1 : ℤ) : ℝ) / (25 : ℕ)) ≤ 0.97266 := two_rpow_le (by norm_num) (by norm_num) (by norm_num)
  have b3 : (2 : ℝ) ^ (((-61 : ℤ) : ℝ) / (100 : ℕ)) ≤ 0.6552 := two_rpow_le (by norm_num) (by norm_num) (by norm_num)
  have b4 : (1.109 : ℝ) ≤ 2 ^ (0.15 : ℝ) := (le_two_rpow (p := 3) (q := 20) (by norm_num) (by norm_num) (by norm_num)).trans
    (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num))
  have b5 : (2 : ℝ) ^ (30 : ℝ) = 1073741824 := by norm_num
  have hp : (0 : ℝ) < 2 ^ (-104 : ℝ) := by positivity
  rw [e1, e2, e3, e4, b5]
  have : 154112 * (2 : ℝ) ^ (((88 : ℤ) : ℝ) / (25 : ℕ)) + 732755953 * 2 ^ (((-1 : ℤ) : ℝ) / (25 : ℕ)) +
      709891524 * 2 ^ (((-61 : ℤ) : ℝ) / (100 : ℕ)) ≤ 1073741824 * 2 ^ (0.15 : ℝ) := by
    linarith
  nlinarith

theorem price_sup {f : Bool → Dist} {i l i' l' : ℕ} (h : 1 ≤ i ∧ l ≤ w (i + 1)) (h' : 1 ≤ i' ∧ l' ≤ w (i' + 1))
    (e : f true = .wide i l) (e' : f false = .wide i' l') (hn : (weights i' l').length ≤ (weights i l).length) :
    ⨆ b, price (f b) = price (.wide i l) := by
  rw [iSup_bool_eq, e, e', sup_eq_left, price_wide h, price_wide h']
  have : ((weights i' l').length : ℝ) ≤ (weights i l).length := by exact_mod_cast hn
  refine ENNReal.ofReal_le_ofReal ?_
  gcongr
theorem total_price : total price ≤ .ofReal (2 ^ (-73.85 : ℝ)) := by
  unfold total
  rw [price_sup (f := projMask) (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel),
    price_sup (f := claimMask) (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel),
    price_sup (f := productMask) (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)]
  rw [price_wide (i := 16) (by decide +kernel), price_wide (i := 22) (by decide +kernel), price_wide (i := 5) (by decide +kernel),
    price_wide ⟨by norm_num, Nat.zero_le _⟩ (i := 6), price_wide (i := 51) (by decide +kernel),
    price_wide ⟨by norm_num, Nat.zero_le _⟩ (i := 13), price_wide (i := 13) (last := 28143753123) (by decide +kernel),
    price_wide (i := 45) (by decide +kernel), price_wide ⟨by norm_num, Nat.zero_le _⟩ (i := 3),
    price_wide (i := 15) (by decide +kernel)]
  simp only [weights_length, OfNat.ofNat_ne_zero, if_false, if_true]
  rw [show price .small = .ofReal (2 ^ (-100.48 : ℝ)) from rfl]
  simp only [ofNat_mul_ofReal]
  simp (disch := positivity) only [← ENNReal.ofReal_add]
  refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) price_sum)
  push_cast; ring

theorem built : Built := ⟨built_near, total_price⟩
end MoulinBlock.Engine.End
