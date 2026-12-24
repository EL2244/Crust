import Ml87.Glaze.Moulin.Proof.Engine.EndCountCost
import Ml87.Glaze.Moulin.Proof.Engine.EndLaw
import Ml87.Glaze.Moulin.Proof.Games.Eng.All
-- A copy of `Moulin.Proof.Engine.EndCountBuilt`, cut to what is used here, with no constant changed.
open Moulin.Sampler
noncomputable section
namespace Moulin.Engine.End
open Classical Finset
open Moulin.Sampler (w weights)
open scoped ENNReal

theorem two_rpow_le {p : ℤ} {q : ℕ} {u : ℝ} (hq : 0 < q) (hu : 0 ≤ u) (h : (2 : ℝ) ^ p ≤ u ^ q) :
    (2 : ℝ) ^ ((p : ℝ) / q) ≤ u := by
  have e : ((2 : ℝ) ^ ((p : ℝ) / q)) ^ q = 2 ^ p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ (by positivity), Real.rpow_intCast]
  exact (pow_le_pow_iff_left₀ (by positivity) hu hq.ne').1 (e ▸ h)
theorem le_two_rpow {p : ℤ} {q : ℕ} {u : ℝ} (hq : 0 < q) (hu : 0 ≤ u) (h : u ^ q ≤ (2 : ℝ) ^ p) :
    u ≤ (2 : ℝ) ^ ((p : ℝ) / q) := by
  have e : ((2 : ℝ) ^ ((p : ℝ) / q)) ^ q = 2 ^ p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ (by positivity), Real.rpow_intCast]
  exact (pow_le_pow_iff_left₀ hu (by positivity) hq.ne').1 (e ▸ h)

theorem price_sum : 154112 * (2 : ℝ) ^ (-100.48 : ℝ) + 191952601 * 2 ^ (-104.04 : ℝ) + 185734316 * 2 ^ (-104.61 : ℝ) ≤
    2 ^ (-75.791 : ℝ) := by
  have e1 : (2 : ℝ) ^ (-100.48 : ℝ) = 2 ^ (-104 : ℝ) * 2 ^ (((88 : ℤ) : ℝ) / (25 : ℕ)) := by
    rw [← Real.rpow_add two_pos]; norm_num
  have e2 : (2 : ℝ) ^ (-104.04 : ℝ) = 2 ^ (-104 : ℝ) * 2 ^ (((-1 : ℤ) : ℝ) / (25 : ℕ)) := by
    rw [← Real.rpow_add two_pos]; norm_num
  have e3 : (2 : ℝ) ^ (-104.61 : ℝ) = 2 ^ (-104 : ℝ) * 2 ^ (((-61 : ℤ) : ℝ) / (100 : ℕ)) := by
    rw [← Real.rpow_add two_pos]; norm_num
  have e4 : (2 : ℝ) ^ (-75.791 : ℝ) = 2 ^ (-104 : ℝ) * (2 ^ (28 : ℝ) * 2 ^ (0.209 : ℝ)) := by
    rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; norm_num
  have b1 : (2 : ℝ) ^ (((88 : ℤ) : ℝ) / (25 : ℕ)) ≤ 11.472 := two_rpow_le (by norm_num) (by norm_num) (by norm_num)
  have b2 : (2 : ℝ) ^ (((-1 : ℤ) : ℝ) / (25 : ℕ)) ≤ 0.97266 := two_rpow_le (by norm_num) (by norm_num) (by norm_num)
  have b3 : (2 : ℝ) ^ (((-61 : ℤ) : ℝ) / (100 : ℕ)) ≤ 0.6552 := two_rpow_le (by norm_num) (by norm_num) (by norm_num)
  have b4 : (1.15584 : ℝ) ≤ 2 ^ (0.209 : ℝ) := (le_two_rpow (p := 14) (q := 67) (by norm_num) (by norm_num) (by norm_num)).trans
    (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num))
  have b5 : (2 : ℝ) ^ (28 : ℝ) = 268435456 := by norm_num
  have hp : (0 : ℝ) < 2 ^ (-104 : ℝ) := by positivity
  rw [e1, e2, e3, e4, b5]
  have : 154112 * (2 : ℝ) ^ (((88 : ℤ) : ℝ) / (25 : ℕ)) + 191952601 * 2 ^ (((-1 : ℤ) : ℝ) / (25 : ℕ)) +
      185734316 * 2 ^ (((-61 : ℤ) : ℝ) / (100 : ℕ)) ≤ 268435456 * 2 ^ (0.209 : ℝ) := by
    linarith
  nlinarith

theorem weights_length (i last : ℕ) : (weights i last).length = i + if last = 0 then 0 else 1 := by
  unfold weights; split_ifs <;> simp
theorem pmf_small : Dist.pmf false .small = Sampler.draw 4.2 48 16 := (Has.table (h := byH 0) 4.2 48 16).lawH
theorem pmf_wide (i last : ℕ) :
    Dist.pmf false (.wide i last) = value (Sampler.draw 13.2 155 16) (weights i last) :=
  ((Has.table (h := byH 0) 13.2 155 16).value _ (.pure 0)).lawH

theorem built_near (l : Dist) (hl : price l ≠ ⊤) (z : ℤ) :
    l.pmf false z ≤ .ofReal (Real.exp (price l).toReal) * l.pmf true z := by
  obtain ⟨c1, c2⟩ := Shared.Games.Engine.laws
  cases l with
  | small =>
    refine (pmf_small ▸ c1 z).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    simp only [price, ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 ^ (-100.48 : ℝ))]
    linarith [Real.add_one_le_exp ((2 : ℝ) ^ (-100.48 : ℝ))]
  | wide i last =>
    have hc : 1 ≤ i ∧ last ≤ w (i + 1) := by by_contra h; simp [price, h] at hl
    refine (pmf_wide i last ▸ c2 i last hc.1 hc.2 z).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    have hn : 1 ≤ (weights i last).length := by rw [weights_length]; omega
    simp only [price, hc, and_self, if_true]
    set n := (weights i last).length
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [ENNReal.toReal_ofReal (add_nonneg (by positivity) (mul_nonneg (by linarith) (by positivity))), Real.exp_add]
    have e1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn]; simp
    gcongr
    · calc (1 + (2 : ℝ) ^ (-104.04 : ℝ)) ^ n ≤ Real.exp (2 ^ (-104.04 : ℝ)) ^ n := by
            gcongr; linarith [Real.add_one_le_exp ((2 : ℝ) ^ (-104.04 : ℝ))]
        _ = Real.exp (n * 2 ^ (-104.04 : ℝ)) := by rw [← Real.exp_nat_mul]
    · calc (1 + (2 : ℝ) ^ (-104.61 : ℝ)) ^ (n - 1) ≤ Real.exp (2 ^ (-104.61 : ℝ)) ^ (n - 1) := by
            gcongr; linarith [Real.add_one_le_exp ((2 : ℝ) ^ (-104.61 : ℝ))]
        _ = Real.exp ((n - 1 : ℝ) * 2 ^ (-104.61 : ℝ)) := by rw [← Real.exp_nat_mul, e1]
  | around s c => simp [price] at hl

theorem ofNat_mul_ofReal (n : ℕ) [n.AtLeastTwo] (x : ℝ) :
    (no_index (OfNat.ofNat n) : ℝ≥0∞) * ENNReal.ofReal x = ENNReal.ofReal (OfNat.ofNat n * x) := by
  rw [ENNReal.ofReal_mul (by rw [← Nat.cast_ofNat (R := ℝ) (n := n)]; exact Nat.cast_nonneg _), ENNReal.ofReal_ofNat]
theorem price_wide {i last : ℕ} (h : 1 ≤ i ∧ last ≤ w (i + 1)) : price (.wide i last) =
    .ofReal ((weights i last).length * 2 ^ (-104.04 : ℝ) + ((weights i last).length - 1) * 2 ^ (-104.61 : ℝ)) := by
  simp only [price, h, and_self, if_true]

theorem total_price : total price ≤ .ofReal (2 ^ (-75.791 : ℝ)) := by
  unfold total
  rw [price_wide (i := 16) (by decide +kernel), price_wide (i := 21) (by decide +kernel), price_wide (i := 5) (by decide +kernel),
    price_wide ⟨by norm_num, Nat.zero_le _⟩ (i := 6), price_wide ⟨by norm_num, Nat.zero_le _⟩ (i := 51),
    price_wide ⟨by norm_num, Nat.zero_le _⟩ (i := 13), price_wide (i := 13) (last := 28143753123) (by decide +kernel),
    price_wide ⟨by norm_num, Nat.zero_le _⟩ (i := 45), price_wide ⟨by norm_num, Nat.zero_le _⟩ (i := 3),
    price_wide (i := 15) (by decide +kernel)]
  simp only [weights_length, OfNat.ofNat_ne_zero, if_false, if_true]
  rw [show price .small = .ofReal (2 ^ (-100.48 : ℝ)) from rfl]
  simp only [ofNat_mul_ofReal]
  simp (disch := positivity) only [← ENNReal.ofReal_add]
  refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) price_sum)
  push_cast; ring

theorem built : Built := ⟨built_near, total_price⟩
end Moulin.Engine.End
