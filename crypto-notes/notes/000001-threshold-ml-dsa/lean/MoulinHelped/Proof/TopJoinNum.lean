import Common.Hops.Proof.ToolsHold
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Signer.Whole.TopNum
import MoulinMajority.Proof.Reduction.TopNum
import MoulinHelped.Model.Claims
import MoulinHelped.Proof.Packed.Base
open MoulinMajority.Reduction
noncomputable section
namespace MoulinHelped
open Classical Shared.Games Moulin.Proof Common Finset Real
open Common.Hop (tools)
open Moulin.Proof.Chain (eTable_le moves_le)
set_option exponentiation.threshold 6000

theorem floor_le {G : Setup} (hnb : G.maxRuns ≤ 2 ^ 64) : checkError G ≤ 1 / 2 ^ 89 := by
  have h : (G.maxRuns : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hnb
  have a (k : ℕ) (hk : 154 ≤ k) : (G.maxRuns : ℝ) / 2 ^ k ≤ 1 / 2 ^ 90 := by
    refine (div_le_div₀ (by positivity) h (by positivity) (pow_le_pow_right₀ one_le_two hk)).trans_eq (by norm_num)
  unfold checkError
  linarith [a 329 (by norm_num), a 169 (by norm_num), show (1 : ℝ) / 2 ^ 90 + 1 / 2 ^ 90 = 1 / 2 ^ 89 by norm_num]

theorem ratio_le {G : Setup} (hR : G.maxKeys ≤ 2 ^ 23) (hB : G.maxBatches ≤ 2 ^ 64) : samplerFactor G ≤ 1.001 := by
  have h' : (G.maxBatches : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hB
  have e' : (2 : ℝ) ^ (-76.4 : ℝ) ≤ 1 / 2 ^ 76 := by
    refine (rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) (show (-76.4 : ℝ) ≤ -76 by norm_num)).trans (le_of_eq ?_)
    rw [rpow_neg (by norm_num), show ((76 : ℝ)) = ((76 : ℕ) : ℝ) by norm_num, rpow_natCast, one_div]
  have y0 : 0 ≤ (G.maxBatches : ℝ) * 2 ^ (-76.4 : ℝ) := by positivity
  have y1 : (G.maxBatches : ℝ) * 2 ^ (-76.4 : ℝ) ≤ 1 / 2 ^ 12 := (mul_le_mul h' e' (by positivity) (by positivity)).trans (by norm_num)
  have h : (G.maxKeys : ℝ) ≤ 2 ^ 23 := by exact_mod_cast hR
  have e : (2 : ℝ) ^ (-89.29 : ℝ) ≤ 1 / 2 ^ 89 := by
    have := rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) (show (-89.29 : ℝ) ≤ -89 by norm_num)
    refine this.trans (le_of_eq ?_)
    rw [rpow_neg (by norm_num), show ((89 : ℝ)) = ((89 : ℕ) : ℝ) by norm_num, rpow_natCast, one_div]
  have e0 : (0 : ℝ) ≤ 2 ^ (-89.29 : ℝ) := rpow_nonneg (by norm_num) _
  have x0 : 0 ≤ (G.maxKeys : ℝ) * 2 ^ (-89.29 : ℝ) := mul_nonneg (Nat.cast_nonneg _) e0
  have x1 : (G.maxKeys : ℝ) * 2 ^ (-89.29 : ℝ) ≤ 1 / 2 ^ 66 :=
    (mul_le_mul h e e0 (by positivity)).trans (by norm_num)
  have a := abs_exp_sub_one_le (x := (G.maxKeys : ℝ) * 2 ^ (-89.29 : ℝ) + G.maxBatches * 2 ^ (-76.4 : ℝ))
    (by rw [abs_of_nonneg (add_nonneg x0 y0)]; linarith [show (1 / 2 ^ 66 + 1 / 2 ^ 12 : ℝ) ≤ 1 by norm_num])
  rw [abs_of_nonneg (add_nonneg x0 y0)] at a
  unfold samplerFactor
  have := (abs_le.1 a).2
  linarith [show (2 : ℝ) * (1 / 2 ^ 66 + 1 / 2 ^ 12) ≤ 0.001 by norm_num]

theorem figure_of (bound : Bound) : Concrete := fun G ok hnb hR hb ho A n d h M Y hA hs hn hM hY => by
  intro x
  set T : ℝ := 1 / 2 ^ 1000 + 1.02 * (1.04 * (Y + 1 / 2 ^ 4900) ^ (511 / 512 : ℝ) + 1 / 2 ^ 134) ^ (4095 / 4096 : ℝ) with hT
  have sum (c : ℕ → ℕ → ℝ → ℝ) : MoulinMajority.Reduction.bound G.caps Chain.law21 4096
      ((Up.mixed n d h c).under id (1024 * (M + 2))) (32 * (M + 2)) ((simulator G).run A.shadow) ≤ G.maxKeys * T := by
    refine (sum_le_card_nsmul _ _ _ fun κ hκ => ?_).trans (by rw [card_range, nsmul_eq_mul]; rfl)
    have c := core_figure (C := G.caps) (show 8 * G.maxBatches ≤ 2 ^ 67 by omega) ho (n := n) (d := d) (h := h)
      (k := 34 * (G.maxAttempts + 32 * (M + 2)) + 74 + 1 * (1024 * (M + 2))) (by omega) _ (hY κ (mem_range.1 hκ))
    refine add_le_add eTable_le (mul_le_mul (moves_le (Nat.zero_le _)) ?_ (rpow_nonneg (core_nonneg ..) _)
      (by norm_num))
    rw [show (1 - 1 / 4096 : ℝ) = 4095 / 4096 by norm_num]
    exact rpow_le_rpow (core_nonneg ..) c (by norm_num)
  have S0 : 0 ≤ (G.maxKeys : ℝ) * T := by
    rcases Nat.eq_zero_or_pos G.maxKeys with h0 | hp
    · rw [h0, Nat.cast_zero, zero_mul]
    · have Y0 : 0 ≤ Y := (add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg).trans (hY 0 hp)
      have a : 0 ≤ (Y + 1 / 2 ^ 4900) ^ (511 / 512 : ℝ) := rpow_nonneg (by positivity) _
      have b : 0 ≤ (1.04 * (Y + 1 / 2 ^ 4900) ^ (511 / 512 : ℝ) + 1 / 2 ^ 134) ^ (4095 / 4096 : ℝ) :=
        rpow_nonneg (by positivity) _
      exact mul_nonneg (Nat.cast_nonneg _) (by rw [hT]; positivity)
  have r0 : 0 ≤ samplerFactor G := (exp_pos _).le
  have t (c : ℕ → ℕ → ℝ → ℝ) : checkError G + samplerFactor G * MoulinMajority.Reduction.bound G.caps Chain.law21 4096
      ((Up.mixed n d h c).under id (1024 * (M + 2))) (32 * (M + 2)) ((simulator G).run A.shadow) ≤ x := by
    refine add_le_add (floor_le hnb) ?_
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (sum c) r0).trans (mul_le_mul_of_nonneg_right (ratio_le hR hb) S0)
  have b := bound G 4096 ok (by norm_num) (by norm_num)
  refine ⟨(b.2.2 A n d h M hA hs).1.trans (t (Gains.quantum n d h).collide), fun e r => ?_⟩
  obtain ⟨c, v, u⟩ := Up.ranged_gains tools hA r
  obtain ⟨u0, u1⟩ := u 1 (1024 * (M + 2)) (.inl rfl) (by omega)
  exact (b.1 _ _ M v hs).2.trans (add_le_add (t c) (le_trans (le_mul_of_one_le_left u0 (by norm_num)) u1))
end MoulinHelped
