import Pingo.Game.Inner.Base

/-! # Pingo: the inner hops, joined -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function Real
open Common Common.Threshold Coin Relation

theorem winsAt_nonneg {Γ : Family} (n : ℕ) (C : Finset (Party Γ)) (h : Handed Γ) (D) : 0 ≤ winsAt n C h D := by
  rw [winsAt_eq]; exact ENNReal.toReal_nonneg
set_option exponentiation.threshold 400 in
/-- The five prices of a guess sum to at most `2^-253`. -/
theorem guess_sum (g : ℕ) :
    (g : ℝ) / 2 ^ 256 + g / 2 ^ 256 + g / 2 ^ 384 + g / prime + g / prime ≤ g / 2 ^ 253 := by
  have e : ((prime : ℕ) : ℝ) = 2 ^ 255 - 19 := by rw [prime, Nat.cast_sub (by norm_num)]; norm_num
  have : (1 : ℝ) / 2 ^ 256 + 1 / 2 ^ 256 + 1 / 2 ^ 384 + 1 / (2 ^ 255 - 19) + 1 / (2 ^ 255 - 19) ≤ 1 / 2 ^ 253 := by norm_num
  have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg g)
  rw [e]; simpa only [mul_add, mul_one_div] using this

theorem innerHops_of (split : Split) (salts : Salts) (gates : Gates) (replies : Replies) (turns : Turns) (matrices : Matrices)
    (directions : Directions) (failures : Failures) (locks : Locks) (responses : Responses) (foldings : Foldings)
    (masking : Masking) (scoring : Scoring) (nonces : Nonces) (attempts : Attempts) : InnerHops := by
  intro Γ C h some deal D N g L α p h2 h12 c
  have s0 : wins C h D ≤ winsAt 1 C h D := split Γ C h deal D N g p c
  have s1 : winsAt 1 C h D ≤ winsAt 2 C h D + g / 2 ^ 256 := salts Γ C h deal D N g p c
  have s2 : winsAt 2 C h D ≤ winsAt 3 C h D + g / 2 ^ 256 := gates Γ C h deal D N g p c
  have s3 : winsAt 3 C h D ≤ winsAt 4 C h D + g / 2 ^ 384 := replies Γ C h deal D N g p c
  have s4 : winsAt 4 C h D ≤ winsAt 5 C h D + g / prime := turns Γ C h deal D N g p c
  have s5 : winsAt 5 C h D ≤ winsAt 6 C h D + 1 / 2 ^ 219 := matrices Γ C h deal D N g p c
  have s6 : winsAt 6 C h D ≤ winsAt 7 C h D + 0 := directions Γ C h deal D N g p c
  have s7 : winsAt 7 C h D ≤ winsAt 8 C h D + N.s / 2 ^ 159 := failures Γ C h deal D N g p c
  have s8 : winsAt 8 C h D ≤ winsAt 9 C h D + g / prime := locks Γ C h deal D N g p c
  have s9 : winsAt 9 C h D ≤ winsAt 10 C h D + 0 := responses Γ C h deal D N g p c
  have s10 : winsAt 10 C h D ≤ winsAt 11 C h D + 0 := foldings Γ C h deal D N g p c
  have s11 : winsAt 11 C h D ≤ exp (N.masks Γ.row α) * winsAt 12 C h D ^ (1 - 1 / α) := masking Γ C h deal D N g p c α h2 h12
  have s12 : winsAt 12 C h D ≤ winsAt 13 C h D + 0 := scoring Γ C h deal D N g p c
  have s13 : winsAt 13 C h D ≤ winsAt 14 C h D + 0 := nonces Γ C h deal D N g p c
  have s14 := attempts Γ C h some deal D N g L p c
  have e : 0 ≤ 1 - 1 / α := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have last := mul_le_mul_of_nonneg_left (rpow_le_rpow (winsAt_nonneg 12 C h D)
    (show winsAt 12 C h D ≤ _ from s12.trans ((add_zero _).le.trans (s13.trans ((add_zero _).le.trans s14)))) e)
    (exp_nonneg (N.masks Γ.row α))
  have := guess_sum g
  linarith
end Pingo.Game
