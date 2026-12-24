import MoulinMajority.Sealed.Identify.Witness.SeatStatement
/-! # Controls on the product and on the rounding -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Function Common Moulin Moulin.Proof

theorem falseProduct : FalseProduct := fun r x told τ live ⟨_, h⟩ ⟨_, h'⟩ => by
  have a := (h τ live).2.2.1 0 (by norm_num)
  have b := (h' τ live).2.2.1 0 (by norm_num)
  rw [update_self, update_of_ne (show Output.nonce τ ≠ .cross τ from nofun), update_of_ne (show Output.keyMask ≠ .cross τ from nofun), ← a] at b
  exact one_ne_zero (add_eq_left.1 b)
theorem falseRounding : FalseRounding := fun m g n u d y y' δ hg small lo hi a b k e => by
  have P0 : (0 : ℝ) < Moulin.P := by norm_num [Moulin.P]
  have g1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have u1 : |(u k : ℝ)| ≤ Moulin.P := by have := (Int.cast_le (R := ℝ)).2 (small k); rwa [Int.cast_abs, Int.cast_natCast] at this
  have s₁ : |(u k : ℝ)| / (2 * g * Moulin.P) ≤ 1 / 2 := (div_le_iff₀ (by positivity)).2 (u1.trans (by nlinarith))
  have a := abs_le.1 (a k); have b := abs_le.1 (b k)
  have l₁ : -((n : ℤ) + 1) ≤ y' k - y k := by exact_mod_cast (show -((n : ℝ) + 1) ≤ y' k - y k by linarith)
  have l₂ : y' k - y k ≤ (n : ℤ) + 1 := by exact_mod_cast (show (y' k : ℝ) - y k ≤ n + 1 by linarith)
  have := (ZMod.intCast_eq_intCast_iff_dvd_sub (y k + δ) (y' k) q).1 (by push_cast; exact e.symm)
  rw [show ((q : ℕ) : ℤ) = 8380417 from rfl] at this hi
  omega
end MoulinMajority.Sealed.Identify
