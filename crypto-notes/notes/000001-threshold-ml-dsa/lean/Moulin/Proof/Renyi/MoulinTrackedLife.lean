import Moulin.Proof.Renyi.MoulinTrackedOf

open scoped ENNReal

namespace Moulin.Proof.Renyi.Ad

theorem moulin_tracked_life_uses {nb M : ℕ} (hM : M ≤ 97 * 2 ^ 58) :
    ENNReal.ofReal ((H2.Cl.s0q : ℝ) ^ min nb M * (H2.Cl.sigq : ℝ) ^ M) ^ (1 / ((512 : ℕ) : ℝ)) ≤
        ENNReal.ofReal (1058 / 1000) ∧
      ((min nb M : ℕ) : ℝ≥0∞) * ENNReal.ofReal (H2.Cl.epsq : ℝ) ≤
        ENNReal.ofReal (123 / 100 / 2 ^ 134) := by
  have a1 : (1 : ℝ) ≤ H2.Cl.s0q := by exact_mod_cast (by decide +kernel : (1 : ℚ) ≤ H2.Cl.s0q)
  have a2 : (1 : ℝ) ≤ H2.Cl.sigq := by exact_mod_cast (by decide +kernel : (1 : ℚ) ≤ H2.Cl.sigq)
  have a3 : (H2.Cl.s0q : ℝ) * H2.Cl.sigq ≤ 1 + 1901 / 100 / 2 ^ 64 := by
    have := (Rat.cast_le (K := ℝ)).2
      (by decide +kernel : H2.Cl.s0q * H2.Cl.sigq ≤ 1 + 1901 / 100 / 2 ^ 64)
    push_cast at this; exact this
  have a4 : 97 * (2 : ℝ) ^ 58 * H2.Cl.epsq ≤ 123 / 100 / 2 ^ 134 := by
    have := (Rat.cast_le (K := ℝ)).2
      (by decide +kernel : 97 * 2 ^ 58 * H2.Cl.epsq ≤ 123 / 100 / 2 ^ 134)
    push_cast at this; exact this
  have h : ((H2.Cl.s0q : ℝ) * H2.Cl.sigq) ^ (97 * 2 ^ 58) ≤ (1058 / 1000 : ℝ) ^ 512 := by
    refine (pow_le_of_small (Q := 97 * 2 ^ 58) (a := 512 * 64) (y := 8794 / 10000000)
      (k := 10008802 / 10000000) (by positivity) a3
      (by rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_mul]; norm_num) (by norm_num) (by norm_num)
      (by norm_num)).trans ?_
    rw [mul_comm 512 64, pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have := (Rat.cast_le (K := ℝ)).2
      (by decide +kernel : (10008802 / 10000000 : ℚ) ^ 64 ≤ 1058 / 1000)
    push_cast at this; exact this
  obtain ⟨b1, b2⟩ := factor_le (eps := (H2.Cl.epsq : ℝ)) (k := 1058 / 1000) (a := 512) (nb := nb)
    (by norm_num) a1 a2 (by norm_num) hM h
  refine ⟨b1, b2.trans ?_⟩
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal
    (by rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]; exact a4)

end Moulin.Proof.Renyi.Ad
