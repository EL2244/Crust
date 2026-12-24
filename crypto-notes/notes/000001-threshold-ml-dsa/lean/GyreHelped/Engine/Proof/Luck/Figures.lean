import GyreHelped.Engine.Statement.Claims
/-! # The figures of the bound on luck

With at most 1,024 holders, the mass `ε` of one batch is below `2^-343`: `(2^24 + 256 + 3124 N)/q^16` with `q^16 > 2^367`. -/
noncomputable section
namespace GyreHelped.Engine.Luck
open Common

/-- **The figure of ε.** With at most 1,024 holders, `ε < 2^-343`. -/
theorem eps_lt (p : Setup) (hN : p.N ≤ 1024) : p.eps < 1 / 2 ^ 343 := by
  unfold Setup.eps
  have hq : (0 : ℝ) < (q : ℝ) ^ 16 := by positivity
  rw [div_lt_div_iff₀ hq (by positivity), one_mul]
  have h1 : ((2 ^ 24 + 256 + 3124 * p.N : ℕ) : ℝ) * 2 ^ 343 < ((q ^ 16 : ℕ) : ℝ) := by
    have : (2 ^ 24 + 256 + 3124 * p.N) * 2 ^ 343 < q ^ 16 := by
      calc (2 ^ 24 + 256 + 3124 * p.N) * 2 ^ 343 ≤ (2 ^ 24 + 256 + 3124 * 1024) * 2 ^ 343 := by gcongr
        _ < q ^ 16 := by decide +kernel
    exact_mod_cast this
  calc (2 ^ 24 + 256 + 3124 * (p.N : ℝ)) * 2 ^ 343 = ((2 ^ 24 + 256 + 3124 * p.N : ℕ) : ℝ) * 2 ^ 343 := by
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]; norm_num
    _ < ((q ^ 16 : ℕ) : ℝ) := h1
    _ = (q : ℝ) ^ 16 := Nat.cast_pow _ _

/-- **The figure of luck.** With at most 1,024 holders, `2^128` calls of the coin hash, `2^64` signing batches and `2^32` key
generations of the least honest helper, luck is below `2^-239`: the calls give about `2^-239.98`, and the batches under
`2^-278`. -/
theorem luck_lt (p : Setup) (hN : p.N ≤ 1024) {Qc Qb Rk : ℕ} (hQc : Qc ≤ 2 ^ 128) (hQb : Qb ≤ 2 ^ 64) (hRk : Rk ≤ 2 ^ 32) :
    luck p Qc Qb Rk < 1 / 2 ^ 239 := by
  unfold luck
  have he := eps_lt p hN
  have he0 : 0 ≤ p.eps := by unfold Setup.eps; positivity
  have hq : (0 : ℝ) < (q : ℝ) ^ 16 := by positivity
  have h1 : ((Qb : ℝ) + 2 * Rk) * p.eps ≤ (2 ^ 64 + 2 * 2 ^ 32) * (1 / 2 ^ 343) := by
    gcongr
    · exact_mod_cast hQb
    · exact_mod_cast hRk
  have h2 : (Qc : ℝ) / (q : ℝ) ^ 16 ≤ 2 ^ 128 / (q : ℝ) ^ 16 := by
    gcongr; exact_mod_cast hQc
  have h3 : (2 : ℝ) ^ 128 / (q : ℝ) ^ 16 < 3 / 4 * (1 / 2 ^ 239) := by
    rw [div_lt_iff₀ hq]
    have : (4 : ℕ) * 2 ^ 128 * 2 ^ 239 < 3 * q ^ 16 := by decide +kernel
    have h' : ((4 * 2 ^ 128 * 2 ^ 239 : ℕ) : ℝ) < ((3 * q ^ 16 : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at h'
    nlinarith
  have h4 : (2 ^ 64 + 2 * 2 ^ 32 : ℝ) * (1 / 2 ^ 343) < 1 / 4 * (1 / 2 ^ 239) := by
    rw [mul_one_div, one_div_mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
    have : (2 ^ 64 + 2 * 2 ^ 32) * (4 * 2 ^ 239) < (2 ^ 343 : ℕ) := by decide +kernel
    exact_mod_cast this
  linarith
end GyreHelped.Engine.Luck
