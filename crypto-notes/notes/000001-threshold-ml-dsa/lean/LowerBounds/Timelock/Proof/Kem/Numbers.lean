import LowerBounds.Timelock.Proof.Kem.Views2
/-! Rounding of the counts. -/

namespace LowerBounds.Timelock.Count

theorem ceil_ok (b lam kap len : ℕ) (hl : 1 ≤ lam) (hk : lam ≤ kap) (hlen : 2 * kap + 1 ≤ len) :
    let r := ⌈((b : ℝ) + lam) / (len - kap - lam / 2 - 1)⌉₊
    1 ≤ r ∧ 2 * (b + lam) + 2 * r + 2 * (kap * r) + lam * r ≤ 2 * (len * r) := by
  intro r
  have hl' : (1 : ℝ) ≤ lam := by exact_mod_cast hl
  have hlen' : (2 : ℝ) * kap + 1 ≤ len := by exact_mod_cast hlen
  have hk' : (lam : ℝ) ≤ kap := by exact_mod_cast hk
  have hd : (0 : ℝ) < len - kap - lam / 2 - 1 := by linarith
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have h1 : ((b : ℝ) + lam) / (len - kap - lam / 2 - 1) ≤ r := Nat.le_ceil _
  rw [div_le_iff₀ hd] at h1
  constructor
  · exact Nat.one_le_iff_ne_zero.2 fun h0 => by
      have : (r : ℝ) = 0 := by exact_mod_cast h0
      rw [this] at h1; linarith
  · have : (2 : ℝ) * (b + lam) + 2 * r + 2 * (kap * r) + lam * r ≤ 2 * (len * r) := by nlinarith
    exact_mod_cast this

theorem floor_ok (p lam : ℝ) (m : ℕ) (hp : 0 < p) (hp1 : p ≤ 1) (hl : 3 ≤ lam) (hm : lam / p - 1 ≤ m) :
    (1 - p) ^ m ≤ Real.exp (-lam) := by
  have h1 : 1 - p ≤ Real.exp (-(p + p ^ 2 / 2)) := by
    rcases eq_or_lt_of_le hp1 with h | h
    · rw [h]; simp; positivity
    · have hlog : Real.log (1 - p) ≤ -(p + p ^ 2 / 2) := by
        have := Real.abs_log_sub_add_sum_range_le (x := p) (by rw [abs_of_pos hp]; exact h) 0
        have hs := (Real.hasSum_pow_div_log_of_abs_lt_one (x := p) (by rw [abs_of_pos hp]; exact h))
        have hle := sum_le_hasSum (Finset.range 2) (fun n _ => by positivity) hs
        simp [Finset.sum_range_succ] at hle
        norm_num at hle
        linarith
      calc 1 - p = Real.exp (Real.log (1 - p)) := (Real.exp_log (by linarith)).symm
        _ ≤ _ := Real.exp_le_exp.2 hlog
  calc (1 - p) ^ m ≤ (Real.exp (-(p + p ^ 2 / 2))) ^ m := pow_le_pow_left₀ (by linarith) h1 m
    _ = Real.exp (m * -(p + p ^ 2 / 2)) := by rw [← Real.exp_nat_mul]
    _ ≤ Real.exp (-lam) := by
      apply Real.exp_le_exp.2
      have h2 : lam - p ≤ p * m := by
        have : p * (lam / p - 1) ≤ p * m := mul_le_mul_of_nonneg_left hm hp.le
        rwa [mul_sub, mul_div_cancel₀ _ hp.ne', mul_one] at this
      nlinarith

end LowerBounds.Timelock.Count
