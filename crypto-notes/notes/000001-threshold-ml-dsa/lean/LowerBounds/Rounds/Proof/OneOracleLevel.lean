import LowerBounds.Rounds.Proof.OneOracleArith
/-! # The levels of one round on one oracle

A cost of at most $4.02\,\Gamma$ stays under $2^{192}$ while $K q P / p^2 \le 2^{154.6}$. Counted call by call, the forger
makes at most three times as many calls, which stay under $2^{192}$ while $K q P / p^2 \le 2^{151.4}$. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Function Finset LowerBounds.Oracle

set_option exponentiation.threshold 6000 in
theorem room_units : 16.1604 * (2 : ℝ) ^ (154.6 : ℝ) * ballSize 49 < 2 ^ 384 := by
  have := rpow_tenth_lt (e := 154.6) (x := 161604 * ballSize 49) (y := 10000 * 2 ^ 384) 1546 (by norm_num)
    (by positivity) (by
      have : 2 ^ 1546 * (161604 * ballSize 49) ^ 10 < (10000 * 2 ^ 384) ^ 10 := by rw [ball49]; decide +kernel
      exact_mod_cast this)
  have e : (16.1604 : ℝ) * 2 ^ (154.6 : ℝ) * ballSize 49 = 2 ^ (154.6 : ℝ) * (161604 * ballSize 49) / 10000 := by ring
  rw [e, div_lt_iff₀ (by norm_num)]
  linarith

set_option exponentiation.threshold 6000 in
theorem room_calls : 145.6849 * (2 : ℝ) ^ (151.4 : ℝ) * ballSize 49 < 2 ^ 384 := by
  have := rpow_tenth_lt (e := 151.4) (x := 1456849 * ballSize 49) (y := 10000 * 2 ^ 384) 1514 (by norm_num)
    (by positivity) (by
      have : 2 ^ 1514 * (1456849 * ballSize 49) ^ 10 < (10000 * 2 ^ 384) ^ 10 := by rw [ball49]; decide +kernel
      exact_mod_cast this)
  have e : (145.6849 : ℝ) * 2 ^ (151.4 : ℝ) * ballSize 49 = 2 ^ (151.4 : ℝ) * (1456849 * ballSize 49) / 10000 := by ring
  rw [e, div_lt_iff₀ (by norm_num)]
  linarith

/-- A constant times Γ is below $2^{192}$ when its square times the bits and the challenges is below $2^{384}$. -/
theorem gamma_lt_of {K q P : ℕ} {p k b B : ℝ} (hB : 0 ≤ B) (hp : 0 < p) (hk : 0 ≤ k) (hbits : K * q * P / p ^ 2 ≤ b)
    (hroom : k ^ 2 * b * B < 2 ^ 384) : k * (√(K * q * P * B : ℝ) / p) < 2 ^ 192 := by
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  rw [mul_pow, div_pow, Real.sq_sqrt (by positivity)]
  calc k ^ 2 * (K * q * P * B / p ^ 2) = k ^ 2 * (K * q * P / p ^ 2) * B := by ring
    _ ≤ k ^ 2 * b * B := by gcongr
    _ < 2 ^ 384 := hroom
    _ = (2 ^ 192) ^ 2 := by rw [← pow_mul]

theorem gamma_lt {K q P : ℕ} {p k b : ℝ} (hp : 0 < p) (hk : 0 ≤ k) (hbits : K * q * P / p ^ 2 ≤ b)
    (hroom : k ^ 2 * b * ballSize 49 < 2 ^ 384) : k * (√(K * q * P * ballSize 49 : ℝ) / p) < 2 ^ 192 :=
  gamma_lt_of (Nat.cast_nonneg _) hp hk hbits hroom

/-- **The levels.** -/
theorem one_levels {K q P : ℕ} {p s units calls : ℝ} (hp : 0 < p) (hu : 2 ^ 112 ≤ units)
    (hcost : units ≤ 4.02 * (√(K * q * P * ballSize 49 : ℝ) / p) * s) :
    (K * q * P / p ^ 2 ≤ (2 : ℝ) ^ (154.6 : ℝ) → units < 2 ^ 192 * s) ∧
      (calls ≤ 3 * units + 2 → K * q * P / p ^ 2 ≤ (2 : ℝ) ^ (151.4 : ℝ) → calls < 2 ^ 192 * s) := by
  set Γ := √(K * q * P * ballSize 49 : ℝ) / p with hΓ
  have hΓ0 : 0 ≤ Γ := by positivity
  have hs : 0 < s := by
    by_contra h
    have : 4.02 * Γ * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 h)
    have : (0 : ℝ) < 2 ^ 112 := by positivity
    linarith
  refine ⟨fun hbits => ?_, fun hc hbits => ?_⟩
  · have g := gamma_lt (k := 4.02) hp (by norm_num) hbits (by
      have := room_units
      have e : (4.02 : ℝ) ^ 2 = 16.1604 := by norm_num
      rw [e]; exact this)
    calc units ≤ 4.02 * Γ * s := hcost
      _ < 2 ^ 192 * s := by rw [hΓ]; exact mul_lt_mul_of_pos_right g hs
  · have g := gamma_lt (k := 12.07) hp (by norm_num) hbits (by
      have := room_calls
      have e : (12.07 : ℝ) ^ 2 = 145.6849 := by norm_num
      rw [e]; exact this)
    have h2 : (2 : ℝ) ≤ 0.01 * Γ * s := by
      have : (2 : ℝ) ^ 112 ≤ 4.02 * (Γ * s) := by linarith [show 4.02 * Γ * s = 4.02 * (Γ * s) by ring]
      nlinarith [show (0 : ℝ) ≤ Γ * s by positivity]
    calc calls ≤ 3 * units + 2 := hc
      _ ≤ 12.07 * Γ * s := by nlinarith
      _ < 2 ^ 192 * s := by rw [hΓ]; exact mul_lt_mul_of_pos_right g hs

end LowerBounds.Rounds
