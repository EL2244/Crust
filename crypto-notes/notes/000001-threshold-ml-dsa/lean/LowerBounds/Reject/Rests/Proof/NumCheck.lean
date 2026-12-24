import LowerBounds.Reject.Rests.Proof.NumKeep
/-! # Rational bounds for roots, exponentials and moments -/
namespace LowerBounds.Reject.Rests.Num
open Real Finset

/-- A number rounded down. -/
def dn (x : ℚ) : ℚ := (⌊x * 10 ^ 12⌋ : ℚ) / 10 ^ 12

/-- A root from below. -/
def rootLo (x : ℚ) : ℚ := (Nat.sqrt ⌊x * 10 ^ 16⌋₊ : ℚ) / 10 ^ 8

/-- A root from above. -/
def rootHi (x : ℚ) : ℚ := (Nat.sqrt ⌈x * 10 ^ 16⌉₊ + 1 : ℚ) / 10 ^ 8

/-- The exponential from below. -/
def expLo (x : ℚ) : ℚ := dn (∑ i ∈ range 14, (x / 16) ^ i / i.factorial) ^ 16

/-- The exponential from above. -/
def expHi (x : ℚ) : ℚ := (∑ i ∈ range 12, (x / 64) ^ i / i.factorial + (x / 64) ^ 12 * (12 + 1) / (Nat.factorial 12 * 12)) ^ 64

/-- The moment of order `i / 2` of a gamma variable of shape `k` and rate 1, over that of order 0 or 1/2. -/
def mom (k i : ℕ) : ℚ := ∏ l ∈ range (i / 2), (k + (i % 2 : ℕ) / 2 + l : ℚ)

/-- The moment of order 1/2 from below. -/
def half (k : ℕ) : ℚ := (2 * k - 1).doubleFactorial / (2 ^ k * (k - 1).factorial) * 1.7724538509055

theorem dn_le (x : ℚ) : dn x ≤ x := by
  rw [dn, div_le_iff₀ (by positivity)]; exact Int.floor_le _

theorem rootLo_sq {x : ℚ} (hx : 0 ≤ x) : rootLo x ^ 2 ≤ x := by
  rw [rootLo, div_pow, div_le_iff₀ (by positivity), ← pow_mul]
  exact le_trans (by exact_mod_cast Nat.sqrt_le' _) (Nat.floor_le (by positivity))

theorem rootHi_pos (x : ℚ) : 0 < rootHi x := by unfold rootHi; positivity

theorem le_rootHi_sq (x : ℚ) : x ≤ rootHi x ^ 2 := by
  rw [rootHi, div_pow, le_div_iff₀ (by positivity), ← pow_mul]
  exact (Nat.le_ceil _).trans (by exact_mod_cast (Nat.lt_succ_sqrt' _).le)

theorem sqrt_le_rootHi {y : ℝ} {x : ℚ} (h : y ≤ x) : √y ≤ rootHi x :=
  sqrt_le_iff.2 ⟨by exact_mod_cast (rootHi_pos x).le, h.trans (by exact_mod_cast le_rootHi_sq x)⟩

theorem expLo_le {x : ℚ} (hx : 0 ≤ x) : 0 < expLo x ∧ (expLo x : ℝ) ≤ exp x := by
  have h1 : (1 : ℚ) ≤ ∑ i ∈ range 14, (x / 16) ^ i / i.factorial := by
    rw [sum_range_succ']
    simpa using sum_nonneg fun i _ => (by positivity : 0 ≤ (x / 16) ^ (i + 1) / ((i + 1).factorial : ℚ))
  have h2 : 0 < dn (∑ i ∈ range 14, (x / 16) ^ i / i.factorial) :=
    div_pos (by exact_mod_cast Int.floor_pos.2 (by nlinarith)) (by positivity)
  refine ⟨pow_pos h2 _, ?_⟩
  rw [show (x : ℝ) = (16 : ℕ) * (x / 16) by push_cast; ring, exp_nat_mul, expLo, Rat.cast_pow]
  refine pow_le_pow_left₀ (by exact_mod_cast h2.le) (le_trans (Rat.cast_le.2 (dn_le _)) ?_) _
  push_cast
  exact sum_le_exp_of_nonneg (by positivity) _

theorem exp_neg_le_inv {y : ℝ} {x : ℚ} (hx : 0 ≤ x) (h : x ≤ y) : exp (-y) ≤ 1 / expLo x := by
  rw [exp_neg, one_div]
  exact inv_anti₀ (by exact_mod_cast (expLo_le hx).1) ((expLo_le hx).2.trans (exp_le_exp.2 h))

theorem le_expHi {x : ℚ} (hx : 0 ≤ x) (h : x ≤ 64) : exp x ≤ expHi x := by
  have h' : (x : ℝ) ≤ 64 := by exact_mod_cast h
  rw [show (x : ℝ) = (64 : ℕ) * (x / 64) by push_cast; ring, exp_nat_mul, expHi, Rat.cast_pow]
  refine pow_le_pow_left₀ (exp_pos _).le ?_ _
  have := exp_bound' (x := x / 64) (by positivity) (by linarith) (n := 12) (by norm_num)
  push_cast at this ⊢
  exact this

theorem gamma_add {s : ℝ} (hs : 0 < s) (j : ℕ) : Gamma (s + j) = Gamma s * ∏ l ∈ range j, (s + l) := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.cast_succ, ← add_assoc, Gamma_add_one (by positivity), ih, prod_range_succ]; ring

theorem mom_eq {k : ℕ} (hk : 0 < k) (i : ℕ) :
    Gamma (k + i / 2) / Gamma k = mom k i * if Even i then 1 else Gamma (k + 1 / 2) / Gamma k := by
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  have := (Gamma_pos_of_pos k0).ne'
  obtain ⟨j, rfl | rfl⟩ := i.even_or_odd'
  · rw [if_pos (even_two_mul j), mom, Nat.mul_div_cancel_left _ two_pos, Nat.mul_mod_right,
      show (k : ℝ) + (2 * j : ℕ) / 2 = k + j by push_cast; ring, gamma_add k0]
    simp [mul_div_cancel_left₀ _ this]
  · rw [if_neg (by simp), mom, show (2 * j + 1) / 2 = j by omega, show (2 * j + 1) % 2 = 1 by omega,
      show (k : ℝ) + (2 * j + 1 : ℕ) / 2 = k + 1 / 2 + j by push_cast; ring, gamma_add (by positivity)]
    push_cast; field_simp

theorem half_le {k : ℕ} (hk : 0 < k) : (half k : ℝ) ≤ Gamma (k + 1 / 2) / Gamma k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have h : (1.7724538509055 : ℝ) ≤ √π := le_sqrt_of_sq_le (by linarith [pi_gt_d20])
  rw [Gamma_nat_add_half, Nat.cast_succ, Gamma_nat_eq_factorial, half]
  push_cast
  rw [div_div, div_mul_eq_mul_div]
  gcongr

theorem root_two_pi : (2.5066282 : ℝ) ≤ √(2 * π) ∧ √(2 * π) ≤ 2.5066283 :=
  ⟨le_sqrt_of_sq_le (by linarith [pi_gt_d20]), sqrt_le_iff.2 ⟨by norm_num, by linarith [pi_lt_d20]⟩⟩

end LowerBounds.Reject.Rests.Num
