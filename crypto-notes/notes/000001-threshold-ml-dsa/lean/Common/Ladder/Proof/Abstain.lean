import Common.Ladder.Statement.Abstain
noncomputable section
namespace Common.Ladder

theorem abstains_eq {p p' : ℝ} (h : p + p' ≠ 0) : abstains p p' = (p' - p) ^ 2 / (2 * (p + p')) := by
  unfold abstains; rw [if_neg h]; field_simp; ring

theorem abstains_step {p p' a : ℝ} (hp : 0 ≤ p) (hp' : 0 ≤ p') (h : abstains p p' ≤ a) : √p' ≤ √p + √(2 * a) := by
  by_cases h0 : p + p' = 0
  · have : p' = 0 := by linarith
    rw [this, Real.sqrt_zero]; positivity
  have hpos : 0 < p + p' := lt_of_le_of_ne (by linarith) (Ne.symm h0)
  rw [abstains_eq h0, div_le_iff₀ (by linarith)] at h
  obtain ⟨x, hx, rfl⟩ : ∃ x, 0 ≤ x ∧ p = x ^ 2 := ⟨√p, Real.sqrt_nonneg _, (Real.sq_sqrt hp).symm⟩
  obtain ⟨y, hy, rfl⟩ : ∃ y, 0 ≤ y ∧ p' = y ^ 2 := ⟨√p', Real.sqrt_nonneg _, (Real.sq_sqrt hp').symm⟩
  rw [Real.sqrt_sq hx, Real.sqrt_sq hy]
  have h1 : (y - x) ^ 2 * (x ^ 2 + y ^ 2) ≤ 2 * a * (x ^ 2 + y ^ 2) := by
    have : (y ^ 2 - x ^ 2) ^ 2 = (y - x) ^ 2 * (x ^ 2 + y ^ 2) + (y - x) ^ 2 * (2 * (x * y)) := by ring
    have : 0 ≤ (y - x) ^ 2 * (2 * (x * y)) := by positivity
    linarith
  have h2 : (y - x) ^ 2 ≤ 2 * a := le_of_mul_le_mul_right h1 hpos
  have := Real.le_sqrt_of_sq_le h2
  linarith

theorem abstainHybrid : AbstainHybrid := by
  intro L p a hp h
  have key : ∀ n ≤ L, √(p n) ≤ √(p 0) + n * √(2 * a) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have := abstains_step (hp n) (hp (n + 1)) (h n (by omega))
      have := ih (by omega)
      push_cast; linarith
  calc p L = √(p L) ^ 2 := (Real.sq_sqrt (hp L)).symm
    _ ≤ _ := by gcongr; exact key L le_rfl

theorem abstainTight : AbstainTight := by
  intro a ha i
  by_cases h0 : (i : ℝ) ^ 2 * a + ((i : ℝ) + 1) ^ 2 * a = 0
  · unfold abstains; rw [if_pos h0]; exact ha
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hpos : 0 < (i : ℝ) ^ 2 * a + ((i : ℝ) + 1) ^ 2 * a := lt_of_le_of_ne (by positivity) (Ne.symm h0)
  rw [abstains_eq h0, div_le_iff₀ (by linarith)]
  nlinarith [sq_nonneg a]
end Common.Ladder
