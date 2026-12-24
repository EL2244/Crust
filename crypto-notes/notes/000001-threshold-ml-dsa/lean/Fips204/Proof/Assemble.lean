import Fips204.Proof.Rounding
/-! # The public hint recovers the cells of the commitment

If r lies within 2 gamma2 of the centre 2 gamma2 w1 of a cell, then the hint that says whether HighBits(r) differs from w1
makes UseHint(h, r) give w1 back. The hint is set only where r lies outside (-gamma2, gamma2] around the centre. -/
namespace Fips204
variable {p : Params}

/-- One coefficient. -/
theorem useHint_hintFor (hp : Stock p) (w1 e : ℤ) (hw : 0 ≤ w1 ∧ w1 < ((q - 1) / (2 * p.gamma2) : ℕ))
    (he : -(2 * (p.gamma2 : ℤ)) < e ∧ e ≤ 2 * p.gamma2) :
    useHint p (decide (highBits p (((w1 * (2 * p.gamma2) : ℤ) : Fq) + (e : Fq)) ≠ w1))
      (((w1 * (2 * p.gamma2) : ℤ) : Fq) + (e : Fq)) = w1 ∧
    (highBits p (((w1 * (2 * p.gamma2) : ℤ) : Fq) + (e : Fq)) ≠ w1 → ¬ (-(p.gamma2 : ℤ) < e ∧ e ≤ p.gamma2)) := by
  generalize hx : (((w1 * (2 * p.gamma2) : ℤ) : Fq)) = x
  have xv : (x.val : ℤ) = w1 * (2 * p.gamma2) := by
    rw [← hx, ZMod.val_intCast]
    have hm : ((((q - 1) / (2 * p.gamma2) : ℕ) : ℤ) = 44 ∧ (p.gamma2 : ℤ) = 95232) ∨
        ((((q - 1) / (2 * p.gamma2) : ℕ) : ℤ) = 16 ∧ (p.gamma2 : ℤ) = 261888) := by
      rcases hp with rfl | rfl | rfl <;> decide
    have : (q : ℤ) = 8380417 := rfl
    rcases hm with ⟨m1, m2⟩ | ⟨m1, m2⟩ <;> rw [m1] at hw <;> rw [m2, this] <;> exact Int.emod_eq_of_lt (by omega) (by omega)
  have a := add_val x e
  have u : ∀ h, useHint p h (x + (e : Fq)) = if h ∧ lowBits p (x + (e : Fq)) > 0 then
      (highBits p (x + (e : Fq)) + 1) % ((q - 1) / (2 * p.gamma2) : ℕ) else if h ∧ lowBits p (x + (e : Fq)) ≤ 0 then
      (highBits p (x + (e : Fq)) - 1) % ((q - 1) / (2 * p.gamma2) : ℕ) else highBits p (x + (e : Fq)) := fun _ => by rw [useHint, lowBits, highBits]
  rw [u]
  rcases gamma2_cases hp with g | g
  · have c := dec_char (G := 95232) (.inl rfl) (by rw [g]; rfl) (x + (e : Fq))
    have m : (((q - 1) / (2 * p.gamma2) : ℕ) : ℤ) = 44 := by rw [g]; rfl
    have g' : (p.gamma2 : ℤ) = 95232 := by rw [g]; rfl
    rw [m] at hw ⊢
    simp only [q, g'] at a c he xv ⊢
    generalize highBits p (x + (e : Fq)) = b1, lowBits p (x + (e : Fq)) = b0, ((x + (e : Fq)).val : ℤ) = y,
      (x.val : ℤ) = xx at *
    simp only [ne_eq, decide_eq_true_eq]
    have w : 0 ≤ y ∧ y < 8380417 := by omega
    obtain rfl | rfl | rfl : y = xx + e ∨ y = xx + e - 8380417 ∨ y = xx + e + 8380417 := by omega
    all_goals clear a
    all_goals constructor
    all_goals first | (split_ifs <;> omega) | (intro; omega)
  · have c := dec_char (G := 261888) (.inr rfl) (by rw [g]; rfl) (x + (e : Fq))
    have m : (((q - 1) / (2 * p.gamma2) : ℕ) : ℤ) = 16 := by rw [g]; rfl
    have g' : (p.gamma2 : ℤ) = 261888 := by rw [g]; rfl
    rw [m] at hw ⊢
    simp only [q, g'] at a c he xv ⊢
    generalize highBits p (x + (e : Fq)) = b1, lowBits p (x + (e : Fq)) = b0, ((x + (e : Fq)).val : ℤ) = y,
      (x.val : ℤ) = xx at *
    simp only [ne_eq, decide_eq_true_eq]
    have w : 0 ≤ y ∧ y < 8380417 := by omega
    obtain rfl | rfl | rfl : y = xx + e ∨ y = xx + e - 8380417 ∨ y = xx + e + 8380417 := by omega
    all_goals clear a
    all_goals constructor
    all_goals first | (split_ifs <;> omega) | (intro; omega)
end Fips204
