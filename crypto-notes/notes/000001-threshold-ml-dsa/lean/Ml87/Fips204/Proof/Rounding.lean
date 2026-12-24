import Ml87.Fips204.Proof.Base
-- A copy of `Fips204.Proof.Rounding` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The two lemmas on rounding that the correctness of FIPS 204 rests on -/
namespace Fips204
variable {p : Params}

theorem gamma2_cases (h : Stock p) : p.gamma2 = 95232 ∨ p.gamma2 = 261888 := by
  rcases h with rfl | rfl | rfl <;> decide
theorem dec_char {G : ℤ} (hG : G = 95232 ∨ G = 261888) (h : (p.gamma2 : ℤ) = G) (r : Fq) :
    ((r.val : ℤ) < 8380417 - G ∧ (r.val : ℤ) = highBits p r * (2 * G) + lowBits p r ∧ -G < lowBits p r ∧ lowBits p r ≤ G ∧ 0 ≤ highBits p r) ∨
    (8380417 - G ≤ (r.val : ℤ) ∧ highBits p r = 0 ∧ lowBits p r = r.val - 8380417) := by
  have := r.val_lt
  simp only [highBits, lowBits, decompose, modpm, q, h] at this ⊢
  generalize r.val = n at this ⊢
  rcases hG with rfl | rfl <;> norm_num <;> split_ifs <;> simp only [true_and] <;> omega
theorem add_val (r : Fq) (s : ℤ) : (((r + s : Fq).val : ℕ) : ℤ) = (r.val + s) % 8380417 := by
  have := ZMod.val_intCast (n := q) (r.val + s)
  simpa [q] using this
theorem cast_modpm (z : Fq) : ((modpm z.val q : ℤ) : Fq) = z := by
  have : ((z.val : ℤ) % (q : ℕ)) = z.val := Int.emod_eq_of_lt (by omega) (by exact_mod_cast z.val_lt)
  simp only [modpm, this]
  split_ifs
  · simp
  · rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_self, sub_zero, ZMod.natCast_zmod_val]
/-- A hint made for a short z gives the high bits of r + z back. -/
theorem use_make (h : Stock p) (r : Fq) (s : ℤ) (hs : s.natAbs < p.gamma2) : useHint p (makeHint p s r) r = highBits p (r + s) := by
  have a := add_val r s
  have v := r.val_lt
  have u : ∀ x, useHint p x r = if x ∧ lowBits p r > 0 then (highBits p r + 1) % ((q - 1) / (2 * p.gamma2) : ℕ) else
    if x ∧ lowBits p r ≤ 0 then (highBits p r - 1) % ((q - 1) / (2 * p.gamma2) : ℕ) else highBits p r := fun _ => by rw [useHint, lowBits, highBits]
  rw [u, makeHint]
  rcases gamma2_cases h with g | g
  · have c1 := dec_char (G := 95232) (.inl rfl) (by rw [g]; rfl) r
    have c2 := dec_char (G := 95232) (.inl rfl) (by rw [g]; rfl) (r + s)
    rw [g] at hs ⊢
    simp only [q, decide_eq_true_eq] at v ⊢
    generalize highBits p r = a1, lowBits p r = a0, highBits p (r + s) = b1, lowBits p (r + s) = b0, (r + s).val = y, r.val = x at *
    norm_num
    split_ifs <;> omega
  · have c1 := dec_char (G := 261888) (.inr rfl) (by rw [g]; rfl) r
    have c2 := dec_char (G := 261888) (.inr rfl) (by rw [g]; rfl) (r + s)
    rw [g] at hs ⊢
    simp only [q, decide_eq_true_eq] at v ⊢
    generalize highBits p r = a1, lowBits p r = a0, highBits p (r + s) = b1, lowBits p (r + s) = b0, (r + s).val = y, r.val = x at *
    norm_num
    split_ifs <;> omega
/-- A short s moves no high bits if the low bits leave room for it. -/
theorem high_add (h : Stock p) (r : Fq) (s : ℤ) (hs : (lowBits p r).natAbs + s.natAbs < p.gamma2) : highBits p (r + s) = highBits p r := by
  have a := add_val r s
  have v := r.val_lt
  rcases gamma2_cases h with g | g
  · have c1 := dec_char (G := 95232) (.inl rfl) (by rw [g]; rfl) r
    have c2 := dec_char (G := 95232) (.inl rfl) (by rw [g]; rfl) (r + s)
    rw [g] at hs
    simp only [q] at v
    generalize (((r + s).val : ℕ) : ℤ) = y at *
    have w : 0 ≤ y ∧ y < 8380417 := by omega
    obtain rfl | rfl | rfl : y = r.val + s ∨ y = r.val + s - 8380417 ∨ y = r.val + s + 8380417 := by omega
    all_goals clear a; omega
  · have c1 := dec_char (G := 261888) (.inr rfl) (by rw [g]; rfl) r
    have c2 := dec_char (G := 261888) (.inr rfl) (by rw [g]; rfl) (r + s)
    rw [g] at hs
    simp only [q] at v
    generalize (((r + s).val : ℕ) : ℤ) = y at *
    have w : 0 ≤ y ∧ y < 8380417 := by omega
    obtain rfl | rfl | rfl : y = r.val + s ∨ y = r.val + s - 8380417 ∨ y = r.val + s + 8380417 := by omega
    all_goals clear a; omega
end Fips204
