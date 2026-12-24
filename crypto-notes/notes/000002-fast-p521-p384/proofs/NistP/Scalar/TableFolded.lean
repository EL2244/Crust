import NistP.Scalar.TableLookup

/-!
# Table lookup in a folded table

The fold is the algebraic normal form of the table; BearSSL's `des_ct.c` reads the S-boxes of DES in this way.
-/
namespace NistP

variable {w : ℕ} {m : ℕ → BitVec w}

theorem selectFolded_congr {t t' : ℕ → BitVec w} : ∀ (j a a' : ℕ),
    (∀ x < 2 ^ j, t (a + x) = t' (a' + x)) → selectFolded m t a j = selectFolded m t' a' j
  | 0, a, a', h => h 0 (by simp)
  | j + 1, a, a', h => by
    have : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
    rw [selectFolded, selectFolded, selectFolded_congr j a a' fun x hx => h x (by omega),
      selectFolded_congr j (a + 2 ^ j) (a' + 2 ^ j) fun x hx => by
        rw [add_assoc, add_assoc]; exact h _ (by omega)]

theorem selectFolded_xor (t t' : ℕ → BitVec w) : ∀ (j a : ℕ),
    selectFolded m (fun x => t x ^^^ t' x) a j = selectFolded m t a j ^^^ selectFolded m t' a j
  | 0, _ => rfl
  | j + 1, a => by
    rw [selectFolded, selectFolded, selectFolded, selectFolded_xor t t' j, selectFolded_xor t t' j]
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and]
    generalize (m j).getLsbD i = p
    generalize (selectFolded m t a j).getLsbD i = q
    generalize (selectFolded m t' a j).getLsbD i = r
    generalize (selectFolded m t (a + 2 ^ j) j).getLsbD i = s
    generalize (selectFolded m t' (a + 2 ^ j) j).getLsbD i = u
    revert p q r s u; decide

theorem selectFolded_folded (t : ℕ → BitVec w) (i : ℕ) : ∀ (b c : ℕ),
    (∀ j < b, m j = maskOf w (i.testBit j)) →
    selectFolded m (folded t b) (2 ^ b * c) b = t (2 ^ b * c + i % 2 ^ b)
  | 0, c, _ => by simp [selectFolded, folded, Nat.mod_one]
  | b + 1, c, hm => by
    have e0 : 2 ^ (b + 1) * c = 2 ^ b * (2 * c) := by ring
    have e1 : 2 ^ b * (2 * c) + 2 ^ b = 2 ^ b * (2 * c + 1) := by ring
    have ih := fun c => selectFolded_folded t i b c fun j hj => hm j (by omega)
    have lo : selectFolded m (folded t (b + 1)) (2 ^ b * (2 * c)) b
        = selectFolded m (folded t b) (2 ^ b * (2 * c)) b :=
      selectFolded_congr b _ _ fun x hx => by
        have : (2 ^ b * (2 * c) + x).testBit b = false := by
          rw [Nat.testBit_two_pow_mul_add _ hx]; simp
        simp [folded, foldPass, this]
    have hi : selectFolded m (folded t (b + 1)) (2 ^ b * (2 * c + 1)) b
        = selectFolded m (folded t b) (2 ^ b * (2 * c + 1)) b ^^^
          selectFolded m (folded t b) (2 ^ b * (2 * c)) b := by
      rw [selectFolded_congr (t := folded t b) (t' := fun x => folded t b (x - 2 ^ b)) b
        (2 ^ b * (2 * c)) (2 ^ b * (2 * c + 1)) fun x _ => by rw [← e1]; congr 1; omega,
        ← selectFolded_xor]
      refine selectFolded_congr b _ _ fun x hx => ?_
      have : (2 ^ b * (2 * c + 1) + x).testBit b = true := by
        rw [Nat.testBit_two_pow_mul_add _ hx]; simp
      simp [folded, foldPass, this]
    rw [selectFolded, e0, e1, lo, hi, ih, ih, hm b (by omega), Nat.mod_pow_succ,
      Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (i / 2 ^ b) with h | h
    · simp [h, maskOf]
    · simp only [h, decide_true, maskOf, ite_true, BitVec.allOnes_and, mul_one]
      rw [BitVec.xor_comm (t _), BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, ← e1]
      congr 1; omega

/-- STATUS: The table lookup in a folded table of `2 ^ b` entries, with the masks of the `b` bits of
`i < 2 ^ b`, gives entry `i` of the table before folding. -/
theorem selectFolded_eq (t : ℕ → BitVec w) {i b : ℕ} (hi : i < 2 ^ b)
    (hm : ∀ j < b, m j = maskOf w (i.testBit j)) : selectFolded m (folded t b) 0 b = t i := by
  simpa [Nat.mod_eq_of_lt hi] using selectFolded_folded t i b 0 hm

/-- STATUS: The table lookup in a folded table of `2 ^ b` entries reads only the lowest `b` bits of the index:
for any `i` it gives entry `i % 2 ^ b` of the table before folding. -/
theorem selectFolded_mod (t : ℕ → BitVec w) (i b : ℕ) (hm : ∀ j < b, m j = maskOf w (i.testBit j)) :
    selectFolded m (folded t b) 0 b = t (i % 2 ^ b) := by
  simpa using selectFolded_folded t i b 0 hm

example : ∀ i < 8, selectFolded (fun j => maskOf 8 (i.testBit j))
    (folded (fun x => BitVec.ofNat 8 (37 * x + 5)) 3) 0 3 = BitVec.ofNat 8 (37 * i + 5) := by decide

end NistP
