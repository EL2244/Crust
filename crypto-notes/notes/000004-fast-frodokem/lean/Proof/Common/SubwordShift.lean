import Proof.Common.Subword

/-!
# Fields of repeated words and lanes of 16 bits

Lemmas of fields of a word, beside those of `Proof/Common/Subword.lean`: a field of a word repeated
to fill a wider one, and a lane of 16 bits as a half of a lane of 32 bits.
-/

namespace FrodoAsm

/-- A field of a word repeated to fill a wider one, where the field is inside the wider word
and does not pass the end of a copy, is that field of the word. -/
theorem bits_at_duplicate {m n r : Nat} (d : BitVec m) (p w : Nat) (hn : p + w ≤ n)
    (hm : p % m + w ≤ m) :
    (bits_at (replicate_to d : BitVec n) p w : BitVec r) = bits_at d (p % m) w := by
  show BitVec.setWidth r (BitVec.extractLsb' p w (replicate_to d : BitVec n)) =
    BitVec.setWidth r (BitVec.extractLsb' (p % m) w d)
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro (i : Nat) (hi : i < w)
  -- Bit `p + i` of the wider word is bit `(p + i) % m` of the word, which is bit `i` of the
  -- field in the copy.
  have hlt : p + i < n := by omega
  have hmod : (p + i) % m = p % m + i := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show i < m by omega),
      Nat.mod_eq_of_lt (show p % m + i < m by omega)]
  simp only [BitVec.getLsbD_extractLsb', getLsbD_replicate_to, hi, hlt, hmod,
    decide_true, Bool.true_and]

/-- Lane `j` of 16 bits of a word is a half of its lane `j / 2` of 32 bits. -/
theorem subword16_of_subword32 {N : Nat} (x : BitVec N) (j : Nat) :
    (bits_at x (16 * j) 16 : BitVec 16) =
      bits_at (bits_at x (32 * (j / 2)) 32 : BitVec 32) (16 * (j % 2)) 16 := by
  -- The half ends inside the lane of 32 bits, and starts at bit `16 * j` of the word.
  have hin : 16 * (j % 2) + 16 ≤ 32 := by omega
  have hpos : 32 * (j / 2) + 16 * (j % 2) = 16 * j := by omega
  rw [bits_at_bits_at x (32 * (j / 2)) (16 * (j % 2)) 16 hin, hpos]

end FrodoAsm
