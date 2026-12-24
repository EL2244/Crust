import Proof.Model.Word

/-!
# Fields of fields, of joined words and of a conjunction

`bits_at x p w` is the field of `w` bits at bit `p` of a word `x`. This file rewrites such
fields when the word is itself a field, a join of two words, or a conjunction, at any
position and width.
-/

namespace FrodoAsm

/-! ## Fields of fields and of joined words -/

/-- A field of a field of a word is a field of the word, where the inner field has the bits
that the outer one reads. -/
theorem bits_at_bits_at {N n r : Nat} (x : BitVec N) (p q w : Nat) (h : q + w ≤ n) :
    (bits_at (bits_at x p n : BitVec n) q w : BitVec r) =
      bits_at x (p + q) w := by
  -- Each side is a resizing of a field of `w` bits, and the two fields are equal bit by bit.
  show BitVec.setWidth r (BitVec.extractLsb' q w (BitVec.setWidth n (BitVec.extractLsb' p n x)))
    = BitVec.setWidth r (BitVec.extractLsb' (p + q) w x)
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro (i : Nat) (hi : i < w)
  -- Bit `i` of the outer field is bit `q + i` of the inner one, which is below `n`.
  have hlt : q + i < n := by omega
  simp only [BitVec.setWidth_eq, BitVec.getLsbD_extractLsb', hi, hlt, decide_true,
    Bool.true_and, Nat.add_assoc]

/-- A field of two words joined that is inside the low word is that field of the low word. -/
theorem bits_at_join_low {m n N r : Nat} (v : BitVec m) (u : BitVec n) (p w : Nat)
    (h : p + w ≤ n) (hN : p + w ≤ N) :
    (bits_at (glue v u : BitVec N) p w : BitVec r) = bits_at u p w := by
  show BitVec.setWidth r (BitVec.extractLsb' p w (BitVec.setWidth N (v ++ u))) =
    BitVec.setWidth r (BitVec.extractLsb' p w u)
  -- The field is inside the result of the join, by `hN`, and inside its low word, by `h`.
  rw [BitVec.extractLsb'_setWidth_of_le hN, BitVec.extractLsb'_append_eq_of_add_le h]

/-- A field of two words joined that starts at or above the high word is a field of the high
word, where the result of the join has every bit of the two words. -/
theorem bits_at_join_high {m n N r : Nat} (v : BitVec m) (u : BitVec n) (p w : Nat)
    (h : n ≤ p) (hN : m + n ≤ N) :
    (bits_at (glue v u : BitVec N) p w : BitVec r) = bits_at v (p - n) w := by
  show BitVec.setWidth r (BitVec.extractLsb' p w (BitVec.setWidth N (v ++ u))) =
    BitVec.setWidth r (BitVec.extractLsb' (p - n) w v)
  -- Each side is a resizing of a field of `w` bits, and the two fields are equal bit by bit.
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro (i : Nat) (hi : i < w)
  -- Bit `p + i` of the join is above the low word, and is bit `p - n + i` of the high word
  -- where the result of the join has it.
  have hge : ¬ p + i < n := by omega
  have hsub : p + i - n = p - n + i := by omega
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hi,
    hge, hsub, decide_true, Bool.true_and, ite_false]
  show (decide (p + i < N) && v.getLsbD (p - n + i)) = v.getLsbD (p - n + i)
  by_cases hlt : p + i < N
  · -- The bit is inside the result of the join.
    simp only [hlt, decide_true, Bool.true_and]
  · -- The bit is at or above `N`, so its place in `v` is at or above `m`: both sides are
    -- false.
    have hm : m ≤ p - n + i := by omega
    simp only [hlt, decide_false, Bool.false_and, BitVec.getLsbD_of_ge v _ hm]

/-- The field of a word that is the whole word is the word. -/
theorem bits_at_self {n : Nat} (a : BitVec n) : (bits_at a 0 n : BitVec n) = a := by
  -- The field of every bit is the word, and the resizing to its own width leaves it.
  show BitVec.setWidth n (BitVec.extractLsb' 0 n a) = a
  rw [BitVec.extractLsb'_eq_self, BitVec.setWidth_eq]

/-! ## A field of a conjunction -/

/-- A field of the conjunction of two words is the conjunction of their fields. -/
theorem bits_at_and {n r : Nat} (x y : BitVec n) (p w : Nat) :
    (bits_at ((x &&& y)) p w : BitVec r) =
      ((bits_at x p w) &&& (bits_at y p w)) := by
  show BitVec.setWidth r (BitVec.extractLsb' p w (x &&& y)) =
    BitVec.setWidth r (BitVec.extractLsb' p w x) &&& BitVec.setWidth r (BitVec.extractLsb' p w y)
  -- The conjunction passes through the field and then through the resizing.
  rw [BitVec.extractLsb'_and, BitVec.setWidth_and]

end FrodoAsm
