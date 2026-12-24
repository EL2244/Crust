import Proof.Model.Word
import Proof.Common.LanesWide
import Proof.Common.LanesWideUnary
import Proof.Common.SubwordShift

/-!
# Eight words of 16 bits in a vector register

Lane `j` of a register `X` of 128 bits is `lane8 X j`, the field of 16 bits at bit `16 * j`. The
lemmas give lane `j` of what an instruction of AdvSIMD on 16-bit lanes leaves as a term of the lanes
of its operands: of a function of each lane, and of a word in every lane.
-/

namespace FrodoAsm

/-- Lane `j` of eight lanes of 16 bits of a vector. -/
abbrev lane8 (x : BitVec 128) (j : Nat) : BitVec 16 := bits_at x (16 * j) 16

/-- Lane `j` of `both8 f` of two vectors is `f` of lane `j` of each. -/
theorem lane8_both8 (f : BitVec 16 → BitVec 16 → BitVec 16) (X Y : BitVec 128) (j : Nat)
    (hj : j < 8) : lane8 (both8 f X Y) j = f (lane8 X j) (lane8 Y j) :=
  bits_at_both8 f X Y (Nat.le_refl 128) j hj

/-- Lane `j` of `each8 f` of a vector is `f` of lane `j`. -/
theorem lane8_each8 (f : BitVec 16 → BitVec 16) (X : BitVec 128) (j : Nat) (hj : j < 8) :
    lane8 (each8 f X) j = f (lane8 X j) :=
  bits_at_each8 f X (Nat.le_refl 128) j hj

/-- Lane `j` of a word of 16 bits in every lane is the word. -/
theorem lane8_duplicate (d : BitVec 16) (j : Nat) (hj : j < 8) :
    lane8 (replicate_to d) j = d := by
  have hz : 16 * j % 16 = 0 := Nat.mul_mod_right 16 j
  rw [lane8, bits_at_duplicate d (16 * j) 16 (by omega) (by omega), hz]
  exact bits_at_self d

end FrodoAsm
