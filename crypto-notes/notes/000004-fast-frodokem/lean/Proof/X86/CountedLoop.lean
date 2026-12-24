import Proof.X86.Events
import Proof.X86.Step

/-!
# Words of a count in a register

A routine with a loop keeps the number of passes left, or an index, in a register. This file
has lemmas of the words of such numbers: the difference of the words of two numbers is the word
of their difference where the second is not above the first, and the word that `SHL` leaves is
the word of the product of the number and a power of two.
-/

namespace FrodoAsm.X86

open trace_event

/-! ## The words of a count -/

/-- The difference of the words of two numbers is the word of their difference, where the second
number is not above the first. The numbers are not bounded. `BitVec.ofNat_sub_ofNat_of_le` of
Lean's core library is of any width but also takes that the second number is below two to the
width, which this lemma does not need. -/
theorem ofNat_sub_ofNat_of_le {a b : Nat} (h : b ≤ a) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  -- `a` is `a - b` plus `b`. The word of that sum is the sum of the two words, and the word of
  -- `b` cancels.
  have hab : a = a - b + b := by omega
  rw [hab, BitVec.ofNat_add, BitVec.add_sub_cancel, ← hab]

/-- The word of a number shifted left by `n` bits is the word of the product of `2 ^ n` and the
number: what `SHL` leaves of a register that has the word of a number. The product is not
bounded. -/
theorem op_shl_ofNat (a n : Nat) :
    ((BitVec.ofNat 64 a) <<< n) = BitVec.ofNat 64 (2 ^ n * a) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  -- goal : a % 2 ^ 64 * 2 ^ n % 2 ^ 64 = 2 ^ n * a % 2 ^ 64
  rw [Nat.mul_comm (2 ^ n) a, Nat.mod_mul_mod]

end FrodoAsm.X86
