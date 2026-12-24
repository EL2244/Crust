import Proof.Left.Check
/-! # Masks -/
namespace PQ.Left

theorem testBit_ones (n i : Nat) : (ones n).testBit i = decide (i < n) := Nat.testBit_two_pow_sub_one n i

theorem testBit_span (o n i : Nat) : (span o n).testBit i = decide (o ≤ i ∧ i < o + n) := by
  simp only [span, Nat.testBit_shiftLeft, testBit_ones]
  by_cases h : o ≤ i <;> simp [h] <;> omega

theorem testBit_without (a b i : Nat) : (without a b).testBit i = (a.testBit i && !b.testBit i) := by
  simp only [without, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl

theorem testBit_bits (a o n i : Nat) : (bits a o n).testBit i = (decide (i < n) && a.testBit (o + i)) := by
  simp only [bits, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

theorem within_bit {a b i : Nat} (h : within a b = true) (x : a.testBit i = true) : b.testBit i = true := by
  have := congrArg (·.testBit i) (Nat.eq_of_beq_eq_true h)
  simpa only [Nat.testBit_and, x, Bool.true_and] using this

theorem beq_zero_bit {a : Nat} (h : Nat.beq a 0 = true) (i : Nat) : a.testBit i = false := by
  rw [Nat.eq_of_beq_eq_true h, Nat.zero_testBit]

end PQ.Left
