import Moulin.Statement.Field
noncomputable section
namespace Moulin.Proof.Up
open Classical Finset Function
open scoped ENNReal
variable {g n k : ℕ}

def bitAt (n i : ℕ) : Fp := (n.testBit i).toNat

theorem P_lt : P < 4 ^ 22 := by norm_num
theorem val_add_cases (a b : Fp) : (a + b).val = a.val + b.val ∨ (a + b).val + P = a.val + b.val := by
  rcases lt_or_ge (a.val + b.val) P with h | h
  · exact .inl (ZMod.val_add_of_lt h)
  · exact .inr (by rw [ZMod.val_add_of_le h]; omega)
end Moulin.Proof.Up
