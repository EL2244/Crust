import LowerBounds.Resharing.Witness.Controls
/-! # The class holds a system over a named field -/
namespace LowerBounds.Resharing.Toy

local instance five : Fact (Nat.Prime 5) := ⟨by norm_num⟩
/-- Over the field with five elements, the small system with revealed shares lies in the class. -/
theorem class_built : Nonempty (InClass (sys (ZMod 5) .reveal) 1 1 0) := ⟨inClass (by decide) 0⟩

end LowerBounds.Resharing.Toy
