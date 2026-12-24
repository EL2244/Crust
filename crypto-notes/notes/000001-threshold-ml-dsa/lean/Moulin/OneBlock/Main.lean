import Moulin.Proof.OneBlock
/-! # One block of attempts: the theorems -/
namespace Moulin.OneBlock
theorem repetition : Repetition := repetition_holds
theorem claim : Claim := fun H =>
  ⟨fun k hk => ⟨close (H k hk).2, acceptBits (close (H k hk).2)⟩, realTest (acceptBits (close (H 1 le_rfl).2))⟩
end Moulin.OneBlock
