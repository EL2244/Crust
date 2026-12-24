import Block.Active.Bought.Proof.Top
/-! # The witnesses for a block with one honest signer -/
namespace Block.Active.Bought.Main

theorem passes : Passes := Bought.passes
theorem meets : Meets := Bought.meets
end Block.Active.Bought.Main
