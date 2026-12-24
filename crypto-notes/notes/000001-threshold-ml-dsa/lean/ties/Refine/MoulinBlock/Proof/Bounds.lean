import Refine.MoulinBlock.Proof.GameOnline
import Block.Wire.Main
/-! # The model's bounds on the games on code -/
namespace Refine.MoulinBlock
theorem carried : Carried := carried_of Block.secure Block.secure_wide
theorem inNumbers : InNumbers := inNumbers_of Block.added_terms Block.in_numbers
theorem carriedOnWire : CarriedOnWire := carriedOnWire_of Block.Wire.Main.secure_on_wire
end Refine.MoulinBlock
