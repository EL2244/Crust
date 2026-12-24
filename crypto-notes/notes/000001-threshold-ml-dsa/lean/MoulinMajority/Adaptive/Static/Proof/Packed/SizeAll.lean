-- Counterpart under static corruption: `MoulinMajority.Proof.Packed.SizeAll`.
import MoulinMajority.Adaptive.Static.Proof.Packed.SizeSized
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Packed

theorem sizes : Sizes := fun _ _ h => sized h
end MoulinMajority.Adaptive.Packed
