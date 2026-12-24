-- Counterpart under static corruption: `MoulinHelped.Proof.Packed.SizeAll`.
import MoulinHelped.Adaptive.Static.Proof.Packed.SizeSized
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Packed

theorem sizes : Sizes := fun _ _ h => sized h
end MoulinHelped.Adaptive.Packed
