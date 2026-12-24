-- Counterpart under static corruption: `MoulinHelped.Proof.Packed.AlgAll`.
import MoulinHelped.Adaptive.Static.Proof.Packed.AlgCovers
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Packed

theorem shifts (hs : Sizes) : Shifts := shifts_of points_move covers_move hs
end MoulinHelped.Adaptive.Packed
