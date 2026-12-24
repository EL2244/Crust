-- Counterpart under static corruption: `MoulinMajority.Proof.Packed.AlgAll`.
import MoulinMajority.Adaptive.Static.Proof.Packed.AlgCovers
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Packed

theorem shifts (hs : Sizes) : Shifts := shifts_of points_move covers_move hs
end MoulinMajority.Adaptive.Packed
