import MoulinMajority.Proof.Packed.AlgCovers
noncomputable section
namespace MoulinMajority.Packed

theorem shifts (hs : Sizes) : Shifts := shifts_of points_move covers_move hs
end MoulinMajority.Packed
