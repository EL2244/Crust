import MoulinHelped.Proof.Packed.AlgCovers
noncomputable section
namespace MoulinHelped.Packed

theorem shifts (hs : Sizes) : Shifts := shifts_of points_move covers_move hs
end MoulinHelped.Packed
