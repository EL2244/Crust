-- Counterpart under static corruption: `MoulinHelped.Proof.PostAll`.
import MoulinHelped.Adaptive.Static.Proof.PostAgree
import MoulinHelped.Adaptive.Static.Proof.PostMoves
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive

theorem posterior (hK : Keeps) : Posterior := posterior_of hK (splitting_of hK) (agreeing_of hK)
end MoulinHelped.Adaptive
