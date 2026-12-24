-- Counterpart under static corruption: `MoulinMajority.Proof.PostAll`.
import MoulinMajority.Adaptive.Static.Proof.PostAgree
import MoulinMajority.Adaptive.Static.Proof.PostMoves
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive

theorem posterior (hK : Keeps) : Posterior := posterior_of hK (splitting_of hK) (agreeing_of hK)
end MoulinMajority.Adaptive
