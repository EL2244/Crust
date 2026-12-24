import MoulinMajority.Proof.PostAgree
import MoulinMajority.Proof.PostMoves
noncomputable section
namespace MoulinMajority

theorem posterior (hK : Keeps) : Posterior := posterior_of hK (splitting_of hK) (agreeing_of hK)
end MoulinMajority
