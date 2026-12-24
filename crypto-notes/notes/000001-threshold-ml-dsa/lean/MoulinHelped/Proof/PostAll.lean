import MoulinHelped.Proof.PostAgree
import MoulinHelped.Proof.PostMoves
noncomputable section
namespace MoulinHelped

theorem posterior (hK : Keeps) : Posterior := posterior_of hK (splitting_of hK) (agreeing_of hK)
end MoulinHelped
