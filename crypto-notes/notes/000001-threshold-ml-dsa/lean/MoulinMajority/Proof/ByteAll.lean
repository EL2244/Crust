import MoulinMajority.Proof.ByteReduced
import MoulinMajority.Proof.SharpFigure
noncomputable section
namespace MoulinMajority.Byte
open MoulinMajority

theorem real_of (linked : ChannelsIdeal) (claims : Claims) : ByteMove.Claims :=
  ⟨linked, real_bound reduced_counts linked claims.2.2.1, real_keyWhole linked claims.2.1,
    Sharp.figure_of (real_bound reduced_counts linked claims.2.2.1)⟩
end MoulinMajority.Byte
