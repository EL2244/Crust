import MoulinHelped.Proof.ByteReduced
import MoulinHelped.Proof.Game.Byte.Join
import MoulinHelped.Proof.Game.Sharp.Figure
noncomputable section
namespace MoulinHelped.Byte
open MoulinHelped

theorem real_of (linked : ChannelsIdeal) (claims : Claims) : ByteMove.Claims :=
  ⟨linked, real_bound reduced_counts linked claims.2.2.1, real_keyWhole linked claims.2.1,
    Sharp.figure_of (real_bound reduced_counts linked claims.2.2.1)⟩
end MoulinHelped.Byte
