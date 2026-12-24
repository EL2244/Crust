import MoulinUnaided.Refused.LateJoin.Proof
/-! # The top theorems for the win that commands to reshare do not void -/
namespace MoulinUnaided.Refused.LateJoin
theorem wire_secure : Released.Refused.WireSecure := ReleasedJoin.Main.wire_secureBorn
theorem wire_figure : Released.Refused.WireFigure := ReleasedJoin.Main.wire_figureBorn
theorem joined_secure : Joined.Late.Refused.Secure := ReleasedJoin.Main.joined_secureBorn
theorem joined_figure : Joined.Late.Refused.Figure := ReleasedJoin.Main.joined_figureBorn
theorem larger : LateJoinLarger := lateJoinLarger
end MoulinUnaided.Refused.LateJoin
