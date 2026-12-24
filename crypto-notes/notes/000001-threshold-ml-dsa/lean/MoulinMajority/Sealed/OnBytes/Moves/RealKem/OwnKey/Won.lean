import MoulinMajority.Sealed.OnBytes.Moves.RealKem.OwnKey.WonProof
/-! # The witnesses for the goal under the key's own approvals -/
namespace MoulinMajority.Sealed.OnBytes.Moves.RealKem.OwnKey
theorem won : WonHere := Making.Won.won_chance
theorem excused_is_trivial : ExcusedIsTrivial := fun _ _ => Making.Won.level_four
theorem no_sharing : NoSharing := fun _ _ => Making.Won.no_sharing
end MoulinMajority.Sealed.OnBytes.Moves.RealKem.OwnKey
