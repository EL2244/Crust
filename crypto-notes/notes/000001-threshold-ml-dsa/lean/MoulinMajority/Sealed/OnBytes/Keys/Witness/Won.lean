import MoulinMajority.Sealed.OnBytes.Keys.Witness.WonProof
/-! # The witnesses for the goal under the key's own approvals -/
namespace MoulinMajority.Sealed.OnBytes.Keys.Making
theorem won_here : WonHere := Seen.won_chance
theorem excused_is_trivial : ExcusedIsTrivial := fun _ _ => level_four
end MoulinMajority.Sealed.OnBytes.Keys.Making
