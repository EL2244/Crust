import MoulinMajority.Sealed.OnBytes.Chosen.Witness.WonProof
/-! # The witnesses for the goal under the key's own approvals -/
namespace MoulinMajority.Sealed.OnBytes.Chosen.Making
theorem won_here : WonHere := Seen.won_chance
theorem excused_is_trivial : ExcusedIsTrivial := fun _ _ => level_four
end MoulinMajority.Sealed.OnBytes.Chosen.Making
