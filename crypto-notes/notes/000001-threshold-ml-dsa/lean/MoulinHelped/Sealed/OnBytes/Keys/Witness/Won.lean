import MoulinHelped.Sealed.OnBytes.Keys.Witness.WonProof
/-! # The witnesses for the goal on forgery -/
namespace MoulinHelped.Sealed.OnBytes.Keys.Making
theorem won : Won := Seen.won_chance
theorem excused_is_trivial : ExcusedIsTrivial := fun _ _ => level_four
end MoulinHelped.Sealed.OnBytes.Keys.Making
