import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.Signing.Top
/-! # The runs on three machines hold -/
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Signing
theorem signs_on_bytes : Signs := signs
theorem won_on_bytes : Won := won_chance
theorem excused_is_trivial : ExcusedIsTrivial := fun _ _ => level_four
theorem needs_test : NeedsTest := needsTest
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Signing
