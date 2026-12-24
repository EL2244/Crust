import LowerBounds.Copies.Wide.Proof
/-! # The shared budget for a wide key: the theorem -/
namespace LowerBounds.Copies.Wide

/-- Counts that sum to `2^28` give a block of size at most 1,024. -/
theorem share : Share := share_holds
/-- The same for parties that refuse rare challenges by a public test. -/
theorem refusing : Refusing := refusing_holds

end LowerBounds.Copies.Wide
