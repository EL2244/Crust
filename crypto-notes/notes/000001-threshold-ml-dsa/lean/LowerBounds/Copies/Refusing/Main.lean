import LowerBounds.Copies.Refusing.Proof
/-! # A test on the challenge, for a wide key: the theorem -/
namespace LowerBounds.Copies.Refusing

/-- Answered counts that sum to `2^28` give a block of size at most 1,024. -/
theorem wide : Wide := wide_holds

end LowerBounds.Copies.Refusing
