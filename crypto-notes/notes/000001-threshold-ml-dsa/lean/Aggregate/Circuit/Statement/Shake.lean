import Aggregate.Circuit.Statement.Verifier
/-! # SHAKE256

`shake256` is the function H of FIPS 204 in note 000014, and of section 3 of specs/moraine-two-layer.md. -/

namespace Aggregate.Circuit.Rounds.Shake

/-- The hash H(str, ℓ) of FIPS 204, section 3.7, on a bit string. -/
@[irreducible] def shake256 (M : List Bool) (ℓ : ℕ) : List Octet := Seal.wrap <| Lib.octets (Standards.Fips204.H.bits M ℓ)

end Aggregate.Circuit.Rounds.Shake
