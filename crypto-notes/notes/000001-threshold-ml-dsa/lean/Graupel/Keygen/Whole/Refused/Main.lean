import Graupel.Keygen.Whole.Refused.Proof
/-! # The top theorems on Graupel after its key generation, with commands to reshare made void -/
namespace Graupel.Keygen.Whole.Refused
theorem unforgeable : Unforgeable := Deaf.unforgeable
theorem carries : Carries := Deaf.carries
theorem at_least : Stricter := Deaf.atLeast
end Graupel.Keygen.Whole.Refused
