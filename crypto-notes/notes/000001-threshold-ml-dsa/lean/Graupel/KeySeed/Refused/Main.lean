import Graupel.KeySeed.Refused.Proof
/-! # The top theorems on keys from seeds, with commands to reshare made void -/
namespace Graupel.KeySeed.Refused
theorem unforgeable : Unforgeable := Deaf.unforgeable
theorem carries : Carries := fun _ F T N C B => ⟨Deaf.exact F T N C B, fun _ _ h => Common.Threshold.Refused.swap_calls h⟩
theorem at_least : Stricter := Deaf.atLeast
end Graupel.KeySeed.Refused
