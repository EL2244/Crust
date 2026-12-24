import Graupel.Tamper.Refused.Proof
/-! # The top theorems on Graupel after a change, with commands to reshare made void -/
namespace Graupel.Tamper.Refused
theorem unforgeable : Unforgeable := Deaf.unforgeable
theorem quantum_unforgeable : QuantumUnforgeable := Deaf.quantum
theorem unforgeable_at_release : AtRelease := Deaf.carried unforgeable_at_release_after_tampering
theorem unforgeable_in_clear : InClear := Deaf.carried unforgeable_in_clear_after_tampering
theorem carries : Carries := Deaf.carries
theorem lifts : Lifts := Deaf.lifted
theorem at_least : Stricter := Deaf.atLeast
end Graupel.Tamper.Refused
