import Graupel.Keygen.Joins.Refused.Proof
/-! # Graupel with no dealer and one committee, when a command to reshare counts for nothing: the theorems -/
namespace Graupel.Keygen.Joins.Refused
theorem carries : Carries := Proof.carries
theorem unforgeable : Unforgeable := Proof.unforgeable
theorem lists : Lists := Proof.lists
end Graupel.Keygen.Joins.Refused
