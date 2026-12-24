import Gyre.Engine.Refused.Proof
/-! # Gyre's engine when commands to reshare count for nothing: the theorems -/
namespace Gyre.Engine.Scheme.Refused.Main
theorem meets : Meets := Proof.meets
theorem stricter : Stricter := Proof.stricter
theorem atEachHash : AtEachHash := Proof.atEachHash
theorem atRandomHash : AtRandomHash := Proof.atRandomHash
end Gyre.Engine.Scheme.Refused.Main
