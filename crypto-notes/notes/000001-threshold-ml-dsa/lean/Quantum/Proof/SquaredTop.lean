import Quantum.Proof.SquaredLayer
import Quantum.Proof.SquaredAct
import Quantum.Proof.SquaredStem
import Quantum.Proof.SquaredSteps
import Quantum.Proof.BaseMean
/-! # The rule Squared for quantum adversaries, with no hypothesis -/
namespace Quantum
open Telling
theorem squaredRule : SquaredRule := steps.2 formed (steps.1 layerStep actStep leafStep) stemShare valued
end Quantum
