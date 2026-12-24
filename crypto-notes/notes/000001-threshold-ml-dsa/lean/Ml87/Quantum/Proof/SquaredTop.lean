import Ml87.Quantum.Proof.SquaredLayer
import Ml87.Quantum.Proof.SquaredAct
import Ml87.Quantum.Proof.SquaredStem
import Ml87.Quantum.Proof.SquaredSteps
import Quantum.Proof.BaseMean
-- A copy of `Quantum.Proof.SquaredTop` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The rule Squared for quantum adversaries, with no hypothesis -/
namespace Quantum
open Telling
theorem squaredRule : SquaredRule := steps.2 formed (steps.1 layerStep actStep leafStep) stemShare valued
end Quantum
