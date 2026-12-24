import Glaze.Game.Quantum.Argument.Main
import Glaze.Game.Quantum.Pool.Main
import Glaze.Game.Quantum.Sessions.Main
import Glaze.Game.Quantum.Proof.Whole.Born
import Glaze.Game.Quantum.Proof.Whole.Join
import Glaze.Game.Quantum.Proof.Whole.Limits
import Glaze.Game.Quantum.Proof.Whole.Sampled
import Glaze.Game.Quantum.Proof.Whole.Seeds
import Glaze.Game.Quantum.Proof.Whole.Sizes
import Glaze.Game.Quantum.Proof.Whole.Solvers
/-! # Glaze against calls in superposition, the layers joined: the theorems -/
namespace Glaze.Game.Quantum
theorem unforgeable : Unforgeable := Whole.unforgeable_of argues realizes toKeyOnly toLattices
theorem wholeSolvers : WholeSolvers := Whole.wholeSolvers
theorem wholeNamed : WholeNamed := Whole.wholeNamed
theorem solverBorn : SolverBorn := Whole.solverBorn
theorem wholeVoid : WholeVoid := Whole.wholeVoid
theorem wholeMet : WholeMet := Whole.wholeMet
theorem reading : Reading := Whole.reading
theorem seeds : Seeds := Whole.seeds
theorem sampled : Sampled := Whole.sampled
theorem layerSizes : LayerSizes := Whole.layerSizes
end Glaze.Game.Quantum
