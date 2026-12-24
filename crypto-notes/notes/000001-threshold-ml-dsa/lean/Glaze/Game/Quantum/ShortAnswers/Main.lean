import Glaze.Game.Quantum.Proof.Wire.ShortBounds
import Glaze.Game.Quantum.AllOracles.Main
/-! # `G` in superposition, with solvers whose answers are short for commitments: the theorems -/
namespace Glaze.Game.Quantum
theorem shortCells : Tossing.ShortCells := Tossing.shortCells
theorem shortSame : Tossing.ShortSame := Tossing.shortSame
theorem shortSolvers : Tossing.ShortSolvers := Tossing.shortSolvers
theorem shortNamed : Tossing.ShortNamed := Tossing.shortNamed
theorem shortAssembled : Tossing.ShortAssembled := Tossing.shortAssembled_of allSecure shortNamed allPlayed
theorem shortSecure : Tossing.ShortSecure := Tossing.shortSecure_of allSecure shortSame
theorem shortInFigures : Tossing.ShortInFigures := Tossing.shortInFigures_of allInFigures shortNamed
theorem shortBorn : Tossing.ShortBorn := Tossing.shortBorn_of shortSolvers
end Glaze.Game.Quantum
