import Glaze.Game.Quantum.At228.Quantum.Proof.Wire.ShortBounds
import Glaze.Game.Quantum.At228.Quantum.Proof.Wire.ShortEnd
import Glaze.Game.Quantum.At228.Quantum.Proof.Wire.ShortTop
import Glaze.Game.Quantum.At228.Quantum.Proof.Wire.Limits
import Glaze.Game.Quantum.At228.Main
/-! # `G` in superposition at 228 bits, with solvers whose answers are short for commitments, and the void region: the theorems -/
namespace Glaze.Game.At228
theorem shortSame : Quantum.Tossing.ShortSame := Quantum.Tossing.shortSame
theorem shortSolvers : Quantum.Tossing.ShortSolvers := Quantum.Tossing.shortSolvers
theorem shortNamed : Quantum.Tossing.ShortNamed := Quantum.Tossing.shortNamed
theorem shortAssembled : Quantum.Tossing.ShortAssembled := Quantum.Tossing.shortAssembled_of allSecure shortNamed Game.Quantum.allPlayed
theorem shortSecure : Quantum.Tossing.ShortSecure := Quantum.Tossing.shortSecure_of allSecure shortSame
theorem shortInFigures : Quantum.Tossing.ShortInFigures := Quantum.Tossing.shortInFigures_of allInFigures shortNamed
theorem shortBorn : Quantum.Tossing.ShortBorn := Quantum.Tossing.shortBorn_of shortSolvers
theorem allVoid : Quantum.Tossing.AllVoid := Quantum.Tossing.allVoid
end Glaze.Game.At228
