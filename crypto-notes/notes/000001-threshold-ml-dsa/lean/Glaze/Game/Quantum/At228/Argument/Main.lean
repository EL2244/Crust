import Glaze.Game.Quantum.At228.Proof.Argument.Accepts
import Glaze.Game.Quantum.At228.Proof.Argument.Top
import Glaze.Game.Quantum.At228.Proof.Argument.Salts
import Glaze.Game.Quantum.At228.Proof.Argument.Blinded
import Glaze.Game.Quantum.At228.Proof.Argument.Boards
import Glaze.Game.Quantum.At228.Proof.Argument.Agrees
import Glaze.Game.Quantum.At228.Proof.Argument.Mixes
import Glaze.Game.Quantum.At228.Proof.Argument.Argues.Top
import Glaze.Game.Pool.Main
import Glaze.Game.Argument.Main
/-! # Glaze's argument: the theorems -/
namespace Glaze.Game.At228

theorem honestChecks : Complete := Argument.Honest.complete_of Argument.honestGaps Argument.points Argument.lifts Argument.columns.1
theorem honestAccepted : Accepts := Argument.Honest.accepts_of honestChecks
theorem workEnds : WorkEnds := Argument.workEnds
theorem solved : Solved := Argument.solved
theorem identitiesNeeded : IdentitiesNeeded := Argument.Honest.identitiesNeeded_of Argument.columns.1
theorem positionsNeeded : PositionsNeeded := Argument.positionsNeeded
theorem lemmaPClassical : LemmaP := Argument.lemmaP_of Argument.Salted.salts_hold Argument.hides Argument.Salted.boards_hold
  (Argument.agrees_of Argument.coset Argument.degreeTest Argument.mixes Argument.points Argument.places lifts)
theorem arguesClassical : Argues := Argument.Host.argues_of lemmaPClassical
theorem wholeToKeyOnly : WholeToKeyOnly := Argument.wholeToKeyOnly_of arguesClassical poolToKeyOnly
theorem wholeToLattices : WholeToLattices := Argument.wholeToLattices_of arguesClassical poolToLattices
theorem wholeToGrid : WholeToGrid := Argument.wholeToGrid_of arguesClassical poolToGrid
theorem wholeToContinuous : WholeToContinuous := Argument.wholeToContinuous_of arguesClassical realizes toContinuous
theorem wholeForgerCounts : WholeForgerCounts := Argument.wholeForgerCounts_of arguesClassical poolForgerCounts

end Glaze.Game.At228
