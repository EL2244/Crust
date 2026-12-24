import Ml87.Glaze.Game.Proof.Argument.Accepts
import Ml87.Glaze.Game.Proof.Argument.Top
import Ml87.Glaze.Game.Proof.Argument.Salts
import Ml87.Glaze.Game.Proof.Argument.Blinded
import Ml87.Glaze.Game.Proof.Argument.Boards
import Ml87.Glaze.Game.Proof.Argument.Agrees
import Ml87.Glaze.Game.Proof.Argument.Mixes
import Ml87.Glaze.Game.Proof.Argument.Argues.Top
import Ml87.Glaze.Game.Pool.Main
-- A copy of `Glaze.Game.Argument.Main` at the constants of ML-DSA-87.
/-! # Glaze's argument: the theorems -/
namespace Glaze.Game

theorem lifts : Lifts := Argument.lifts
theorem honestChecks : Complete := Argument.Honest.complete_of Argument.honestGaps Argument.points Argument.lifts Argument.columns.1
theorem honestAccepted : Accepts := Argument.Honest.accepts_of honestChecks
theorem workEnds : WorkEnds := Argument.workEnds
theorem solved : Solved := Argument.solved
theorem identitiesNeeded : IdentitiesNeeded := Argument.Honest.identitiesNeeded_of Argument.columns.1
theorem positionsNeeded : PositionsNeeded := Argument.positionsNeeded
theorem lemmaP : LemmaP := Argument.lemmaP_of Argument.Salted.salts_hold Argument.hides Argument.Salted.boards_hold
  (Argument.agrees_of Argument.coset Argument.degreeTest Argument.mixes Argument.points Argument.places lifts)
theorem argues : Argues := Argument.Host.argues_of lemmaP
theorem wholeToKeyOnly : WholeToKeyOnly := Argument.wholeToKeyOnly_of argues poolToKeyOnly
theorem wholeToLattices : WholeToLattices := Argument.wholeToLattices_of argues poolToLattices
theorem wholeForgerCounts : WholeForgerCounts := Argument.wholeForgerCounts_of argues poolForgerCounts

end Glaze.Game
