import Ml87.Glaze.Game.Argument.Main
import Ml87.Glaze.Game.Proof.Tame
/-! # Glaze at ML-DSA-87: the argument -/
namespace Ml87.Glaze
open _root_.Glaze

theorem lifts : Game.Lifts := Game.lifts
theorem honestChecks : Game.Complete := Game.honestChecks
theorem honestAccepted : Game.Accepts := Game.honestAccepted
theorem workEnds : Game.WorkEnds := Game.workEnds
theorem solved : Game.Solved := Game.solved
theorem identitiesNeeded : Game.IdentitiesNeeded := Game.identitiesNeeded
theorem positionsNeeded : Game.PositionsNeeded := Game.positionsNeeded
theorem lemmaP : Game.LemmaP := Game.lemmaP
theorem argues : Game.Argues := Game.argues
theorem wholeToKeyOnly : Game.WholeToKeyOnly := Game.wholeToKeyOnly
theorem wholeToLattices : Game.WholeToLattices := Game.wholeToLattices
theorem wholeForgerCounts : Game.WholeForgerCounts := Game.wholeForgerCounts
theorem Whole.nearHaarTame : Game.NearHaarTame := Game.nearHaarTame

end Ml87.Glaze
