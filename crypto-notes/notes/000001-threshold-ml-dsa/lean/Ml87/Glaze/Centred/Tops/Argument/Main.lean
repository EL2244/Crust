import Ml87.Glaze.Centred.Game.Argument.Main
import Ml87.Glaze.Centred.Game.Proof.Tame
-- A copy of `Glaze.Centred.Tops.Argument.Main` at the constants of ML-DSA-87.
/-! # Glaze with the centred row at ML-DSA-87: the argument -/
namespace Ml87.Glaze.Centred
open _root_.Glaze

theorem lifts : _root_.Glaze.Game.Lifts := _root_.Glaze.Game.lifts
theorem honestChecks : _root_.Glaze.Game.Complete := _root_.Glaze.Game.honestChecks
theorem honestAccepted : _root_.Glaze.Game.Accepts := _root_.Glaze.Game.honestAccepted
theorem workEnds : _root_.Glaze.Game.WorkEnds := _root_.Glaze.Game.workEnds
theorem solved : _root_.Glaze.Game.Solved := _root_.Glaze.Game.solved
theorem identitiesNeeded : _root_.Glaze.Game.IdentitiesNeeded := _root_.Glaze.Game.identitiesNeeded
theorem positionsNeeded : _root_.Glaze.Game.PositionsNeeded := _root_.Glaze.Game.positionsNeeded
theorem lemmaP : _root_.Glaze.Game.LemmaP := _root_.Glaze.Game.lemmaP
theorem argues : _root_.Glaze.Game.Argues := _root_.Glaze.Game.argues
theorem wholeToKeyOnly : _root_.Glaze.Game.WholeToKeyOnly := _root_.Glaze.Game.wholeToKeyOnly
theorem wholeForgerCounts : _root_.Glaze.Game.WholeForgerCounts := _root_.Glaze.Game.wholeForgerCounts
theorem Whole.nearHaarTame : _root_.Glaze.Game.NearHaarTame := _root_.Glaze.Game.nearHaarTame

end Ml87.Glaze.Centred
