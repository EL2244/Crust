import Ml87.Glaze.Centred.Game.Proof.Sessions.ScoreTie
import Ml87.Glaze.Centred.Game.Proof.Sessions.SaneLight
import Ml87.Glaze.Centred.Game.Proof.Sessions.TieLight
-- A copy of `Glaze.Centred.Game.Proof.Sessions.Score` at the constants of ML-DSA-87.
/-! # Sessions: the step Score -/
noncomputable section
namespace Glaze.Game.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image

theorem saneAt5 : SaneAt 5 := saneAt5_of saneAt0 saneAt1
end Glaze.Game.Sess
