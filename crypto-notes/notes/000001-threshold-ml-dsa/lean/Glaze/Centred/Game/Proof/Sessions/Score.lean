import Glaze.Centred.Game.Proof.Sessions.ScoreTie
import Glaze.Centred.Game.Proof.Sessions.SaneLight
import Glaze.Centred.Game.Proof.Sessions.TieLight
-- A copy of `Glaze.Game.Proof.Sessions.Score` for lists of rows, files and three widths.
/-! # Sessions: the step Score -/
noncomputable section
namespace Glaze.Game.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image

theorem saneAt5 : SaneAt 5 := saneAt5_of saneAt0 saneAt1
end Glaze.Game.Sess
