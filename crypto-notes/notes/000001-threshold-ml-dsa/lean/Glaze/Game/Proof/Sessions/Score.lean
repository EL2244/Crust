import Glaze.Game.Proof.Sessions.ScoreTie
import Glaze.Game.Proof.Sessions.SaneLight
import Glaze.Game.Proof.Sessions.TieLight
/-! # Sessions: the step Score -/
noncomputable section
namespace Glaze.Game.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image

theorem saneAt5 : SaneAt 5 := saneAt5_of saneAt0 saneAt1
theorem tieAt5 : TieAt 5 := tieAt5_of saneAt0 saneAt1 tieAt0 tieAt1

end Glaze.Game.Sess
