import Refine.Glaze.Crate
import Refine.Glaze.Proof.InBytes
import Refine.Glaze.Witness.Reach
/-! # The bounds for provers that write the crate's bytes -/
namespace Refine.Glaze.Carried
open Play

theorem inBytes : Play.InBytes := Play.inBytes
theorem carried : Play.CarriedInBytes := carriedInBytes_of carriedInForm recoded.1
theorem sameReplies : Play.RepliesInBytes := repliesInBytes_of handles (fun Y K g pub dealt s t c hg k sim i S x hx => by
  cases x <;> first
    | exact sees_pool Y K g pub dealt s t c hg k sim i S _ rfl | exact sees_block Y K g pub dealt s t c hg k sim i S _ rfl | exact (hx rfl).elim) repliesInForm
theorem secure : Play.SecureInBytes :=
  secureInBytes_of (secure_of carriedInForm Play.fair sharpSeries.2 Glaze.Game.Streams.Main.fresh) recoded.1
theorem closed : Play.ClosedInBytes := closedInBytes_of carriedInForm recoded.1 sharpSeries.2 Glaze.Game.Streams.Main.fresh
theorem reaches : Play.ReachesInBytes := Reach.reaches_of handles fun Y K g pub dealt s t c hg k sim i S x hx => by
  cases x <;> first
    | exact sees_pool Y K g pub dealt s t c hg k sim i S _ rfl | exact sees_block Y K g pub dealt s t c hg k sim i S _ rfl | exact (hx rfl).elim

end Refine.Glaze.Carried
