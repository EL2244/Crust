import Refine.Glaze.Steered
import Refine.Glaze.Recoded
import Refine.Glaze.Untailed
import Refine.Glaze.Proof.Crate.Whole
import Refine.Glaze.Proof.Crate.AsCode
/-! # The game with the crate's steering, verifier and proof bytes -/
namespace Refine.Glaze.Carried
open Play

theorem onTapes : Play.OnTapes := onTapes_of handles (fun Y K g pub dealt s t c hg k sim i S x hx => by
  cases x <;> first
    | exact sees_pool Y K g pub dealt s t c hg k sim i S _ rfl | exact sees_block Y K g pub dealt s t c hg k sim i S _ rfl | exact (hx rfl).elim)
  carriedInForm recoded.1 recoded.2 rereads lifted (fun _ => Play.apart) fun _ z h w =>
    (Classical.em (Point.Argues z)).elim (arg_cells z) fun a => (Classical.em (Point.Turns z)).elim (turn_cells z h) (plain_cells z h · w a)
theorem onChunks : Play.Thinned := thinned_of onTapes carriedInForm recoded.1 fun _ => Play.apart
theorem secureCrate : Play.SecureCrate := secureCrate_of onChunks Play.fair sharpSeries.2 Glaze.Game.Streams.Main.fresh
theorem closedCrate : Play.ClosedCrate := closedCrate_of onChunks sharpSeries.2 Glaze.Game.Streams.Main.fresh
theorem crateAsOwn : Play.CrateAsOwn := Play.crateAsOwn
theorem asCode : Play.Hosts ∧ Play.AsCode := ⟨Play.hosts, Play.asCode⟩

end Refine.Glaze.Carried
