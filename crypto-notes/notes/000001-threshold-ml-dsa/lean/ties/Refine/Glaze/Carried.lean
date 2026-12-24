import Refine.Glaze.Game
import Refine.Glaze.Proof.Carried.Start
import Refine.Glaze.Proof.Carried.Rounds
import Refine.Glaze.Proof.Carried.Early
import Refine.Glaze.Proof.Carried.Prove
import Refine.Glaze.Proof.Carried.Late
import Refine.Glaze.Proof.Carried.Top
import Refine.Glaze.Proof.Reasons.Early
import Refine.Glaze.Proof.Reasons.Block
import Refine.Glaze.Proof.Reasons.Top
import Refine.Glaze.Proof.Bytes.Top
import Refine.Glaze.Proof.Bytes.Plain
import Refine.Glaze.Proof.Bytes.ArgueCells
import Refine.Glaze.Proof.Bytes.Turn
import Refine.Glaze.Proof.Pairs.Main
import Refine.Glaze.Proof.Game.Fair
import Glaze.Game.Streams.Main
/-! # The bound of the game on streams, carried to the text of the steps -/
namespace Refine.Glaze.Carried
open Play

theorem handles : Handles fun _ => True := fun Y K g pub dealt hg k i S x _ => by
  cases x <;> first
    | exact handles_start Y K g pub dealt hg k i S _ rfl | exact handles_rounds Y K g pub dealt hg k i S _ rfl
    | exact handles_early Y K g pub dealt hg k i S _ rfl | exact late_of handles_prove Y K g pub dealt hg k i S _ rfl
theorem carriedInForm : Play.Carried := carried_of handles
theorem sameCode : Play.SameCode := fun Y X s i S f => by
  refine ⟨⟨polys (Y.Δ.rest s.2.2.key S i), Y.ρ.D, (Y.shape _ (Y.Δ.shape _)).1, (Y.shape _ (Y.Δ.shape _)).2,
    Glaze.Game.Spec.variance Y.ρ false, Glaze.Game.Spec.variance Y.ρ true, Glaze.Game.Spec.variance Y.ρ true⟩,
    .ofFn fun a => .ofFn fun b => Fips204.ntt (.ofFn (s.1.1.2 a b)), ⟨?_, ?_, ?_, ?_, ?_⟩, holding .., rfl, fun r c y => same_ntt s.1.1.2 r c y⟩
  all_goals simp only [programsFor]
theorem muted : Play.Muted := muted_of handles fun Y K g pub dealt s t c hg k sim i S x hx => by
  cases x <;> first
    | exact sees_pool Y K g pub dealt s t c hg k sim i S _ rfl | exact sees_block Y K g pub dealt s t c hg k sim i S _ rfl | exact (hx rfl).elim
theorem lifted : Play.Lifted := lifted_of carriedInForm muted (fun _ => Play.apart) fun _ z h w =>
  (Classical.em (Point.Argues z)).elim (arg_cells z) fun a => (Classical.em (Point.Turns z)).elim (turn_cells z h) (plain_cells z h · w a)
theorem rereads : Play.Rereads := Play.rereads
theorem unbiased : Play.Unbiased := Play.unbiased
theorem unmasked : Play.Unmasked := Play.unmasked

end Refine.Glaze.Carried
