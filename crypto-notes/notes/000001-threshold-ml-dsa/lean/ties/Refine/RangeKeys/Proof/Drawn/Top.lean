import Refine.RangeKeys.Proof.Drawn.Join
import Refine.RangeKeys.Proof.Drawn.Draws
import Refine.RangeKeys.Proof.Drawn.Bounds
import Refine.RangeKeys.Proof.Honest.Played
/-! # The run on the real hashes -/
namespace Refine.RangeKeys.Drawn
open Honest

theorem drawn (facts : ∀ R, Facts R) : Honest.Drawn := joined draws bounds (fun R => (facts R).lays) fun R => (facts R).invites

end Refine.RangeKeys.Drawn
