import Refine.SeedEngineFirm.Proof.Honest.Whole.Tally
import Refine.SeedEngineFirm.Proof.Honest.Whole.Shown
/-! # The claims of Statement.HonestWhole -/
namespace Refine.SeedEngineFirm.Proof
open Honest
theorem tallyPasses : TallyPasses := Whole.tally_passes
theorem repliesShow : RepliesShow := Whole.replies_show
theorem placeRows : PlaceRows := Whole.place_rows
end Refine.SeedEngineFirm.Proof
