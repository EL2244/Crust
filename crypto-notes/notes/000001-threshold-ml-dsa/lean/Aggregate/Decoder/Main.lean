import Aggregate.Decoder.Proof.Coordinates
import Aggregate.Decoder.Proof.Forms
import Aggregate.Decoder.Proof.Interpolation
import Aggregate.Decoder.Proof.RootsSplit
import Aggregate.Decoder.Proof.Routine
import Aggregate.Decoder.Proof.Search
/-! The theorems on the extractor's list decoder as a written routine. The claims stand in the files of `Aggregate.Decoder.Statement`. -/
namespace Aggregate.Decoder
theorem written : Decode.Written :=
  Decode.written
theorem atForms : Decode.AtForms :=
  Decode.atForms
theorem interpolates : Interp.RunStmt :=
  Interp.koetter_runs
theorem interpolationCost : Interp.CostStmt :=
  Interp.koetter_cost
theorem roots : Roots.RootsStmt :=
  Roots.roots_stmt
theorem search : Roots.SearchStmt :=
  Roots.search_stmt
theorem searchStable : Roots.SameStmt :=
  Roots.same_stmt
theorem searchCost : Roots.PinnedStmt :=
  Roots.pinned_stmt
theorem coordinates : Decode.CoordsStmt :=
  Decode.coords_eq
end Aggregate.Decoder
