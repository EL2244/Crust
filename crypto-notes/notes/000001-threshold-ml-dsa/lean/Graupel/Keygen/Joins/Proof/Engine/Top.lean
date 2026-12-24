import Graupel.Keygen.Joins.Proof.Engine.Costs
import Graupel.Keygen.Joins.Proof.Engine.Forms
import Graupel.Keygen.Joins.Proof.Engine.Front
import Graupel.Keygen.Joins.Proof.Engine.IdealRun
import Graupel.Keygen.Joins.Proof.Engine.IdealStart
import Graupel.Keygen.Joins.Proof.Engine.Items
import Graupel.Keygen.Joins.Proof.Engine.Join
import Graupel.Keygen.Joins.Proof.Engine.Mac
import Graupel.Keygen.Joins.Proof.Engine.Mirrors
import Graupel.Keygen.Joins.Proof.Engine.Opens
import Graupel.Keygen.Joins.Proof.Engine.Spread
import Graupel.Keygen.Whole.Proof.Deals
import Graupel.Keygen.Whole.Proof.Facts
import Graupel.Keygen.Whole.Proof.Laws.All
import Graupel.Keygen.Whole.Proof.Same
import Graupel.Keygen.Whole.Proof.Tested
/-! # Key generation over the ideal engine before any later game: the claims, with no step left open -/
namespace Graupel.Keygen.Whole.Joins.Top
theorem toIdeal : ToIdeal := Runs.toIdeal_of Runs.front Runs.plants orders (Runs.macCheck orders) (Runs.formCheck orders) tested
  (Runs.itemCheck orders tested)
  facts opens (mirrors orders standsIn sameForms sameUploads deals) (idealRun orders) (idealStart valid spreads) chains all_laws valid
  all_tails tailMatrix
theorem costs : Costs := Joins.costs
end Graupel.Keygen.Whole.Joins.Top
