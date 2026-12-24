import Graupel.Keygen.Whole.Proof.Corollaries
import Graupel.Keygen.Whole.Proof.Costs
import Graupel.Keygen.Whole.Proof.Deals
import Graupel.Keygen.Whole.Proof.Facts
import Graupel.Keygen.Whole.Proof.Figures
import Graupel.Keygen.Whole.Proof.Forms
import Graupel.Keygen.Whole.Proof.Front
import Graupel.Keygen.Whole.Proof.IdealRun
import Graupel.Keygen.Whole.Proof.IdealStart
import Graupel.Keygen.Whole.Proof.Items
import Graupel.Keygen.Whole.Proof.Laws.All
import Graupel.Keygen.Whole.Proof.Mac
import Graupel.Keygen.Whole.Proof.Mirrors
import Graupel.Keygen.Whole.Proof.Orders
import Graupel.Keygen.Whole.Proof.Plants
import Graupel.Keygen.Whole.Proof.Same
import Graupel.Keygen.Whole.Proof.Stores
import Graupel.Keygen.Whole.Proof.Tested
/-! # Graupel with no dealer, over the ideal engine: the theorems -/
namespace Graupel.Keygen.Whole.Main
theorem to_ideal : ToIdeal := Join.toIdeal_of front plants orders (macCheck orders) (formCheck orders) tested (itemCheck orders tested)
  facts (mirrors orders standsIn sameForms sameUploads deals) (idealRun orders) (idealStart valid) chains all_laws valid all_tails tailMatrix
theorem chooses : Chooses := fun P x m => ⟨fun k => ((valid P x m).1 k).trans (by norm_num), (valid P x m).2⟩
theorem costs : Costs := Whole.costs
theorem unforgeable : Unforgeable := Join.unforgeable_of to_ideal costs
theorem from_standard : FromStandard := Join.fromStandard_of to_ideal costs
theorem solvers : Solvers := Join.solvers_of costs
theorem stores : Stores :=
  stores_of orders (macCheck orders) (formCheck orders) tested (itemCheck orders tested) chains all_tails
theorem stores_some : StoresSome := storesSome_of stores
theorem figures : Figures := Whole.figures
end Graupel.Keygen.Whole.Main
