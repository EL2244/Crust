import Graupel.Adaptive.Keygen.Proof.Costs
import Graupel.Adaptive.Keygen.Proof.Facts
import Graupel.Adaptive.Keygen.Proof.Figures
import Graupel.Adaptive.Keygen.Proof.Forms
import Graupel.Adaptive.Keygen.Proof.Front
import Graupel.Adaptive.Keygen.Proof.IdealRun
import Graupel.Adaptive.Keygen.Proof.IdealStart
import Graupel.Adaptive.Keygen.Proof.Items
import Graupel.Adaptive.Keygen.Proof.Join
import Graupel.Adaptive.Keygen.Proof.Mac
import Graupel.Adaptive.Keygen.Proof.Mirrors
import Graupel.Adaptive.Keygen.Proof.Orders
import Graupel.Adaptive.Keygen.Proof.Plants
import Graupel.Adaptive.Keygen.Proof.Reseeds
import Graupel.Adaptive.Keygen.Proof.Splits
import Graupel.Adaptive.Keygen.Proof.Tested
import Graupel.Keygen.Whole.Proof.Laws.All
/-! # Key generation under adaptive corruption over the ideal engine: all steps together -/
namespace Graupel.Adaptive.Keygen.All
open Graupel.Keygen.Whole (chains all_laws valid all_tails tailMatrix)
theorem oneParty : OneParty := Join.oneParty_of front plants orders (macCheck orders) (formCheck orders) tested
  (itemCheck orders tested) facts (mirrors orders) (idealRun orders) (idealStart valid) reseeds chains all_laws valid all_tails tailMatrix
theorem toIdeal : ToIdeal := Join.toIdeal_of splits oneParty guessCalls
theorem unforgeable : Unforgeable := Join.unforgeable_of toIdeal costs
theorem fromStandard : FromStandard := Join.fromStandard_of toIdeal costs
theorem solvers : Solvers := solvers_of costs
end Graupel.Adaptive.Keygen.All
