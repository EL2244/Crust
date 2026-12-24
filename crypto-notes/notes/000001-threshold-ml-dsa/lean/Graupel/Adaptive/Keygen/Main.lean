import Graupel.Adaptive.Keygen.Proof.All
import Graupel.Adaptive.Keygen.Proof.Pads
/-! # Graupel with no dealer under adaptive corruption, over the ideal engine: the theorems -/
namespace Graupel.Adaptive.Keygen.Main
theorem split : Splits := splits
theorem one_party : OneParty := All.oneParty
theorem to_ideal : ToIdeal := All.toIdeal
theorem costs : Costs := Keygen.costs
theorem unforgeable : Unforgeable := All.unforgeable
theorem from_standard : FromStandard := All.fromStandard
theorem solvers : Solvers := All.solvers
theorem figures : Figures := Keygen.figures
theorem padded_costs : Pads.Costs := Pads.costs
theorem padded : Pads.Unforgeable := Pads.unforgeable
theorem padded_from_standard : Pads.FromStandard := Pads.fromStandard
end Graupel.Adaptive.Keygen.Main
