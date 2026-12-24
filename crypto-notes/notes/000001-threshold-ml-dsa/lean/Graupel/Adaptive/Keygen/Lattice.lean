import Graupel.Adaptive.Keygen.Proof.Net.Figures
import Graupel.Adaptive.Keygen.Proof.Net.Join
import Graupel.Adaptive.Keygen.Proof.Net.Pads
import Graupel.Adaptive.Keygen.Proof.Net.Splits
/-! # Graupel with no dealer under adaptive corruption, on the lattice engine: the theorems -/
namespace Graupel.Adaptive.Keygen.Lattice
theorem split : Net.Splits := Net.splits
theorem unforgeable : Net.OnNetwork Net.plain := Net.plain_of Net.splits
theorem from_standard : Net.FromStandard := Net.fromStandard_of Net.splits
theorem costs : Net.Costs := Net.costs
theorem padded_costs : Net.Padded.Costs := Net.Padded.costs
theorem figures : Net.Figures := Net.figures
end Graupel.Adaptive.Keygen.Lattice
