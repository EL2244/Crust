import Graupel.Adaptive.Keygen.Proof.Many.Figures
import Graupel.Adaptive.Keygen.Proof.Many.Join
/-! # Many key generations on the lattice engine under adaptive corruption: the theorems -/
namespace Graupel.Adaptive.Keygen.Runs
theorem split : Many.Splits := Many.splits
theorem unforgeable : Many.OnNetwork Net.plain := Many.plain
theorem from_standard : Many.FromStandard := Many.fromStandard
theorem costs : Many.Costs := Many.costs
theorem figures : Many.Figures := Many.figures
end Graupel.Adaptive.Keygen.Runs
