import Graupel.Adaptive.Keygen.Joined
import Graupel.Adaptive.Keygen.Proof.Whole.Houses
import Graupel.Adaptive.Keygen.Proof.Whole.HousesJoin
/-! # Many committees on real messages with keys from a KEM, under adaptive corruption: the theorems -/
namespace Graupel.Adaptive.Keygen.Hosts
theorem split : Houses.Splits := Houses.splits
theorem costs : Houses.Costs := Houses.costs
theorem unforgeable : Houses.Holds Net.plain := Houses.holds_of split Joined.unforgeable
theorem from_standard : Houses.FromStandard := Houses.fromStandard_of split Joined.from_standard
end Graupel.Adaptive.Keygen.Hosts
