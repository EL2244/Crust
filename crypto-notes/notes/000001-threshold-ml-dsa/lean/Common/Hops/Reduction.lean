import Common.Hops.Proof.Reduction
/-! # Reductions as quantum algorithms: the theorems -/
namespace Common.Hop
theorem reduces : Reduces := reduces_layer
theorem widens : Widens := Widen.widens
theorem usually : Usually := Widen.usually
end Common.Hop
