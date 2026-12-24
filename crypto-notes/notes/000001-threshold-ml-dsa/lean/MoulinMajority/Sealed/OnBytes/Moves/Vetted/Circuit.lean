import MoulinMajority.Sealed.OnBytes.Moves.Vetted.CircuitProof
/-! # The theorems on the circuits behind the layer -/
namespace MoulinMajority.Sealed.OnBytes.Moves.Making.Vetted
theorem forger_in_bound : ForgerInBound := forgerIn
theorem finder_in_bound : FinderInBound := finderIn
theorem solvers_in_bound : SolversInBound := solversIn
end MoulinMajority.Sealed.OnBytes.Moves.Making.Vetted
