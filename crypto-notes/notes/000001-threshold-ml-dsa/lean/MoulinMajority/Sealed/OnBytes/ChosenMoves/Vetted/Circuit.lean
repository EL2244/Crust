import MoulinMajority.Sealed.OnBytes.ChosenMoves.Vetted.CircuitProof
/-! # The theorems on the circuits behind the layer -/
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Making.Vetted
theorem forger_in_bound : ForgerInBound := forgerIn
theorem finder_in_bound : FinderInBound := finderIn
theorem solvers_in_bound : SolversInBound := solversIn
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Making.Vetted
