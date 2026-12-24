import MoulinMajority.Sealed.Keys.RealKem.Algorithm.Proof
/-! # The theorems on the solvers for key runs with a KEM that all can run -/
namespace MoulinMajority.Sealed.Keys.RealKem
theorem forgers_are_algorithms : ForgersAreAlgorithms := Shape.forgers
theorem finders_are_algorithms : FindersAreAlgorithms := Shape.finders
theorem solvers_are_algorithms : SolversAreAlgorithms := Shape.solvers
theorem forger_in_bound : ForgerInBound := Shape.forgerIn
theorem finder_in_bound : FinderInBound := Shape.finderIn
theorem solvers_in_bound : SolversInBound := Shape.solversIn
end MoulinMajority.Sealed.Keys.RealKem
