import MoulinHelped.Sealed.OnBytes.ChosenMoves.Algorithm.Proof
/-! # The theorems on the solvers for the sealed game of helped Moulin on bytes with key runs -/
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
theorem forgers_are_algorithms : ForgersAreAlgorithms := Shape.forgers
theorem finders_are_algorithms : FindersAreAlgorithms := Shape.finders
theorem solvers_are_algorithms : SolversAreAlgorithms := Shape.solvers
theorem forger_in_bound : ForgerInBound := Shape.forgerIn
theorem finder_in_bound : FinderInBound := Shape.finderIn
theorem solvers_in_bound : SolversInBound := Shape.solversIn
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
