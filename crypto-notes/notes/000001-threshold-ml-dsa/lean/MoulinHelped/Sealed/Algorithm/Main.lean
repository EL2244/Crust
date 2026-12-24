import MoulinHelped.Sealed.Algorithm.Proof
/-! # The theorems on the solvers for the sealed layer -/
namespace MoulinHelped.Sealed
theorem forger_is_algorithm : ForgerIsAlgorithm := Shape.algorithm
theorem light_forger_is_algorithm : LightForgerIsAlgorithm := Shape.light
theorem solvers_are_algorithms : SolversAreAlgorithms := Shape.solvers
theorem forger_in_bound : ForgerInBound := Shape.forgerIn
theorem finder_in_bound : FinderInBound := Shape.finderIn
end MoulinHelped.Sealed
