import MoulinHelped.Sealed.Keys.Algorithm.Proof
/-! # The theorems on the solvers for key runs under the sealed layer -/
namespace MoulinHelped.Sealed.Keys
theorem forger_is_algorithm : ForgerIsAlgorithm := Shape.algorithm
theorem light_forger_is_algorithm : LightForgerIsAlgorithm := Shape.light
theorem finders_are_algorithms : FindersAreAlgorithms := Shape.finders
theorem forger_in_bound : ForgerInBound := Shape.forgerIn
theorem finder_in_bound : FinderInBound := Shape.finderIn
end MoulinHelped.Sealed.Keys
