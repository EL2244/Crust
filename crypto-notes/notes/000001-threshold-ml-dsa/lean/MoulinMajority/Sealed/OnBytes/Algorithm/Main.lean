import MoulinMajority.Sealed.OnBytes.Algorithm.Proof
import MoulinMajority.Sealed.OnBytes.Tables.Atoms
/-! # The theorems on the solvers for the sealed game on bytes -/
namespace MoulinMajority.Sealed.OnBytes
theorem forger_is_algorithm : ForgerIsAlgorithm := Shape.algorithm
theorem light_forger_is_algorithm : LightForgerIsAlgorithm := Shape.light
theorem solvers_are_algorithms : SolversAreAlgorithms := Shape.solvers
theorem forger_in_bound : ForgerInBound := Shape.forgerIn
theorem finder_in_bound : FinderInBound := Shape.finderIn
theorem inputs_apart : InputsApart := oneToOne
end MoulinMajority.Sealed.OnBytes
