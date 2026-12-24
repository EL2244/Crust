import Model.Smooth.Budget
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 2000
namespace Sm.Convert
open Lean.Grind Std Sig Sm.Gauss
attribute [local instance] Semiring.natCast Ring.intCast

theorem convert_worst : (513 * (20480 + 21 * 655360 ^ 2) * 100) ^ 5 * 2 ^ 113 ≤ (2 * 17424 * sq (plain 13)) ^ 5 ∧
    okc (plain 13) = true ∧ 1301 * xc (plain 13) * 2 ^ 89 ≤ 2 ^ 300 := by decide +kernel

end Sm.Convert
