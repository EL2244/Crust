import Cost.Proof.Leak.Laws
import Cost.Proof.Leak.CodeLadder
import Cost.Proof.Leak.CodeAround
import Cost.Proof.Leak.CodeRest
/-! # The counted leak machine, with no hypothesis left -/
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 2000
namespace Cost.Leak
open Classical Common Flurry Finset Function

theorem start_code : StartCode := startCode cellsCode aroundCode restCode begunCode
theorem hint_code : HintCode := hintCode cellsCode aroundCode stepCode
theorem bridged : Bridged := bridged_of solver_law start_code hint_code
end Cost.Leak
