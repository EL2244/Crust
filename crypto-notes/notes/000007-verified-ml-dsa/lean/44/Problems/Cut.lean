import Prob.AskAll
import Basic.Numbers
import Problems.Solve.Main
import Problems.Filter.Prod
set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace Problems
open Skel Problems Classical
noncomputable section

abbrev Ctilde := Fin 32 → Fin 256
def cutC (y : Y) : Ctilde := fun i => y ⟨i.val, by omega⟩
end
end Problems
