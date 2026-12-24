import Aggregate.Kernel.Proof.Fast.Whole
import Aggregate.Kernel.Proof.Follows.BoolTop
import Aggregate.Kernel.Proof.Follows.Link
import Aggregate.Kernel.Proof.Follows.Opening
import Aggregate.Kernel.Proof.Follows.Rows
import Aggregate.Kernel.Proof.ScheduleEq
open Aggregate.Iop.Fidelity.Fast

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Aggregate.Iop.Fidelity.Kernel

variable {R : Type} [Add R] [Mul R] [Ck R]

theorem sim_parts {O : Ops R} {lb : R → Nat → R} {c : Pins.Cls} {e : Bool} :
    SimParts (All.parts O lb c e) (Fast.All.parts O lb c e) := by
  unfold All.parts Fast.All.parts
  simp only [eq_salt, sched_eq]
  exact ⟨sim_Rows_draw, fun _ => sim_Rows_r1, fun _ _ _ => sim_Link_verify, fun _ _ _ _ _ _ _ => sim_Rows_rows,
    fun _ _ => sim_Link_pushLinks, fun _ _ _ _ => sim_Link_linkEval, fun _ _ _ _ _ h => sim_BoolHalf_boolean h,
    fun _ _ _ _ _ => sim_Opening_verify⟩

end Aggregate.Iop.Fidelity.Kernel
