import MoulinProg.StaticDef
/-! Calls, events and costs of the procedures. -/
namespace Threshold.JPf
open Threshold.Lang Threshold.Lang.Kit Threshold.JCode
theorem calls0 : Calls plainT (part 4 (plainL ++ allE) 0) := by unfold Calls; kernel_rfl
theorem calls1 : Calls plainT (part 4 (plainL ++ allE) 1) := by unfold Calls; kernel_rfl
theorem calls2 : Calls plainT (part 4 (plainL ++ allE) 2) := by unfold Calls; kernel_rfl
theorem calls3 : Calls plainT (part 4 (plainL ++ allE) 3) := by unfold Calls; kernel_rfl
theorem calms : plainL.all (calm ·.body) = true := by decide +kernel
theorem priced : plainL.all (fun p => (costHere costOf p.body).any (· ≤ costOf (key p.head.name))) = true := by decide +kernel
theorem tops : allE.all topOk = true := by decide +kernel
end Threshold.JPf
