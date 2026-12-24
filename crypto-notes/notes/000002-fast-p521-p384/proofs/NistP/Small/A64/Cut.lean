import NistP.Small.A64.Machine
import NistP.Small.Check.ReturnA64
import NistP.Small.A64.Only.MachineQ
import NistP.Small.A64.Only.BaseQ
import NistP.Small.A64.Only.MachineC
import NistP.Small.A64.Only.BaseC
/-! # The programs without nop, and with a trap at autiasp -/
namespace NistP.Small.A64
open Isa.Core Isa.X86
set_option maxRecDepth 100000

theorem machineCQ : only quiet machineC = machineQ := by kernel_decide
theorem baseCQ : only quiet baseC = baseQ := by kernel_decide
theorem baseQ_plain : only plain machineQ = baseQ := by kernel_decide
theorem baseC_plain : only plain machineC = baseC := by kernel_decide
theorem auth_base : authAt base = authAt machine := by kernel_decide

end NistP.Small.A64
