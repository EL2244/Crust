import NistP.Small.RoutineA64.Returns
import NistP.Small.A64.Only.MachineQ
/-! # The text with traps also where sp is written -/
namespace NistP.Small.A64
open Isa.Core Isa.X86
set_option maxRecDepth 100000

written compiled machineL : Program := only Routed.level machine
theorem machineL_eq : only Routed.level machine = machineL := by kernel_decide
program_tables machineL

end NistP.Small.A64
