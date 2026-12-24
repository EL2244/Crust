import NistP.Small.A64.Entered
import NistP.Kernel.Written
/-! # Control: other entries are refused -/
namespace NistP.Small.A64
open Isa Isa.Core Isa.X86

/-- A call in place of the jump, a copy of x30, and an entry elsewhere -/
#control entries_refused : [{ machine with code := machine.code.modify 4 ({ · with mn := .a .bl }) }, { machine with code := machine.code.set 2 { mn := .a (.logic .orr false false true 12 31 (.reg 30 .lsl 0)), ops := [] } },
    { machine with labels := ("Lm_run_sve384", 25) :: machine.labels }].any entered = false

/-- A lower stack pointer at the calls of routines -/
#control footing_refused : footed { machine with code := machine.code.map fun i => if i.mn == .a (.addsub true false true 32 29 (.imm 624)) then { i with mn := .a (.addsub true false true 32 29 (.imm 640)) } else i } (authAt machine) = false

end NistP.Small.A64
