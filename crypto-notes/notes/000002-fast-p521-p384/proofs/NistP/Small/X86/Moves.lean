import NistP.Small.X86.Machine
import Isa.Kernel.Eval
import NistP.Kernel.Ours
/-! # No conditional move reads memory -/
namespace NistP.Small.X86
open Isa Isa.Core Isa.X86
set_option maxRecDepth 100000
set_option Elab.async false

/-- A conditional move with an operand in memory -/
def movesFromMemory (i : Instr) : Bool := i.mn matches .s (.cmov _) && i.ops.any (· matches .mem _)

/-- STATUS: no instruction of the machines is a conditional move from memory. -/
theorem machine_moves : ∀ i ∈ machine.code, movesFromMemory i = false := fun i h =>
  Bool.eq_false_iff.2 fun q => by simpa [q] using List.all_eq_true.1 (show machine.code.all (!movesFromMemory ·) = true by decide +kernel) i h

end NistP.Small.X86
