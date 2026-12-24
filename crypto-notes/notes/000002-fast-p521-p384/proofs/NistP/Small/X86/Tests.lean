import NistP.Small.X86.Machine
import Isa.Kernel.Eval
import NistP.Kernel.Ours
/-! # No test of memory -/
namespace NistP.Small.X86
open Isa Isa.Core Isa.X86
set_option maxRecDepth 100000
set_option Elab.async false
/-- A test with an operand in memory -/
def testsMemory (i : Instr) : Bool := i.mn == .s .test && i.ops.any (· matches .mem _)

/-- STATUS: no test reads memory, so the tests that `Cpu.aimed` lets pass load nothing from code. -/
theorem machine_tests : ∀ i ∈ machine.code, testsMemory i = false := fun i h =>
  Bool.eq_false_iff.2 fun q => by simpa [q] using List.all_eq_true.1 (show machine.code.all (!testsMemory ·) = true by decide +kernel) i h

end NistP.Small.X86
