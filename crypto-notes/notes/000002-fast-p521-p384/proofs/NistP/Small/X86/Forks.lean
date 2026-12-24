import NistP.Small.X86.Machine
import Isa.Forks
import Isa.Kernel.Eval
import NistP.Kernel.Ours
/-! # No conditional branch leads to the next instruction -/
namespace NistP.Small.X86
open Isa Isa.Core Isa.X86
set_option maxRecDepth 100000
set_option Elab.async false

/-- STATUS: each conditional branch of the machines has a target other than the instruction that follows, so that the trace fixes its way (`ways_eq`). -/
theorem machine_forks : forks machine = true := by decide +kernel
end NistP.Small.X86
