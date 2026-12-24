import NistP.Small.A64.Machine
import NistP.Small.Check.ReturnA64
import Isa.Forks
/-! # No conditional branch leads to the next instruction -/
namespace NistP.Small.A64
open Isa Isa.Core Isa.X86
set_option maxRecDepth 100000
set_option Elab.async false

/-- STATUS: each conditional branch of the machines has a target other than the instruction that follows, which `ways_eq` asks, with the code alone in memory, for the trace to fix its way. -/
theorem machine_forks : forks machine = true := by decide +kernel

/-- STATUS: the text has these instructions without effect in the model: bti at the five entries, paciasp, to which each entry leads at once, and autiasp before the return.  Routines follow, in which both are read as without effect too. -/
theorem nops : ((machine.code.take (authAt machine + 2)).zipIdx.filterMap fun e => if e.1.mn == .a .nop then some e.2 else none) = [0, 5, 10, 15, 20, 24, authAt machine] ∧ machine.labels.lookup "Lm_enter" = some 24 ∧
    [4, 9, 14, 19].all (fun i => ((machine.code[i]?.bind sem).map (·.next)) == some (.jump (.sym (.code 24)))) ∧ machine.code[authAt machine + 1]?.map (·.mn) = some (.a .ret) := by decide +kernel

end NistP.Small.A64
