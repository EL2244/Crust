import NistP.Small.X86.Moves
import NistP.Kernel.Written
/-! # Control: a conditional move from memory is seen -/
namespace NistP.Small.X86
open Isa Isa.Core Isa.X86

/-- the first conditional move, given an operand in memory, is refused. -/
#control move_refused : (machine.code.find? (·.mn matches .s (.cmov _))).any (fun i => !movesFromMemory i && movesFromMemory { i with ops := [i.ops.head!, .mem default] }) = true

end NistP.Small.X86
