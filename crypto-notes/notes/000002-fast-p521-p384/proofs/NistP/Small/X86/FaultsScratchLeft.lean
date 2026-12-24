import NistP.Small.X86.Faults
namespace NistP.Small.X86
open Isa Isa.Core Isa.X86


/-- A register that need not be kept is left with an address. -/
#control scratch_left : ([("ifma384", Dumps.ifma384), ("mulx384", Dumps.mulx384)].all fun x => !accepts (swap (first "Lu_leave512_out" (·.mn == .s .xor)) nop) x.1 x.2) = true

end NistP.Small.X86
