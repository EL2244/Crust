import NistP.Small.X86.Faults
namespace NistP.Small.X86
open Isa Isa.Core Isa.X86

/-- A dropped instruction in STORE's mask, the setting of MXCSR, the clearing of registers and of the stack. -/
#control end_faults : [swap (first "Lu_load_sixteen" (·.mn == .v .vpand)) nop,
    swap (first "Lu_enter" (·.mn == .v .vldmxcsr)) nop,
    swap (at' "Lu_leave512" 4) nop,
    swap (at' "Lu_leave512_counted" 9) nop,
    swap (at' "Lu_leave512_stack" 1) nop].all (!accepts · "ifma384" Dumps.ifma384) = true

end NistP.Small.X86
