import NistP.Small.X86.Faults
namespace NistP.Small.X86
open Isa Isa.Core Isa.X86

/-- A dropped instruction in the product, the sum, STEP, the scan, DIGITS and CHECK. -/
#control unit_faults : [swap (first "Lu_ifma384product4" (·.mn == .v .vpsllq)) nop,
    swap (first "Lu_ifma384sum4_block" (·.mn == .v .vpsrlq)) nop,
    swap (first "Lu_ifma384step_loop" (·.mn == .v .vpsubq)) nop,
    swap (first "Lu_ifma384scan4_group" (·.mn == .v .vpsubq)) nop,
    swap (first "Lu_digits_tooth" (·.mn == .s .xor)) nop,
    swap (first "Lu_check" (·.mn == .s .sbb)) nop].all (!accepts · "ifma384" Dumps.ifma384) = true

end NistP.Small.X86
