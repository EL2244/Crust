import NistP.Small.X86.Faults
namespace NistP.Small.X86
open Isa Isa.Core Isa.X86

/-- Dropped instructions in the loops and chords for eight elements, and in a chord for four; two values of PACE in one group for the unit that takes it. -/
#control wide_faults : ([accepts (swap (first "Lu_ifma384twice8_loop" (·.mn == .v .vpsubq)) nop) "ifma384" Dumps.ifma384 [2] 10,
    accepts (swap (first "Lu_ifma384twice8_loop" (·.mn == .v .vpmadd52luq)) nop) "ifma384" Dumps.ifma384 [2] 10,
    accepts (swap (first "Lu_ifma384step8_loop" (·.mn == .v .vpsubq)) nop) "ifma384" Dumps.ifma384 [2] 1,
    accepts (swap (first "Lu_ifma384step8_loop" (·.mn == .v .vpmadd52huq)) nop) "ifma384" Dumps.ifma384 [2] 1,
    accepts (swap (first "Lu_ifma384chord8_dx_both" (·.mn == .v .vpaddq)) nop) "ifma384" Dumps.ifma384 [2],
    accepts (swap (first "Lu_ifma384chord4_dx_both" (·.mn == .v .vpaddq)) nop) "ifma384" Dumps.ifma384,
    accepts (swap (first "Lu_ifma384chord4_r13_both" (·.mn == .v .vpsubq)) nop) "ifma384" Dumps.ifma384, accepts machine "ifma384" Dumps.ifma384 [16, 17] 2].all (!·)) = true

end NistP.Small.X86
