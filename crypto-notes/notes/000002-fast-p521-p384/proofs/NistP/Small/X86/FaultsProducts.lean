import NistP.Small.X86.Faults
namespace NistP.Small.X86
open Isa Isa.Core Isa.X86

/-- Dropped instructions in TWICE and in the products of eight, four and eight elements in one group, a branch on a check, and another word read for PACE. -/
#control paced_faults : ([accepts (swap (first "Lu_ifma384twice_loop" (·.mn == .v .vpsubq)) nop) "ifma384" Dumps.ifma384 [0] 10,
    accepts (swap (first "Lu_ifma384twice_loop" (·.mn == .v .vpblendmq)) nop) "ifma384" Dumps.ifma384 [0] 10,
    accepts (swap (first "Lu_ifma384product8" (·.mn == .v .vpmadd52huq)) nop) "ifma384" Dumps.ifma384 [2], accepts machine "ifma384" Dumps.ifma384 [0, 2],
    accepts (swap (first "Lu_check" (·.mn == .s .sbb) + 1) (at' "Lu_load_done" 0 - 1)) "mulx384" Dumps.mulx384,
    accepts (swap (at' "fastprun_mulx384" 2) (first "Lu_mulx384_next" (·.mn == .v .vmovq))) "mulx384" Dumps.mulx384].all (!·)) = true

end NistP.Small.X86
