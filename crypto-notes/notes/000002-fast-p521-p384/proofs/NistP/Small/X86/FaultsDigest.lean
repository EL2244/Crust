import NistP.Small.X86.Faults
namespace NistP.Small.X86
open Isa Isa.Core Isa.X86


/-- The run for a digest is refused if the status does not overwrite the last byte read, or if its branch depends on the data. -/
#control digest_faults : [swap (at' "Lu_leave128" 0) nop, swap (first "Lu_load_byte" (·.mn == .s .dec)) (first "Lu_load_byte" (·.mn == .s .and))].all
    (fun p => !(unitsFor p "mulx384" [digestRun Dumps.mulx384 33]).any fun d => digestOk p (field "mulx384") mulx384_le d Dumps.mulx384 ([0], 33)) = true

end NistP.Small.X86
