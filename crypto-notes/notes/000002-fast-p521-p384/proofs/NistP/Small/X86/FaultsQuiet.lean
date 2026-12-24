import NistP.Small.X86.Faults
namespace NistP.Small.X86
open Isa Isa.Core Isa.X86

/-- A branch on the data, and bytes in one place -/
#control quiet_faults : (quiet (swap (first "Lu_load_byte" (·.mn == .s .dec)) (first "Lu_load_byte" (·.mn == .s .and))) || quiet (swap (first "Lu_load_sixteen" (·.mn == .s .add)) nop)) = false

end NistP.Small.X86
