import NistP.Small.X86.Faults
namespace NistP.Small.X86
open Isa Isa.Core Isa.X86

/-- A dropped instruction in the product, the scan, the folds and the difference on mulx. -/
#control mulx_faults : [swap (first "Lu_product384x" (·.mn == .s .adcx)) nop, swap (first "Lu_scan384x_group" (·.mn == .v .vpor)) nop,
      swap (first "Lu_scan384x_element" (·.mn == .s .adc)) nop, swap (first "Lu_folds384x" (·.mn == .s .adc)) nop, swap (first "Lu_minus384x" (·.mn == .s .sbb)) nop].all (!accepts · "mulx384" Dumps.mulx384) = true

end NistP.Small.X86
