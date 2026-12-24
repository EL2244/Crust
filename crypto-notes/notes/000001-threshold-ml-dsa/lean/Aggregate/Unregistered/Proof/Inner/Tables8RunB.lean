import Aggregate.Unregistered.Proof.Inner.PinWide
import Aggregate.Unregistered.Statement.Inner.Tables8

set_option Elab.async false
set_option maxRecDepth 100000

namespace Aggregate.Iop.Inner.Any.Pin

open Aggregate.Iop.Inner.Tables

theorem rest8_5095 : allFrom packed8.rest 2 5095 = true := by decide +kernel
theorem rest8_5099 : allFrom packed8.rest 2 5099 = true := by decide +kernel
theorem rest8_5103 : allFrom packed8.rest 2 5103 = true := by decide +kernel
theorem rest8_5107 : allFrom packed8.rest 2 5107 = true := by decide +kernel
theorem rest8_5111 : allFrom packed8.rest 2 5111 = true := by decide +kernel
theorem rest8_5115 : allFrom packed8.rest 2 5115 = true := by decide +kernel
theorem rest8_5119 : allFrom packed8.rest 2 5119 = true := by decide +kernel
theorem rest8_5123 : allFrom packed8.rest 2 5123 = true := by decide +kernel
theorem rest8_5127 : allFrom packed8.rest 2 5127 = true := by decide +kernel
theorem rest8_5131 : allFrom packed8.rest 2 5131 = true := by decide +kernel
theorem rest8_5135 : allFrom packed8.rest 2 5135 = true := by decide +kernel
theorem rest8_5139 : allFrom packed8.rest 7 5139 = true := by decide +kernel
theorem rest8_5267 : allFrom packed8.rest 5 5267 = true := by decide +kernel
theorem rest8_5299 : allFrom packed8.rest 4 5299 = true := by decide +kernel
theorem rest8_5315 : allFrom packed8.rest 4 5315 = true := by decide +kernel
theorem rest8_5331 : allFrom packed8.rest 4 5331 = true := by decide +kernel
theorem rest8_5347 : allFrom packed8.rest 4 5347 = true := by decide +kernel

theorem rest8_partB : UpTo packed8.rest 5095 5363 :=
  (((((((((((((((((UpTo.start _ 5095).more
    rest8_5095).more
    rest8_5099).more
    rest8_5103).more
    rest8_5107).more
    rest8_5111).more
    rest8_5115).more
    rest8_5119).more
    rest8_5123).more
    rest8_5127).more
    rest8_5131).more
    rest8_5135).more
    rest8_5139).more
    rest8_5267).more
    rest8_5299).more
    rest8_5315).more
    rest8_5331).more
    rest8_5347

end Aggregate.Iop.Inner.Any.Pin
