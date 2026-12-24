import Aggregate.Unregistered.Proof.Inner.PinWide
import Aggregate.Unregistered.Statement.Inner.Tables6

set_option Elab.async false
set_option maxRecDepth 100000

namespace Aggregate.Iop.Inner.Any.Pin

open Aggregate.Iop.Inner.Tables

theorem rest6_4097 : allFrom packed6.rest 7 4097 = true := by decide +kernel
theorem rest6_4225 : allFrom packed6.rest 7 4225 = true := by decide +kernel
theorem rest6_4353 : allFrom packed6.rest 7 4353 = true := by decide +kernel
theorem rest6_4481 : allFrom packed6.rest 7 4481 = true := by decide +kernel
theorem rest6_4609 : allFrom packed6.rest 2 4609 = true := by decide +kernel
theorem rest6_4613 : allFrom packed6.rest 0 4613 = true := by decide +kernel
theorem rest6_4614 : allFrom packed6.rest 0 4614 = true := by decide +kernel
theorem rest6_4615 : allFrom packed6.rest 7 4615 = true := by decide +kernel
theorem rest6_4743 : allFrom packed6.rest 6 4743 = true := by decide +kernel
theorem rest6_4807 : allFrom packed6.rest 7 4807 = true := by decide +kernel
theorem rest6_4935 : allFrom packed6.rest 6 4935 = true := by decide +kernel
theorem rest6_4999 : allFrom packed6.rest 4 4999 = true := by decide +kernel
theorem rest6_5015 : allFrom packed6.rest 4 5015 = true := by decide +kernel
theorem rest6_5031 : allFrom packed6.rest 2 5031 = true := by decide +kernel
theorem rest6_5035 : allFrom packed6.rest 2 5035 = true := by decide +kernel
theorem rest6_5039 : allFrom packed6.rest 2 5039 = true := by decide +kernel

theorem rest6_partA : UpTo packed6.rest 4097 5043 :=
  ((((((((((((((((UpTo.start _ 4097).more
    rest6_4097).more
    rest6_4225).more
    rest6_4353).more
    rest6_4481).more
    rest6_4609).more
    rest6_4613).more
    rest6_4614).more
    rest6_4615).more
    rest6_4743).more
    rest6_4807).more
    rest6_4935).more
    rest6_4999).more
    rest6_5015).more
    rest6_5031).more
    rest6_5035).more
    rest6_5039

end Aggregate.Iop.Inner.Any.Pin
