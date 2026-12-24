import Aggregate.Unregistered.Proof.Inner.PinWide
import Aggregate.Unregistered.Statement.Inner.Tables6

set_option Elab.async false
set_option maxRecDepth 100000

namespace Aggregate.Iop.Inner.Any.Pin

open Aggregate.Iop.Inner.Tables

theorem rest6_5043 : allFrom packed6.rest 2 5043 = true := by decide +kernel
theorem rest6_5047 : allFrom packed6.rest 2 5047 = true := by decide +kernel
theorem rest6_5051 : allFrom packed6.rest 2 5051 = true := by decide +kernel
theorem rest6_5055 : allFrom packed6.rest 2 5055 = true := by decide +kernel
theorem rest6_5059 : allFrom packed6.rest 2 5059 = true := by decide +kernel
theorem rest6_5063 : allFrom packed6.rest 2 5063 = true := by decide +kernel
theorem rest6_5067 : allFrom packed6.rest 2 5067 = true := by decide +kernel
theorem rest6_5071 : allFrom packed6.rest 2 5071 = true := by decide +kernel
theorem rest6_5075 : allFrom packed6.rest 2 5075 = true := by decide +kernel
theorem rest6_5079 : allFrom packed6.rest 2 5079 = true := by decide +kernel
theorem rest6_5083 : allFrom packed6.rest 7 5083 = true := by decide +kernel
theorem rest6_5211 : allFrom packed6.rest 5 5211 = true := by decide +kernel
theorem rest6_5243 : allFrom packed6.rest 5 5243 = true := by decide +kernel
theorem rest6_5275 : allFrom packed6.rest 4 5275 = true := by decide +kernel
theorem rest6_5291 : allFrom packed6.rest 4 5291 = true := by decide +kernel
theorem rest6_5307 : allFrom packed6.rest 4 5307 = true := by decide +kernel
theorem rest6_5323 : allFrom packed6.rest 5 5323 = true := by decide +kernel

theorem rest6_partB : UpTo packed6.rest 5043 5355 :=
  (((((((((((((((((UpTo.start _ 5043).more
    rest6_5043).more
    rest6_5047).more
    rest6_5051).more
    rest6_5055).more
    rest6_5059).more
    rest6_5063).more
    rest6_5067).more
    rest6_5071).more
    rest6_5075).more
    rest6_5079).more
    rest6_5083).more
    rest6_5211).more
    rest6_5243).more
    rest6_5275).more
    rest6_5291).more
    rest6_5307).more
    rest6_5323

end Aggregate.Iop.Inner.Any.Pin
