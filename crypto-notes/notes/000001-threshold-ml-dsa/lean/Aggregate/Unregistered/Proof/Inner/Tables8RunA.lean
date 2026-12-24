import Aggregate.Unregistered.Proof.Inner.PinWide
import Aggregate.Unregistered.Statement.Inner.Tables8

set_option Elab.async false
set_option maxRecDepth 100000

namespace Aggregate.Iop.Inner.Any.Pin

open Aggregate.Iop.Inner.Tables

theorem rest8_4097 : allFrom packed8.rest 7 4097 = true := by decide +kernel
theorem rest8_4225 : allFrom packed8.rest 7 4225 = true := by decide +kernel
theorem rest8_4353 : allFrom packed8.rest 7 4353 = true := by decide +kernel
theorem rest8_4481 : allFrom packed8.rest 7 4481 = true := by decide +kernel
theorem rest8_4609 : allFrom packed8.rest 5 4609 = true := by decide +kernel
theorem rest8_4641 : allFrom packed8.rest 4 4641 = true := by decide +kernel
theorem rest8_4657 : allFrom packed8.rest 2 4657 = true := by decide +kernel
theorem rest8_4661 : allFrom packed8.rest 0 4661 = true := by decide +kernel
theorem rest8_4662 : allFrom packed8.rest 0 4662 = true := by decide +kernel
theorem rest8_4663 : allFrom packed8.rest 7 4663 = true := by decide +kernel
theorem rest8_4791 : allFrom packed8.rest 6 4791 = true := by decide +kernel
theorem rest8_4855 : allFrom packed8.rest 6 4855 = true := by decide +kernel
theorem rest8_4919 : allFrom packed8.rest 7 4919 = true := by decide +kernel
theorem rest8_5047 : allFrom packed8.rest 5 5047 = true := by decide +kernel
theorem rest8_5079 : allFrom packed8.rest 3 5079 = true := by decide +kernel
theorem rest8_5087 : allFrom packed8.rest 2 5087 = true := by decide +kernel
theorem rest8_5091 : allFrom packed8.rest 2 5091 = true := by decide +kernel

theorem rest8_partA : UpTo packed8.rest 4097 5095 :=
  (((((((((((((((((UpTo.start _ 4097).more
    rest8_4097).more
    rest8_4225).more
    rest8_4353).more
    rest8_4481).more
    rest8_4609).more
    rest8_4641).more
    rest8_4657).more
    rest8_4661).more
    rest8_4662).more
    rest8_4663).more
    rest8_4791).more
    rest8_4855).more
    rest8_4919).more
    rest8_5047).more
    rest8_5079).more
    rest8_5087).more
    rest8_5091

end Aggregate.Iop.Inner.Any.Pin
