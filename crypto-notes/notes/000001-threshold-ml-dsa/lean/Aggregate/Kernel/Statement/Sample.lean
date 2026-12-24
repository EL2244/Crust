import Aggregate.High.Statement.Shown
import Aggregate.Honest.Statement.Shown
import Aggregate.Kernel.Statement.Dump
import Aggregate.RingForm.Statement.Sample
import Aggregate.Unregistered.Statement.Shown
/-! # The witnesses on the samples, at the lists of a dump

The scripts run/aggregate-sample*.sh prove these claims at the files of the build. -/

namespace Aggregate.Kernel.Dump
variable (d : Dump)

/-- The sample of each form has a witness at the list of its system: module digest, ring digest, near category 3, and unregistered keys on each table
with the sample's commitment. -/
def PassesSample : Prop := Honest.Kernel.Shown (d.list 16)
@[inherit_doc PassesSample] def PassesRingSample : Prop := RingForm.Sample.Shown (d.list 17)
@[inherit_doc PassesSample] def PassesHighSample : Prop := High.Sample.Shown (d.list 61)
@[inherit_doc PassesSample] def PassesUnregisteredSample : Prop := Unregistered.Sample.Shown (d.list 109)

end Aggregate.Kernel.Dump
