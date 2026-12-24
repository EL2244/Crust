import Aggregate.Circuit.Statement.Fidelity.Parameters
import Aggregate.Kernel.Proof.FrobeniusDefs

namespace Aggregate.Iop.Fidelity.Kernel

def sched (c : Pins.Cls) : Opening.Sched := { c.sched with basis := fcantor, unfrob := funfrob }

end Aggregate.Iop.Fidelity.Kernel
