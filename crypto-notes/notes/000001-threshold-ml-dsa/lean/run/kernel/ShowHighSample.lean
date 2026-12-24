import Aggregate.Kernel.Statement.Sample
import Disk
import KPassed
/-! The sample has a witness at the file 61.trw. -/

theorem shown : _root_.Aggregate.Kernel.Dump.PassesHighSample _root_.Disk.dump := _root_.Aggregate.Iop.Fidelity.Kernel.dumped
#print axioms shown
