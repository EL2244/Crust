import Aggregate.Kernel.Statement.Sample
import Disk
import KPassed
/-! The sample has a witness at the file 16.trw. -/

theorem shown : _root_.Aggregate.Kernel.Dump.PassesSample _root_.Disk.dump := _root_.Aggregate.Iop.Fidelity.Kernel.dumped
#print axioms shown
