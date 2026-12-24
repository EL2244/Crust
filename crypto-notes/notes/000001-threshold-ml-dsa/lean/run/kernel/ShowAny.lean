import Aggregate.Kernel.Statement.Lists
import Disk
import KPassed
/-! The premises on lists hold at the files for unregistered keys. -/

theorem shown : _root_.Aggregate.Kernel.Dump.PassesUnregistered _root_.Disk.dump := _root_.Aggregate.Iop.Fidelity.Kernel.dumped
#print axioms shown
