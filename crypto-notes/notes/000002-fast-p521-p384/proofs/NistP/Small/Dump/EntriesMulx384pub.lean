import NistP.Small.Dump.Tables
import NistP.Kernel.All
/-! # The residues are the entries of a comb of G -/
namespace NistP.Small.Dumps
set_option maxRecDepth 100000
set_option exponentiation.threshold 700

theorem entries_mulx384_pub : entriesOk P384 (mulx384.consts.shape 0) residues_mulx384_pub = true := by kernel_decide

end NistP.Small.Dumps
