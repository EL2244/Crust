import NistP.Small.Dump.Tables
import NistP.Kernel.All
/-! # The residues are the entries of a comb of G -/
namespace NistP.Small.Dumps
set_option maxRecDepth 100000
set_option exponentiation.threshold 700

theorem entries_avx2521_pub : entriesOk P521 (avx2521.consts.shape 0) residues_avx2521_pub = true := by kernel_decide

end NistP.Small.Dumps
