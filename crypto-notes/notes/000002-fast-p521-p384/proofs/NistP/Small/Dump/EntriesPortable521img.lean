import NistP.Small.Dump.Tables
import NistP.Kernel.All
/-! # The residues are the entries of a comb of G -/
namespace NistP.Small.Dumps
set_option maxRecDepth 100000
set_option exponentiation.threshold 700

theorem entries_portable521_img : entriesOk P521 (portable521.consts.shape 1) residues_portable521_img = true := by kernel_decide

end NistP.Small.Dumps
