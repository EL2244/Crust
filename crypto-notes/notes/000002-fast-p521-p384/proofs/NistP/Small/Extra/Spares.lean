import NistP.Small.Extra.Spare
import NistP.Small.Dump.Data
import NistP.Kernel.For.Small
/-! # The spare claims of each dump -/
namespace NistP.Small.Extra
set_option maxRecDepth 100000
set_option exponentiation.threshold 700

/-- STATUS: the spare claims that fastp_extend writes over avx2384 are as a batch needs them. -/
theorem spare_avx2384 : spareOk P384 Dumps.avx2384 = true := by kernel_decide
/-- STATUS: the spare claims that fastp_extend writes over avx2521 are as a batch needs them. -/
theorem spare_avx2521 : spareOk P521 Dumps.avx2521 = true := by kernel_decide
/-- STATUS: the spare claims that fastp_extend writes over ifma128384 are as a batch needs them. -/
theorem spare_ifma128384 : spareOk P384 Dumps.ifma128384 = true := by kernel_decide
/-- STATUS: the spare claims that fastp_extend writes over ifma128521 are as a batch needs them. -/
theorem spare_ifma128521 : spareOk P521 Dumps.ifma128521 = true := by kernel_decide
/-- STATUS: the spare claims that fastp_extend writes over ifma384 are as a batch needs them. -/
theorem spare_ifma384 : spareOk P384 Dumps.ifma384 = true := by kernel_decide
/-- STATUS: the spare claims that fastp_extend writes over ifma521 are as a batch needs them. -/
theorem spare_ifma521 : spareOk P521 Dumps.ifma521 = true := by kernel_decide
/-- STATUS: the spare claims that fastp_extend writes over mulx384 are as a batch needs them. -/
theorem spare_mulx384 : spareOk P384 Dumps.mulx384 = true := by kernel_decide
/-- STATUS: the spare claims that fastp_extend writes over mulx521 are as a batch needs them. -/
theorem spare_mulx521 : spareOk P521 Dumps.mulx521 = true := by kernel_decide
/-- STATUS: the spare claims that fastp_extend writes over neon384 are as a batch needs them. -/
theorem spare_neon384 : spareOk P384 Dumps.neon384 = true := by kernel_decide
/-- STATUS: the spare claims that fastp_extend writes over neon521 are as a batch needs them. -/
theorem spare_neon521 : spareOk P521 Dumps.neon521 = true := by kernel_decide
/-- STATUS: the spare claims that fastp_extend writes over portable384 are as a batch needs them. -/
theorem spare_portable384 : spareOk P384 Dumps.portable384 = true := by kernel_decide
/-- STATUS: the spare claims that fastp_extend writes over portable521 are as a batch needs them. -/
theorem spare_portable521 : spareOk P521 Dumps.portable521 = true := by kernel_decide
/-- STATUS: the spare claims that fastp_extend writes over sve384 are as a batch needs them. -/
theorem spare_sve384 : spareOk P384 Dumps.sve384 = true := by kernel_decide
/-- STATUS: the spare claims that fastp_extend writes over sve521 are as a batch needs them. -/
theorem spare_sve521 : spareOk P521 Dumps.sve521 = true := by kernel_decide
/-- STATUS: the spare claims that fastp_extend writes over words384 are as a batch needs them. -/
theorem spare_words384 : spareOk P384 Dumps.words384 = true := by kernel_decide

def flipped (D : Dump) (i : ℕ) : Dump := { D with more := D.more.map fun x => (x.1, x.2.modify (spareAt + i - x.1) fun w => if x.1 ≤ spareAt then w ^^^ 1 else w) }
/-- One bit changed in a point, s, h or a gap is refused. -/
theorem faults : [12, 18, 30, 49, 62, 68, 74, 80, 399].all (fun i => !spareOk P384 (flipped Dumps.mulx384 i)) = true := by kernel_decide

end NistP.Small.Extra
