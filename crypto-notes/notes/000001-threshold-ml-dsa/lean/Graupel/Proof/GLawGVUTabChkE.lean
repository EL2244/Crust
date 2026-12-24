import Graupel.Proof.GLawGVUTabData
import Graupel.Proof.GLawGVUTabDefs
namespace Mldsa.LawG.VU
set_option maxRecDepth 100000
theorem exp_ok : expChk 3869 7 1910 100 u4 = true := by decide +kernel
end Mldsa.LawG.VU
