import Graupel.Proof.GLawGVUTabData
import Graupel.Proof.GLawGVUTabDefs
namespace Mldsa.LawG.VU
set_option maxRecDepth 200000
theorem herm_ok : hermChk 66280 10 33114 1000 ub = true := by decide +kernel
end Mldsa.LawG.VU
