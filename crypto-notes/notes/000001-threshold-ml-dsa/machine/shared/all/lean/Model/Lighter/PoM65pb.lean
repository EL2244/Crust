import Model.Lighter.PoCert65pb
import Model.Lighter.PoChk2
import Model.Lighter.Rows
/-! Moments. -/
set_option maxRecDepth 100000
namespace Lighter.Po
theorem pk65pb : momOk' row65p.p2 6604 2069 m65pb = true := by decide +kernel
end Lighter.Po
