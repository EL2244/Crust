import Model.Lighter.PoCert87pb
import Model.Lighter.PoChk2
import Model.Lighter.Rows87p
/-! Moments. -/
set_option maxRecDepth 100000
namespace Lighter.Po
theorem pk87pb : momOk' row87p.p2 6907 2080 m87pb = true := by decide +kernel
end Lighter.Po
