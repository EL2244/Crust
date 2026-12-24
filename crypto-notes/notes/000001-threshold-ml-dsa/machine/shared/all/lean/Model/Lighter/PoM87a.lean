import Model.Lighter.PoCert87a
import Model.Lighter.PoChk2
import Model.Lighter.Rows
/-! Moments. -/
set_option maxRecDepth 100000
namespace Lighter.Po
theorem pk87a : momOk' row87.p1 1760 1323 m87a = true := by decide +kernel
end Lighter.Po
