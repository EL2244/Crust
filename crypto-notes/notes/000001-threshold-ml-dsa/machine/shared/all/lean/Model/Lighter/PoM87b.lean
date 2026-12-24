import Model.Lighter.PoCert87b
import Model.Lighter.PoChk2
import Model.Lighter.Rows
/-! Moments. -/
set_option maxRecDepth 100000
namespace Lighter.Po
theorem pk87b : momOk' row87.p2 6609 2069 m87b = true := by decide +kernel
end Lighter.Po
