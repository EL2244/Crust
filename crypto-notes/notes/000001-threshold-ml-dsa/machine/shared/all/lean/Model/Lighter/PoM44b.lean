import Model.Lighter.PoCert44b
import Model.Lighter.PoChk2
import Model.Lighter.Rows
/-! Moments. -/
set_option maxRecDepth 100000
namespace Lighter.Po
theorem pk44b : momOk' row44.p2 8889 2138 m44b = true := by decide +kernel
end Lighter.Po
