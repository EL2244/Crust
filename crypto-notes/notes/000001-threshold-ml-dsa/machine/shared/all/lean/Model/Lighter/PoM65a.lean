import Model.Lighter.PoCert65a
import Model.Lighter.PoChk2
import Model.Lighter.Rows
/-! Moments. -/
set_option maxRecDepth 100000
namespace Lighter.Po
theorem pk65a : momOk' row65.p1 1987 1344 m65a = true := by decide +kernel
end Lighter.Po
