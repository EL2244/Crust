import Model.Lighter.PoCert65b
import Model.Lighter.PoChk2
import Model.Lighter.Rows
/-! Moments. -/
set_option maxRecDepth 100000
namespace Lighter.Po
theorem pk65b : momOk' row65.p2 5624 2031 m65b = true := by decide +kernel
end Lighter.Po
