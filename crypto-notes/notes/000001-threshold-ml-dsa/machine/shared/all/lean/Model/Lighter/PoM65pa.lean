import Model.Lighter.PoCert65pa
import Model.Lighter.PoChk2
import Model.Lighter.Rows
/-! Moments. -/
set_option maxRecDepth 100000
namespace Lighter.Po
theorem pk65pa : momOk' row65p.p1 2263 1368 m65pa = true := by decide +kernel
end Lighter.Po
