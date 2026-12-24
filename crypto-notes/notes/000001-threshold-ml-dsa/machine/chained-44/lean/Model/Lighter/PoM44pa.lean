import Model.Lighter.PoCert44pa
import Model.Lighter.PoChk2
import Model.Lighter.Rows44p
/-! Moments. -/
set_option maxRecDepth 100000
namespace Lighter.Po
theorem pk44pa : momOk' row44p.p1 5663 1533 m44pa = true := by decide +kernel
end Lighter.Po
