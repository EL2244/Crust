import Model.Lighter.PoCert44pb
import Model.Lighter.PoChk2
import Model.Lighter.Rows44p
/-! Moments. -/
set_option maxRecDepth 100000
namespace Lighter.Po
theorem pk44pb : momOk' row44p.p2 10420 2176 m44pb = true := by decide +kernel
end Lighter.Po
