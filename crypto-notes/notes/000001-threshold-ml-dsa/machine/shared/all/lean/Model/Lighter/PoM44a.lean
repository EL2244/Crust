import Model.Lighter.PoCert44a
import Model.Lighter.PoChk2
import Model.Lighter.Rows
/-! Moments. -/
set_option maxRecDepth 100000
namespace Lighter.Po
theorem pk44a : momOk' row44.p1 5227 1516 m44a = true := by decide +kernel
end Lighter.Po
