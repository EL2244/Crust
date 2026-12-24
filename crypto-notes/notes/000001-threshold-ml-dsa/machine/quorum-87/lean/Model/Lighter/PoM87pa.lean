import Model.Lighter.PoCert87pa
import Model.Lighter.PoChk2
import Model.Lighter.Rows87p
/-! Moments. -/
set_option maxRecDepth 100000
namespace Lighter.Po
theorem pk87pa : momOk' row87p.p1 1981 1345 m87pa = true := by decide +kernel
end Lighter.Po
