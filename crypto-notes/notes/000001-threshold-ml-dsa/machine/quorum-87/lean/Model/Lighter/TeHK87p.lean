import Model.Lighter.TeHChk
import Model.Lighter.TeThCert87p
import Model.Lighter.Rows87p
/-! Kernel checks of Θ and Θ₀ for one row. -/
namespace Lighter.TeH
set_option maxRecDepth 100000
theorem z87p : full row87p 16 524288 Q3 D3 tz87p 20 = true := by decide +kernel
theorem a87p : full row87p 64 131072 Q4 D4 th87p 36 = true := by decide +kernel
end Lighter.TeH
