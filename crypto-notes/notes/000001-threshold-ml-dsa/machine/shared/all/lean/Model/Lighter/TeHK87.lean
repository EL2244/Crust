import Model.Lighter.TeHChk
import Model.Lighter.TeThCert
import Model.Lighter.Rows
/-! Kernel checks of Θ and Θ₀ for one row. -/
namespace Lighter.TeH
set_option maxRecDepth 100000
theorem z87 : full row87 16 524288 Q3 D3 tz87 20 = true := by decide +kernel
theorem a87 : full row87 64 131072 Q4 D4 th87 36 = true := by decide +kernel
end Lighter.TeH
