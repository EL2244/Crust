import Model.Lighter.TeHChk
import Model.Lighter.TeThCert
import Model.Lighter.Rows
/-! Kernel checks of Θ and Θ₀ for one row. -/
namespace Lighter.TeH
set_option maxRecDepth 100000
theorem z44 : full row44 16 524288 Q3 D3 tz44 23 = true := by decide +kernel
theorem a44 : full row44 64 131072 Q4 D4 th44 37 = true := by decide +kernel
end Lighter.TeH
