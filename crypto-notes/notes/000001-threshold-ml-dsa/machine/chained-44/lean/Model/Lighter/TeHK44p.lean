import Model.Lighter.TeHChk
import Model.Lighter.TeThCert44p
import Model.Lighter.Rows44p
/-! Kernel checks of Θ and Θ₀ for one row. -/
namespace Lighter.TeH
set_option maxRecDepth 100000
theorem z44p : full row44p 16 524288 Q3 D3 tz44p 23 = true := by decide +kernel
theorem a44p : full row44p 64 131072 Q4 D4 th44p 37 = true := by decide +kernel
end Lighter.TeH
