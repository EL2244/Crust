import Model.Lighter.TeHChk
import Model.Lighter.TeThCert
import Model.Lighter.Rows
/-! Kernel checks of Θ and Θ₀ for one row. -/
namespace Lighter.TeH
set_option maxRecDepth 100000
theorem z65p : full row65p 16 524288 Q3 D3 tz65p 13 = true := by decide +kernel
theorem a65p : full row65p 64 131072 Q4 D4 th65p 27 = true := by decide +kernel
end Lighter.TeH
