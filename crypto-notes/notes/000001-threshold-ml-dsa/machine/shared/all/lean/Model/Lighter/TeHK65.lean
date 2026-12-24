import Model.Lighter.TeHChk
import Model.Lighter.TeThCert
import Model.Lighter.Rows
/-! Kernel checks of Θ and Θ₀ for one row. -/
namespace Lighter.TeH
set_option maxRecDepth 100000
theorem z65 : full row65 16 524288 Q3 D3 tz65 13 = true := by decide +kernel
theorem a65 : full row65 64 131072 Q4 D4 th65 27 = true := by decide +kernel
end Lighter.TeH
