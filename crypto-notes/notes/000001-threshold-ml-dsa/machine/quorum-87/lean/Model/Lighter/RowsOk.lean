import Model.Lighter.Inst
import Model.Lighter.Rows
import Model.Lighter.Nums
import Model.Lighter.PaOk
/-! Plain facts on the rows and their constants. -/
namespace Lighter
theorem ok87 : row87.Ok := Pa.ok87
theorem fits87 : num87.Fits := by decide +kernel
theorem cuts87 : num87.Cuts := Pa.cuts_of (by decide +kernel)
end Lighter
