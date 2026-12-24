import Model.Lighter.Inst
import Model.Lighter.Rows
import Model.Lighter.Nums
import Model.Lighter.PaOk
/-! Plain facts on the rows and their constants. -/
namespace Lighter
theorem ok65 : row65.Ok := Pa.ok65
theorem fits65 : num65.Fits := by decide +kernel
theorem cuts65 : num65.Cuts := Pa.cuts_of (by decide +kernel)
theorem ok65p : row65p.Ok := Pa.ok65p
theorem fits65p : num65p.Fits := by decide +kernel
theorem cuts65p : num65p.Cuts := Pa.cuts_of (by decide +kernel)
theorem ok87 : row87.Ok := Pa.ok87
theorem fits87 : num87.Fits := by decide +kernel
theorem cuts87 : num87.Cuts := Pa.cuts_of (by decide +kernel)
theorem ok44 : row44.Ok := Pa.ok44
theorem fits44 : num44.Fits := by decide +kernel
theorem cuts44 : num44.Cuts := Pa.cuts_of (by decide +kernel)
end Lighter
