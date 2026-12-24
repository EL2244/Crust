import Model.Lighter.TeDef
import Model.Lighter.TeTailK
import Model.Lighter.RowsOk
import Model.Lighter.TeTE
import Model.Lighter.TeTK
/-! The tail of the noise. -/
namespace Lighter
theorem tail87 : row87.Tail Ku87 Kl87 := TeT.tail_of ok87 (by decide +kernel) TeT.chk87
end Lighter
