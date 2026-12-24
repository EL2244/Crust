import Model.Lighter.TeDef
import Model.Lighter.TeTailK
import Model.Lighter.RowsOk
import Model.Lighter.TeTE
import Model.Lighter.TeTK
/-! The tail of the noise. -/
namespace Lighter
theorem tail65 : row65.Tail Ku65 Kl65 := TeT.tail_of ok65 (by decide +kernel) TeT.chk65
theorem tail65p : row65p.Tail Ku65p Kl65p := TeT.tail_of ok65p (by decide +kernel) TeT.chk65p
theorem tail87 : row87.Tail Ku87 Kl87 := TeT.tail_of ok87 (by decide +kernel) TeT.chk87
theorem tail44 : row44.Tail Ku44 Kl44 := TeT.tail_of ok44 (by decide +kernel) TeT.chk44
end Lighter
