import Model.AW.Top
import Model.AW.Eager
import Model.AW.En
import Model.AW.Rows
import Model.AW.One
import Model.AW.Four
import Model.AW.Bud
import Model.AW.Off
import Model.PF2.Main
namespace E2E.AW
open PF2

theorem hopW : StmtW := hopW_of eager en hit stL1 stL4
theorem hopWN : StmtWN := fun N X E n A qH qM h => hopW N _ E n (finishN X E) A qH qM fun _ _ _ _ => off_of (finishN_asks h ..).1
end E2E.AW
