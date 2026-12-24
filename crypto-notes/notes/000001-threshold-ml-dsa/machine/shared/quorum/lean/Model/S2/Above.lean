import Model.S2.Stmt
import Model.TR.Main
namespace E2E.S2
open E2E.RO

theorem above (K : Kem1) : StmtAbove K := fun _ => TR.hopRef K

end E2E.S2
