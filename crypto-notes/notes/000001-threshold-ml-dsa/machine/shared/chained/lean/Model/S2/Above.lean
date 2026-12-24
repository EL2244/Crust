import Model.S2.Stmt
import Model.TR.Main
import Model.TK.All
namespace E2E.S2
open E2E.RO

theorem above (K : Kem1) : StmtAbove K := fun _ => ⟨TK.goodG K, TK.rlG K, TK.noHitG K, TR.hopRef K, TR.hopRefS K⟩

end E2E.S2
