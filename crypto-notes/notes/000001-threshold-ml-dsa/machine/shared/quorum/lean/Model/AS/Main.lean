import Model.AS.Ref
import Model.AS.Top
import Model.AS.Lift
import Model.AS.LaMain
import Model.AS.ShutR
import Model.AS.FMain
import Model.AR.Main
import Model.AS.GTop
/-! The other events, over the store. -/
namespace E2E.AS
open E2E E2E.RO

theorem hopNoGood (K : Kem1) : StmtNoGood K := noGoodA hopL (hopLift K) (AR.steps K)
theorem hopFound (K : Kem1) : StmtFound K (simS K) := found_of (AR.steps K)
theorem hopFit (K : Kem1) : StmtFit K := fit_of (AR.steps K) hopFine
theorem hopEncResp (K : Kem1) : StmtEncResp K := encResp_of (AR.steps K) hopFine
theorem hopPart (K : Kem1) : StmtPart K := part_of (AR.steps K) hopFine

end E2E.AS
