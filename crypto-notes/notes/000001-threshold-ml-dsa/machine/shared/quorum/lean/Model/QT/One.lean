import Model.QM.Coll
import Model.QM.HopF
import Model.QM.HidQ
import Model.QM.Pool
import Model.QM.PoolTQ
import Model.QM.Five
import Model.QL.Re
import Model.QL.Hard
import Model.QL.Asks
import Model.QL.Blk
import Model.QL.Out
import Model.QL.Low
import Model.PF2.Main
namespace E2E.QM
open Skel.Q E2E.PF2
theorem steps (E k w n) : ∀ q, Bk.StepAt E k w n q
  | .hash x => Bk.step_hash E k w n x
  | .kg q => Bk.step_kg E k w n q
  | .sample f K H xk => Bk.step_sample E k w n f K H xk
  | .psi b I M kn ts => Bk.step_psi E k w n b I M kn ts
  | .chalIx b I => Bk.step_chalIx E k w n b I
  | .key b I g => Bk.step_key E k w n b I g
theorem hid : StmtHidQ := hidQ PW.front PW.mid PW.bud PW.rows PF2.good (poolTQ poolQ) poolQ
theorem calls : Calls := calls_of hid asksq
end E2E.QM
namespace E2E.QT
open Skel.Q E2E.QM

theorem hopF : StmtFQ := hopFQ re (blocksq_of steps) outq outBud lowq coll4
theorem ideal : QM.Final := final_of hid hopF hardq

end E2E.QT
