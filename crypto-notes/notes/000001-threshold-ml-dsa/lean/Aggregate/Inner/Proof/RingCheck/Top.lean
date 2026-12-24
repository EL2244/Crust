import Aggregate.Circuit.Proof.BallBase.RouteAcc
import Aggregate.Inner.Proof.RingCheck.All
import Aggregate.Inner.Proof.RingCheck.B

open Aggregate.Iop.Inner hiding Count Middle Filled IsClear linkAt link1 FrontAStmt LinkOneStmt LinkWeightStmt FrontLiveStmt LinesStmt FrontBStmt

namespace Aggregate.Iop.Mod

theorem front_top : (PartsStmt ∧ RoundStmt ∧ FrontAStmt ∧ LinesStmt ∧ LinkOneStmt ∧
    LinkWeightStmt ∧ FrontLiveStmt) ∧ FrontBStmt ∧ FrontBLiveStmt :=
  ⟨front_all, front_b_all⟩

end Aggregate.Iop.Mod
