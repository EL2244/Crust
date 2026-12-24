import MoulinBinary.OutStmt
import Coordinator.SettleStmt
/-! A phase and the dispute on its claim, on machine code. -/
namespace Threshold.Moulin.Out
/-- As Settles. The calls of both stages run on the binaries; the three last calls are read from the program text. -/
def SettlesOn {ι ι' ε : Type} (B : ι → Processor.Binary Entry) (code : Entry → Lang.Proc) (D : ι' → Processor.Binary ε) (phaseEntry : ε → Lang.Proc) (R J : Coordinator)
    (ask : Lang.Proc) (red) := BoundedOn B code D phaseEntry red (fun c => c.2 :: c.1.strings) fun m x W c w P => unsettled code R J ask W c w P m x
end Threshold.Moulin.Out
